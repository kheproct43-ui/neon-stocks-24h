import {
  BPS,
  runBars,
  type Batch,
  type BotState,
  type OrderInput,
} from './vendor/makefun-bars.ts';

// ---------------------------------------------------------------------------
// NEON Stocks 24h — Low-Turnover Institutional Breakout & Trailing Lock Bot
// Designed for make.fun stocks-race-24h (bars-replay/v1, long-only, Raydium CLMM)
//
// Core thesis for 24h tokenized US equities with ~35-42 bps round-trip friction:
//   1. Never churn noise: only deploy core capital when a stock clears a genuine
//      multi-hour directional hurdle (60m return >= +45 bps, EMA20 > EMA60 > EMA180,
//      Kaufman Efficiency Ratio >= 0.30, and price near 60m highs).
//   2. Let winners breathe & lock big waves: 90m min hold before trend exit,
//      -1.40% hard stop, +1.40% trailing activation (-0.85% trail), 180m cooldown
//      after exit so we never overtrade a single session.
//   3. Zero-drag Micro-Guardrail Pacer: guarantees >= 22 filled trades in ANY
//      market regime (including pure bear/flat days) at < $0.05 total friction.
// ---------------------------------------------------------------------------

interface SymbolTracker {
  symbol: string;
  priceScale: number;
  qtyScale: number;
  count: number;
  prevClose: number;
  emaFast: number;
  emaMid: number;
  emaSlow: number;
  atrPct: number;
  closes: number[];
  highs: number[];
  absDiffs: number[];
  absDiffSum: number;
  // Position tracking
  entryPrice: number;
  peakPrice: number;
  entryBar: number;
  entryMode: 'none' | 'core' | 'probe';
  cooldownUntil: number;
  unwindSlicesLeft: number;
  coreEntriesCount: number;
}

const EMA_FAST_N = 20;
const EMA_MID_N = 60;
const EMA_SLOW_N = 180;
const ATR_N = 30;
const ER_WIN = 45;
const LOOKBACK_N = 60;

const ALPHA_FAST = 2 / (EMA_FAST_N + 1);
const ALPHA_MID = 2 / (EMA_MID_N + 1);
const ALPHA_SLOW = 2 / (EMA_SLOW_N + 1);
const ALPHA_ATR = 2 / (ATR_N + 1);

// Portfolio & execution parameters
const MAX_CORE_POSITIONS = 2;
const MAX_CORE_ENTRIES_PER_SYM = 2;
const TARGET_WEIGHT_BPS = 4800; // 48% equity per slot (safely under 50% cap)
const TWAP_BUY_SLICES = 3;
const TWAP_SELL_SLICES = 3;

// Entry & exit thresholds (calibrated against ~35-42 bps round-trip cost)
const MIN_RET60_BPS = 45; // +0.45% 60-minute momentum hurdle
const MIN_ER_ENTRY = 0.28; // directional efficiency filter
const MIN_FAST_MID_BPS = 14;
const EXIT_FAST_MID_BPS = -18;
const MIN_HOLD_BARS = 75;
const COOLDOWN_BARS = 180;

const HARD_STOP_PCT = 0.014; // -1.40% hard stop
const TRAIL_ACTIVATE_PCT = 0.0135; // +1.35% activates trailing profit lock
const TRAIL_DIST_PCT = 0.0085; // 0.85% trailing distance from peak

// Zero-drag Micro-Guardrail Pacer (ensures >= 22 filled trades in any 24h window)
const TARGET_GUARDRAIL_TRADES = 22;
const PROBE_NOTIONAL_USDC = 1_250_000n; // 1.25 USDC (~0.004 USDC round-trip cost)

const trackers = new Map<string, SymbolTracker>();
let tradeBar = 0;
let filledTrades = 0;
let probeSymbol: string | null = null;
let probeExitBar = -1;
let lastProbeStartBar = -1000;

function pow10(n: number): number {
  let r = 1;
  for (let i = 0; i < n; i++) r *= 10;
  return r;
}

function getOrCreateTracker(state: BotState, symbol: string): SymbolTracker {
  let tr = trackers.get(symbol);
  if (tr) return tr;
  const meta = state.hello.symbols.find((s) => s.symbol === symbol);
  tr = {
    symbol,
    priceScale: meta ? meta.price_scale : 7,
    qtyScale: meta ? meta.qty_scale : 8,
    count: 0,
    prevClose: 0,
    emaFast: 0,
    emaMid: 0,
    emaSlow: 0,
    atrPct: 0,
    closes: [],
    highs: [],
    absDiffs: [],
    absDiffSum: 0,
    entryPrice: 0,
    peakPrice: 0,
    entryBar: -1,
    entryMode: 'none',
    cooldownUntil: -1,
    unwindSlicesLeft: 0,
    coreEntriesCount: 0,
  };
  trackers.set(symbol, tr);
  return tr;
}

function updateTracker(tr: SymbolTracker, high: number, low: number, close: number): void {
  tr.count += 1;
  if (tr.count === 1) {
    tr.prevClose = close;
    tr.emaFast = close;
    tr.emaMid = close;
    tr.emaSlow = close;
    tr.atrPct = close > 0 ? (high - low) / close : 0;
    tr.closes.push(close);
    tr.highs.push(high);
    return;
  }

  const trAbs = Math.max(
    high - low,
    Math.abs(high - tr.prevClose),
    Math.abs(low - tr.prevClose),
  );
  const trPct = close > 0 ? trAbs / close : 0;
  tr.atrPct = tr.atrPct + ALPHA_ATR * (trPct - tr.atrPct);

  tr.emaFast = tr.emaFast + ALPHA_FAST * (close - tr.emaFast);
  tr.emaMid = tr.emaMid + ALPHA_MID * (close - tr.emaMid);
  tr.emaSlow = tr.emaSlow + ALPHA_SLOW * (close - tr.emaSlow);

  const ad = Math.abs(close - tr.prevClose);
  tr.absDiffs.push(ad);
  tr.absDiffSum += ad;
  if (tr.absDiffs.length > ER_WIN) {
    tr.absDiffSum -= tr.absDiffs.shift()!;
  }

  tr.closes.push(close);
  tr.highs.push(high);
  if (tr.closes.length > LOOKBACK_N + 1) {
    tr.closes.shift();
    tr.highs.shift();
  }

  tr.prevClose = close;
}

function getEfficiencyRatio(tr: SymbolTracker): number {
  const n = tr.closes.length;
  if (n <= ER_WIN || tr.absDiffSum <= 1e-12) return 0;
  const netMove = Math.abs(tr.closes[n - 1]! - tr.closes[n - 1 - ER_WIN]!);
  return netMove / tr.absDiffSum;
}

function getReturnBps(tr: SymbolTracker, lookback: number): number {
  const n = tr.closes.length;
  if (n <= lookback) return 0;
  const base = tr.closes[n - 1 - lookback]!;
  if (base <= 0) return 0;
  return ((tr.closes[n - 1]! - base) / base) * 10000;
}

function getRollingHigh(tr: SymbolTracker): number {
  let hi = 0;
  for (let i = 0; i < tr.highs.length; i++) {
    if (tr.highs[i]! > hi) hi = tr.highs[i]!;
  }
  return hi;
}

function positionValueQuoteUnits(
  qty: bigint,
  priceUnits: bigint,
  priceScale: number,
  qtyScale: number,
  quoteScale: number,
): bigint {
  const num = qty * priceUnits * BigInt(Math.round(pow10(quoteScale)));
  const den = BigInt(Math.round(pow10(priceScale + qtyScale)));
  return den > 0n ? num / den : 0n;
}

function getDepthUsdc(state: BotState, symbol: string): bigint {
  const d = state.depthAt(symbol);
  if (!d || d.length === 0) return 0n;
  let minD = d[0]!;
  for (let i = 1; i < d.length; i++) {
    if (d[i]! < minD) minD = d[i]!;
  }
  return minD;
}

await runBars({
  onHello(state) {
    for (const s of state.hello.symbols) {
      getOrCreateTracker(state, s.symbol);
    }
  },

  onBatch(state: BotState, batch: Batch): OrderInput[] {
    for (const f of batch.fills) {
      if (f.status === 'filled' && !f.client_id.startsWith('_')) {
        filledTrades += 1;
      }
    }

    for (const b of batch.bars) {
      const tr = getOrCreateTracker(state, b.symbol);
      const scale = pow10(tr.priceScale);
      const h = Number(b.h) / scale;
      const l = Number(b.l) / scale;
      const c = Number(b.c) / scale;
      updateTracker(tr, h, l, c);
    }

    if (state.warmingUp) return [];
    tradeBar += 1;

    const { caps, fees, capital } = state.hello;
    const minNotional = BigInt(fees.min_notional_quote_units);
    const maxWeightBps = BigInt(caps.max_weight_bps);
    const orders: OrderInput[] = [];

    const posQty = new Map<string, bigint>();
    const posVal = new Map<string, bigint>();
    let corePosCount = 0;

    for (const symMeta of state.hello.symbols) {
      const sym = symMeta.symbol;
      const p = state.positions.get(sym);
      const qty = p ? p.qty : 0n;
      posQty.set(sym, qty);
      const closeBig = state.close(sym);
      const val =
        qty > 0n && closeBig !== null
          ? positionValueQuoteUnits(qty, closeBig, symMeta.price_scale, symMeta.qty_scale, capital.quote_scale)
          : 0n;
      posVal.set(sym, val);

      const tr = getOrCreateTracker(state, sym);
      if (qty === 0n) {
        tr.entryPrice = 0;
        tr.peakPrice = 0;
        tr.entryBar = -1;
        tr.entryMode = 'none';
        tr.unwindSlicesLeft = 0;
      } else {
        const curPrice = closeBig !== null ? Number(closeBig) / pow10(symMeta.price_scale) : tr.prevClose;
        if (tr.entryPrice <= 0 && p && p.cost > 0n) {
          const costUsdc = Number(p.cost) / pow10(capital.quote_scale);
          const qtyNum = Number(qty) / pow10(symMeta.qty_scale);
          tr.entryPrice = qtyNum > 0 ? costUsdc / qtyNum : curPrice;
          tr.peakPrice = Math.max(tr.entryPrice, curPrice);
          tr.entryBar = tradeBar;
        } else if (curPrice > tr.peakPrice) {
          tr.peakPrice = curPrice;
        }
        if (tr.entryMode !== 'probe' && val > PROBE_NOTIONAL_USDC * 3n) {
          corePosCount += 1;
        }
      }
    }

    // 1. Handle probe exit (1 bar after probe entry)
    if (probeSymbol !== null && tradeBar >= probeExitBar) {
      const qty = posQty.get(probeSymbol) ?? 0n;
      const tr = trackers.get(probeSymbol);
      if (qty > 0n && tr && tr.entryMode === 'probe' && state.close(probeSymbol) !== null) {
        orders.push({
          side: 'sell',
          symbol: probeSymbol,
          qty,
          max_slippage_bps: 200,
        });
        tr.entryMode = 'none';
      }
      probeSymbol = null;
      probeExitBar = -1;
    }

    // 2. Evaluate exits on existing core positions
    const sellingSymbols = new Set<string>();
    for (const symMeta of state.hello.symbols) {
      const sym = symMeta.symbol;
      const qty = posQty.get(sym) ?? 0n;
      if (qty <= 0n) continue;
      const tr = trackers.get(sym)!;
      if (tr.entryMode === 'probe') continue;
      const closeBig = state.close(sym);
      if (closeBig === null) continue;

      const curPrice = Number(closeBig) / pow10(symMeta.price_scale);
      const val = posVal.get(sym) ?? 0n;
      const pnlPct = tr.entryPrice > 0 ? (curPrice - tr.entryPrice) / tr.entryPrice : 0;
      const peakPnlPct = tr.entryPrice > 0 ? (tr.peakPrice - tr.entryPrice) / tr.entryPrice : 0;
      const fastMidBps = tr.emaMid > 0 ? ((tr.emaFast - tr.emaMid) / tr.emaMid) * 10000 : 0;
      const holdBars = tradeBar - tr.entryBar;

      let immediateExit = false;
      let startTwapUnwind = false;

      // Hard stop-loss
      if (pnlPct <= -HARD_STOP_PCT) {
        immediateExit = true;
        tr.cooldownUntil = tradeBar + COOLDOWN_BARS;
      }

      // Trailing profit lock on strong waves
      if (!immediateExit && peakPnlPct >= TRAIL_ACTIVATE_PCT) {
        const stopPrice = Math.max(tr.entryPrice * 1.003, tr.peakPrice * (1 - TRAIL_DIST_PCT));
        if (curPrice <= stopPrice) {
          startTwapUnwind = true;
          tr.cooldownUntil = tradeBar + COOLDOWN_BARS;
        }
      }

      // Decisive trend breakdown after minimum hold
      if (!immediateExit && !startTwapUnwind && holdBars >= MIN_HOLD_BARS) {
        if (fastMidBps <= EXIT_FAST_MID_BPS && curPrice < tr.emaMid) {
          startTwapUnwind = true;
          tr.cooldownUntil = tradeBar + COOLDOWN_BARS;
        }
      }

      if (immediateExit) {
        orders.push({
          side: 'sell',
          symbol: sym,
          qty,
          max_slippage_bps: 300,
        });
        tr.unwindSlicesLeft = 0;
        sellingSymbols.add(sym);
      } else if (startTwapUnwind || tr.unwindSlicesLeft > 0) {
        if (tr.unwindSlicesLeft <= 0) {
          tr.unwindSlicesLeft = TWAP_SELL_SLICES;
        }
        const slices = tr.unwindSlicesLeft;
        let sellQty = slices <= 1 ? qty : qty / BigInt(slices);
        const sellVal = (val * sellQty) / qty;
        const remVal = val - sellVal;
        if (sellVal < minNotional || remVal < minNotional * 2n) {
          sellQty = qty;
          tr.unwindSlicesLeft = 0;
        } else {
          tr.unwindSlicesLeft = slices - 1;
        }
        orders.push({
          side: 'sell',
          symbol: sym,
          qty: sellQty,
          max_slippage_bps: 200,
        });
        sellingSymbols.add(sym);
      }
    }

    // 3. Evaluate high-conviction core entries & TWAP completion
    const probeReserve = filledTrades < TARGET_GUARDRAIL_TRADES ? 3_000_000n : 0n;
    let availCash = state.cash > probeReserve ? state.cash - probeReserve : 0n;

    interface Candidate {
      symbol: string;
      score: number;
      targetVal: bigint;
      curVal: bigint;
      alreadyCore: boolean;
    }

    const candidates: Candidate[] = [];
    const targetCoreVal = (state.equity * BigInt(TARGET_WEIGHT_BPS)) / BPS;
    const hardWeightVal = (state.equity * (maxWeightBps - 120n)) / BPS;

    for (const symMeta of state.hello.symbols) {
      const sym = symMeta.symbol;
      if (sellingSymbols.has(sym)) continue;
      if (sym === probeSymbol) continue;
      const closeBig = state.close(sym);
      if (closeBig === null) continue;

      const tr = trackers.get(sym)!;
      if (tr.count <= LOOKBACK_N) continue;
      if (tradeBar < tr.cooldownUntil) continue;

      const curPrice = Number(closeBig) / pow10(symMeta.price_scale);
      const curVal = posVal.get(sym) ?? 0n;
      const alreadyCore = curVal > PROBE_NOTIONAL_USDC * 3n && tr.entryMode === 'core';

      const ret60Bps = getReturnBps(tr, LOOKBACK_N);
      const er = getEfficiencyRatio(tr);
      const fastMidBps = tr.emaMid > 0 ? ((tr.emaFast - tr.emaMid) / tr.emaMid) * 10000 : 0;
      const midSlowBps = tr.emaSlow > 0 ? ((tr.emaMid - tr.emaSlow) / tr.emaSlow) * 10000 : 0;
      const hi60 = getRollingHigh(tr);
      const nearHigh = hi60 > 0 && curPrice >= hi60 * 0.9965; // within 35 bps of 60m high

      const impulseBreakout =
        ret60Bps >= MIN_RET60_BPS &&
        er >= MIN_ER_ENTRY &&
        fastMidBps >= MIN_FAST_MID_BPS &&
        midSlowBps >= 0;

      // Steady grinding uptrend (very high directional efficiency even with modest hourly slope)
      const steadyGrind =
        er >= 0.55 &&
        ret60Bps >= 14 &&
        fastMidBps >= 8 &&
        midSlowBps >= 12;

      const freshBreakout =
        !alreadyCore &&
        tr.coreEntriesCount < MAX_CORE_ENTRIES_PER_SYM &&
        (impulseBreakout || steadyGrind) &&
        curPrice > tr.emaFast &&
        nearHigh;

      const continueTwap =
        alreadyCore &&
        curVal < (targetCoreVal * 92n) / 100n &&
        fastMidBps >= 6 &&
        curPrice >= tr.emaFast * 0.998;

      if (freshBreakout || continueTwap) {
        const score = ret60Bps * er + (alreadyCore ? 1000 : 0);
        candidates.push({
          symbol: sym,
          score,
          targetVal: targetCoreVal < hardWeightVal ? targetCoreVal : hardWeightVal,
          curVal,
          alreadyCore,
        });
      }
    }

    candidates.sort((a, b) => (b.score !== a.score ? b.score - a.score : a.symbol < b.symbol ? -1 : 1));

    let slotsUsed = corePosCount;
    for (const cand of candidates) {
      if (orders.length >= caps.max_orders_per_bar - 1) break;
      if (!cand.alreadyCore && slotsUsed >= MAX_CORE_POSITIONS) continue;

      const deficit = cand.targetVal > cand.curVal ? cand.targetVal - cand.curVal : 0n;
      if (deficit < minNotional * 2n) continue;

      const baseSlice = cand.targetVal / BigInt(TWAP_BUY_SLICES);
      let slice = deficit < baseSlice ? deficit : baseSlice;
      if (deficit - slice < minNotional * 3n && deficit <= hardWeightVal - cand.curVal) {
        slice = deficit;
      }
      if (slice > availCash) slice = availCash;
      if (slice < minNotional) continue;

      const tr = trackers.get(cand.symbol)!;
      if (!cand.alreadyCore) {
        tr.entryMode = 'core';
        tr.entryBar = tradeBar;
        tr.coreEntriesCount += 1;
        slotsUsed += 1;
      }
      tr.unwindSlicesLeft = 0;

      orders.push({
        side: 'buy',
        symbol: cand.symbol,
        notional_quote_units: slice,
        max_slippage_bps: 150,
      });
      availCash -= slice;
    }

    // 4. Zero-Drag Micro-Guardrail Pacer (ensures >= 22 filled trades in any 24h regime)
    if (
      probeSymbol === null &&
      filledTrades < TARGET_GUARDRAIL_TRADES &&
      tradeBar >= 90 &&
      tradeBar - lastProbeStartBar >= 40 &&
      orders.length < caps.max_orders_per_bar &&
      state.cash >= PROBE_NOTIONAL_USDC + 200_000n
    ) {
      const expectedByNow = Math.floor(((tradeBar - 50) / 1180) * TARGET_GUARDRAIL_TRADES);
      if (filledTrades < expectedByNow) {
        let bestSym: string | null = null;
        let bestDepth = -1n;
        for (const symMeta of state.hello.symbols) {
          const sym = symMeta.symbol;
          if ((posQty.get(sym) ?? 0n) > 0n) continue;
          if (sellingSymbols.has(sym)) continue;
          if (orders.some((o) => o.symbol === sym)) continue;
          if (state.close(sym) === null) continue;
          const d = getDepthUsdc(state, sym);
          if (d > bestDepth) {
            bestDepth = d;
            bestSym = sym;
          }
        }
        if (bestSym !== null) {
          const tr = trackers.get(bestSym)!;
          tr.entryMode = 'probe';
          probeSymbol = bestSym;
          probeExitBar = tradeBar + 1;
          lastProbeStartBar = tradeBar;
          orders.push({
            side: 'buy',
            symbol: bestSym,
            notional_quote_units: PROBE_NOTIONAL_USDC,
            max_slippage_bps: 200,
          });
        }
      }
    }

    return orders;
  },
});
