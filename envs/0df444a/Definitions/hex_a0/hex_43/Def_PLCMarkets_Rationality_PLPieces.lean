-- Prove2me | Definitions.hex_a0.hex_43.Def_PLCMarkets_Rationality_PLPieces
-- name    : PLCMarkets_Rationality_PLPieces
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:57:19.102896+00:00
-- url     : https://prove2.me/theorems/a043bcc5-a675-596c-a523-4cb063473ffa
-- title:
--   Pieces, breakpoints and slopes of a piecewise-linear concave function
-- statement:
--   Vocabulary for the pieces of a piecewise-linear concave utility function $f$ with bounded segments $(c_1,a_1),\dots,(c_m,a_m)$ (slope $c_k$, amount $a_k>0$) and an unbounded last segment of slope $c_\infty$.
--
--   1. **Breakpoints.** $B_k=a_1+\dots+a_k$ for $0\le k\le m$ (with $B_0=0$, and $B_k=B_m$ for $k\ge m$). The $k$-th bounded segment occupies $[B_{k-1},B_k]$ and the unbounded one $[B_m,\infty)$.
--   2. **Pieces and slopes.** A piece is either a bounded segment $k$ or the unbounded segment; its slope is $c_k$, resp. $c_\infty$.
--   3. **Pieces that can grow.** At a point $x\ge0$, the bounded segment on $[B_{k-1},B_k]$ is *not full* when $x<B_k$; the unbounded segment is never full.
--   4. **Pieces that can shrink.** At $x$, the segment on $[B_{k-1},B_k]$ is *partly bought* when $B_{k-1}<x$, and the unbounded segment when $B_m<x$.
--
--   These notions describe the superdifferential of $f$ at $x$: a number $\mu$ is a supergradient of $f$ at $x$ when it is at least the slope of every piece that is not full and at most the slope of every piece that is partly bought. They are the combinatorial data ("forced / flexible / undesirable segments" of Vazirani–Yannakakis, §3.1) that is frozen at a given equilibrium in the proof of Theorem 4.1.
--
--   **Formalization Note.** Bounded segments are indexed by `some k` with `k : Fin m` (0-based, so segment `k` lies on $[B_k,B_{k+1}]$), the unbounded one by `none`.
-- source:
--   Vazirani–Yannakakis, Market Equilibrium under Separable, Piecewise-Linear, Concave Utilities, J. ACM 58(3) Article 10 (2011), https://doi.org/10.1145/1970392.1970394, §2 (p. 10:6–10:7) and §3.1 (p. 10:7)

import Mathlib
import Definitions.hex_cb.hex_62.Def_PLCMarkets_Rationality_FisherMarket

namespace PLCMarkets.Rationality

namespace PLConcave

/-- The breakpoint `B_k = a_1 + ⋯ + a_k` of a piecewise-linear concave function (the sum of the
amounts of its first `k` bounded segments; `B_0 = 0`, and `B_k = B_m` for `k ≥ m`). -/
def brk (f : PLConcave) (k : ℕ) : ℚ :=
  ((f.segs.take k).map Prod.snd).sum

/-- The slope of a piece of `f`: `some k` is the `k`-th bounded segment (slope `c_{k+1}`, on
`[B_k, B_{k+1}]`), `none` is the last, unbounded segment (slope `tail`, on `[B_m, ∞)`). -/
def pslope (f : PLConcave) : Option (Fin f.segs.length) → ℚ
  | none => f.tail
  | some k => (f.segs.get k).1

/-- The piece `σ` is not full at the point `x`: more of it can be bought, i.e. `x < B_{k+1}` for
the bounded segment `k` (the unbounded segment is never full). -/
def IsUp (f : PLConcave) (x : ℝ) : Option (Fin f.segs.length) → Prop
  | none => True
  | some k => x < (f.brk ((k : ℕ) + 1) : ℝ)

/-- The piece `σ` is partly or fully bought at the point `x`: `B_k < x` for the bounded segment
`k`, and `B_m < x` for the unbounded segment. -/
def IsDown (f : PLConcave) (x : ℝ) : Option (Fin f.segs.length) → Prop
  | none => (f.brk f.segs.length : ℝ) < x
  | some k => (f.brk k : ℝ) < x

end PLConcave

end PLCMarkets.Rationality


