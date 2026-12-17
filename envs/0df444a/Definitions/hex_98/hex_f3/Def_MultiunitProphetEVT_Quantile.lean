-- Prove2me | Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
-- name    : MultiunitProphetEVT_Quantile
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:48:43.367374+00:00
-- url     : https://prove2.me/theorems/98f39a9b-fb5b-5a28-a81c-1b3a260c21aa
-- title:
--   Tail $\bar F$, generalized inverse $F^{\leftarrow}$, high quantile $U$, right end-point $x^*$
-- statement:
--   For a law $\mu$ on $\mathbb R$ with distribution function $F$:
--   1. the tail $\bar F(x)=1-F(x)=P(X>x)$ (p. 5);
--   2. the generalized inverse $F^{\leftarrow}(p)=\inf\{x:F(x)\ge p\}$ (p. 8), which is the published `ResAllocGaps.quantile μ p` (reused as a reference item);
--   3. the high quantile $U(t)=F^{\leftarrow}(1-1/t)$ (pp. 13, 16), with a real argument so that $U(en)$ makes sense;
--   4. `IsRightEndpoint μ xs`: $x_s$ is the finite right end-point $x^*=\sup\{x:F(x)<1\}$, i.e. $F(x_s)=1$ and $F(x)<1$ for $x<x_s$.
--
--   **Formalization Note** $F^{\leftarrow}(p)$ is Lean's real `sInf`; it is the paper's infimum for $p\in(0,1)$. At $p\le 0$ (the paper's $F^{\leftarrow}(0)=-\infty$) and at $p=1$ with $x^*=\infty$ Lean returns $0$; no theorem evaluates it there except Lemma 6.6, which treats $p=0$ explicitly.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, p. 5, p. 8, p. 13, p. 16

import Mathlib
import Definitions.hex_23.hex_ee.Def_ResAllocGaps_quantile

namespace MultiunitProphetEVT

/-!
# Tail, generalized inverse, the high quantile `U` and the right end-point

Kong and Murthy, *Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics*,
arXiv:2602.18756v2: `F̄(x) := P(X > x)` (p. 5), `F←(p) := inf{x : F(x) ≥ p}` (p. 8),
`U(n) := F←(1 − 1/n)` (p. 13 and p. 16), the right end-point `x*` (pp. 12, 14, 16).

**Formalization Note.**
* A reward law is a Borel measure `μ` on `ℝ` (a probability measure in every theorem); `F` is
  Mathlib's `ProbabilityTheory.cdf μ`, so `F(x) = μ(−∞, x]`.
* `F←(p)` is the published `ResAllocGaps.quantile μ p = sInf {x | p ≤ F(x)}` (the same object,
  reused as a reference). For `p ∈ (0, 1)` the set is nonempty and bounded below, so
  this is the paper's infimum. For `p ≤ 0` the set is all of `ℝ` (the paper's `F←(0) = −∞`) and
  Lean's real `sInf` returns `0`; for `p = 1` with an infinite end-point the set is empty and
  `sInf` returns `0`. Every theorem evaluates `F←` only at `p ∈ (0, 1)` (through `U μ n` for
  large `n`, inside `atTop` limits) or treats `p = 0` explicitly.
* `U μ t = F←(1 − 1/t)` takes a real argument, so that Theorem 6.10's `a_n = U(en) − U(n)` can be
  written as `U μ (exp 1 * n) − U μ n`.
* `IsRightEndpoint μ xs` says that `xs` is the finite right end-point
  `x* = sup{x : F(x) < 1}`: `F(xs) = 1` and `F(x) < 1` for every `x < xs`.
-/

open MeasureTheory ProbabilityTheory

/-- The tail `F̄(x) = 1 − F(x) = P(X > x)` (p. 5). -/
noncomputable def tailF (μ : Measure ℝ) (x : ℝ) : ℝ := 1 - cdf μ x

/-- The high quantile `U(t) = F←(1 − 1/t)` (pp. 13, 16). -/
noncomputable def U (μ : Measure ℝ) (t : ℝ) : ℝ := ResAllocGaps.quantile μ (1 - 1 / t)

/-- `xs` is the (finite) right end-point `x* = sup{x : F(x) < 1}` of `F`. -/
def IsRightEndpoint (μ : Measure ℝ) (xs : ℝ) : Prop :=
  cdf μ xs = 1 ∧ ∀ x : ℝ, x < xs → cdf μ x < 1

end MultiunitProphetEVT


