-- Prove2me | Definitions.hex_67.hex_3d.Def_ParetoTiers_Insurance
-- name    : ParetoTiers_Insurance
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:44:11.944739+00:00
-- url     : https://prove2.me/theorems/673dd44a-c84a-5423-9352-9621607bbc68
-- title:
--   Insurance under adverse selection and condition (B) (Section 4.4)
-- statement:
--   Coverage $Q\in[0,1]$; cost $c:[\underline r,\bar r]\to\mathbb R_{++}$ continuous and (strictly) increasing; $C(u)=c(G^{-1}(u))$; uniform coverage $Q_0\in(0,1)$. The feasible set is $\mathcal F=\{F\in\Delta([0,1]): \int_0^1C(u)F^{-1}(u)\,du\le Q_0\int_0^1C(u)\,du\}$. Condition (B): $\bar r/c(\bar r)>\underline r/c(\underline r)$.
--
--   **Formalization Note** $c$ is a real function with the stated properties on $[\underline r,\bar r]$; the overbars of (B) are read from the rendered page (PDF 25).
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Section 4.4, pp. 23–24

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework

namespace ParetoTiers

/-!
# Insurance under adverse selection and condition (B) (Section 4.4)

Kang and Dworczak, *Pareto-Improving Pricing: Why 3 Is Better Than 2*, arXiv:2609.22652v1,
Section 4.4 (pp. 23–24, PDF 24–25).

Coverage `Q ∈ [0,1]`; a unit of coverage for type `r` costs `c(r)` in expectation, with
`c : [r_, r̄] → ℝ₊₊` continuous and increasing. With `C(u) = c(G⁻¹(u))`, the feasible set is
`𝓕 = {F ∈ Δ([0,1]) : ∫_0^1 C(u) F⁻¹(u) du ≤ Q0 ∫_0^1 C(u) du}`, where `Q0 ∈ (0,1)` is the uniform
coverage of the equity benchmark. Condition (B) is `r̄/c(r̄) > r_/c(r_)` (overbars read from the
rendered page, PDF 25).

**Formalization Note.**
* `c` is a function `ℝ → ℝ` continuous, positive and strictly increasing on `[r_, r̄]`
  (`IsCostFn`, "increasing" strict by footnote 5). `C = c ∘ G⁻¹` uses `T.Ginv`, whose values on
  `[0,1]` lie in `[r_, r̄]`; `C` is continuous on `[0,1]` and the quantile is monotone, so both
  integrals are genuine.
* `Q0` is a parameter of the model (the uniform coverage); `insuranceFeasible T c Q0` depends on it.
-/

open MeasureTheory Set

/-- `c : [r_, r̄] → ℝ₊₊` continuous and (strictly) increasing (p. 23). -/
structure IsCostFn (T : TypeDist) (c : ℝ → ℝ) : Prop where
  cont : ContinuousOn c (Icc T.lo T.hi)
  pos : ∀ r ∈ Icc T.lo T.hi, 0 < c r
  strictMono : StrictMonoOn c (Icc T.lo T.hi)

/-- `C(u) = c(G⁻¹(u))` (p. 23). -/
noncomputable def costQuantile (T : TypeDist) (c : ℝ → ℝ) (u : ℝ) : ℝ :=
  c (T.Ginv u)

/-- The feasible set `{F ∈ Δ([0,1]) : ∫_0^1 C F⁻¹ ≤ Q0 ∫_0^1 C}` (p. 24). -/
def insuranceFeasible (T : TypeDist) (c : ℝ → ℝ) (Q0 : ℝ) : Set (Measure ℝ) :=
  {F | IsDist01 F ∧
    ∫ u in (0 : ℝ)..1, costQuantile T c u * quantile F u ≤ Q0 * ∫ u in (0 : ℝ)..1, costQuantile T c u}

/-- Condition (B) (p. 24): `r̄ / c(r̄) > r_ / c(r_)`. -/
def ConditionB (T : TypeDist) (c : ℝ → ℝ) : Prop :=
  T.lo / c T.lo < T.hi / c T.hi

end ParetoTiers


