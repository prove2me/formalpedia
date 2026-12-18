-- Prove2me | Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process
-- name    : CreativeOwnership_Asymp_Process
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:47.475771+00:00
-- url     : https://prove2.me/theorems/305aecf1-071c-59b4-93f8-dda766ac4381
-- title:
--   Light tails, uniform light tails, positive density and the creative process (§4, Definition 6)
-- statement:
--   **Light tails** of $\|X\|$: $t\mapsto\log P(\|X\|>t)$ concave on $[0,\infty)$ (footnotes 3–4, pp. 21, 36). **Uniform light tails** (Definition 6, p. 21): light tails and some $c>0$ with $P(\|X\|\ge r, X/\|X\|\in A)\ge c\,\lambda(A)\,P(\|X\|\ge r)$ for all $r>0$ and measurable $A$ of the unit sphere, $\lambda$ the surface measure (conditional angular density $\ge c$). The **creative process**: $X_1,X_2,\dots$ i.i.d. with a law having an everywhere positive Lebesgue density (p. 21). Note: with Lean's $\log 0 = 0$ the light-tail encoding is only meaningful together with a positive density, which makes every $P(\|X\|>t)$ positive; it is only used that way.
-- source:
--   Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1, p. 21, §4 and Definition 6; p. 36, footnote 4

import Mathlib
import Definitions.hex_3d.hex_0e.Def_CreativeOwnership_Core_Generator

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CreativeOwnership

variable {d : ℕ}

/-- Light tails of `‖X‖` for a law `μ` on `ℝ^d` (p. 21, footnote 3: increasing hazard rate;
footnote 4, p. 36: equivalently `t ↦ log F̄(t)` is concave on `[0, ∞)`, with
`F̄(t) = P(‖X‖ > t)`). Encoded as the log-concavity of the survival function. -/
def HasLightTails (μ : Measure (Creation d)) : Prop :=
  ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ => Real.log (μ {x | t < ‖x‖}).toReal)

/-- Definition 6 (p. 21): uniform light tails of a law `μ` on `ℝ^d`: (1) `‖X‖` has light tails;
(2) there is `c > 0` such that for every `r > 0` the conditional density of the direction
`θ = X / ‖X‖` given `‖X‖ ≥ r`, with respect to the surface measure `λ` on the unit sphere
(`volume.toSphere`), is at least `c`. Condition (2) is stated as the equivalent measure inequality
`P(‖X‖ ≥ r, X/‖X‖ ∈ A) ≥ c · λ(A) · P(‖X‖ ≥ r)` for every measurable `A` of the unit sphere. -/
def HasUniformLightTails (μ : Measure (Creation d)) : Prop :=
  HasLightTails μ ∧
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → ∀ A : Set (Creation d), A ⊆ Metric.sphere 0 1 →
      MeasurableSet A →
        ENNReal.ofReal c * (volume : Measure (Creation d)).toSphere (Subtype.val ⁻¹' A) *
            μ {x | r ≤ ‖x‖} ≤ μ {x | r ≤ ‖x‖ ∧ ‖x‖⁻¹ • x ∈ A}

/-- §4 (p. 21): a law with a strictly positive (Lebesgue) density. -/
def HasPositiveDensity (μ : Measure (Creation d)) : Prop :=
  ∃ f : Creation d → ℝ≥0∞, Measurable f ∧ (∀ x, 0 < f x) ∧ μ = volume.withDensity f

/-- §4 (p. 21): the creative process. `X 0, X 1, …` (the paper's `X_1, X_2, …`) are i.i.d.
random vectors of `ℝ^d` whose common law has a strictly positive density. -/
structure IsCreativeProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Creation d) : Prop where
  measurable : ∀ i, Measurable (X i)
  indep : iIndepFun X P
  identDistrib : ∀ i, IdentDistrib (X i) (X 0) P P
  positiveDensity : HasPositiveDensity (P.map (X 0))

end CreativeOwnership


