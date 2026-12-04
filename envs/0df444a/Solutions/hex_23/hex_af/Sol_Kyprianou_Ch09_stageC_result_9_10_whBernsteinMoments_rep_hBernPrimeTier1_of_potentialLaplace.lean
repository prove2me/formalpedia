-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_hBernPrimeTier1_of_potentialLaplace
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-04T08:31:18.431976+00:00
-- url     : https://prove2.me/submissions/9dbbe521-6906-4df0-bd41-d07a05bb37da

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q)
      (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ)
      (ha0 : 0 < a0) (hd0 : 0 ≤ d0) (hνH0 : νH (Set.Iic 0) = 0)
      (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
      (hκrep : ∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH)
      (hident : ∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)) = a0 / κ θ)
      (hRep : ∃ U : Measure ℝ, U (Set.Iio 0) = 0 ∧
        (∀ θ : ℝ, 0 < θ → (∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂U) = 1 / κ θ) ∧
        (∀ θ : ℝ, 0 < θ → (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)) =
          a0 * ∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂U)),
      ∃ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ) (U : Measure ℝ),
        0 < a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
        IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
        (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
          ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) ∧
        (∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)) = a0 / κ θ) ∧
        U (Set.Iio 0) = 0 ∧
        (∀ θ : ℝ, 0 < θ → (∫ t in Set.Ici (0 : ℝ), Real.exp (-θ * t) ∂U) = 1 / κ θ) := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
    a0 d0 νH κ ha0 hd0 hνH0 hνHint hκrep hident hRep
  obtain ⟨U, hU0, hLapU, _hY⟩ := hRep
  exact ⟨a0, d0, νH, κ, U, ha0, hd0, hνH0, hνHint, hκrep, hident, hU0, hLapU⟩
