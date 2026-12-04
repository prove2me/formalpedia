-- Prove2me | solution 1 for actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:04:37.725646+00:00
-- url     : https://prove2.me/submissions/ea597ac1-a887-4b4c-bf58-89863c8ed19c

import Theorems.hex_0c.hex_46.Thm_Kyprianou_Ch06_closedEntranceZeroOneWithoutCompleteness
import Theorems.hex_24.hex_ee.Thm_actualMarkedInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_16.hex_01.Thm_actualRegularInverseLadderBivariateExponentOnAnySpaceV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ) * k a b)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) := by
  rcases Kyprianou.Ch06.closedEntranceZeroOneWithoutCompleteness P X hX with hRegular | hIrregular
  · exact actualRegularInverseLadderBivariateExponentOnAnySpaceV1 P F X L hX hRegular hL
  · exact actualMarkedInverseLadderBivariateExponentOnAnySpaceV1 P X L hX hIrregular
      (hL.2.2.2.2.2.2.2 hIrregular)
