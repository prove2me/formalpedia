-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.commonRepresentativeWithTriplet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:06:10.585116+00:00
-- url     : https://prove2.me/submissions/e407b557-db8c-4fe8-a0d5-6030ce7ccba0

import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (b : Real) (v : NNReal) (nu : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b v nu) :
    ∃ Y : NNReal → Omega → Real, ∃ T : ProbabilityTheory.LevyKhintchineTriple,
      ProbabilityTheory.IsLevyProcess Y P ∧ (∀ t, Measurable (Y t)) ∧
      (∀ᵐ w ∂P, ∀ t, Y t w = X t w) ∧
      T.drift = b ∧ T.gaussianVariance = v ∧ T.levyMeasure = nu ∧
      (∀ (t : NNReal) (xi : Real), charFun (P.map (Y t)) xi =
        Complex.exp (((t : Real) : Complex) * Kyprianou.Ch01.levyTripleExponent T xi)) := by
  obtain ⟨Y, hY, hmeas, hEq⟩ :=
    Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1 P X hX
  obtain ⟨T, hb, hv, hnu, hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b v nu hX.1 hT
  refine ⟨Y, T, hY, hmeas, hEq, hb, hv, hnu, ?_⟩
  intro t xi
  have he : Y t =ᵐ[P] X t := by
    filter_upwards [hEq] with w hw
    exact hw t
  rw [Measure.map_congr he, hchar t xi]
