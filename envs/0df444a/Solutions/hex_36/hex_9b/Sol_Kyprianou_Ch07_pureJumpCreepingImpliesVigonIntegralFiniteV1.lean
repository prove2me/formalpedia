-- Prove2me | solution 1 for Kyprianou.Ch07.pureJumpCreepingImpliesVigonIntegralFiniteV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T08:38:42.943805+00:00
-- url     : https://prove2.me/submissions/e422a2ca-2f57-48f6-ae27-8c572b4bc82d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_a3.hex_f0.Thm_Kyprianou_Ch07_pureJumpCreepingNormalizedVigonBoundsV1
import Theorems.hex_d1.hex_37.Thm_Kyprianou_Ch07_twoPassVigonPositiveDriftImpliesFiniteIntegralV1
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤)) :
    (0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1) → (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t^2) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) < ⊤ := by
  intro hCreep
  obtain ⟨PiPos, PiNeg, Aplus, Aminus, d, c, C, D, hData⟩ :=
    Kyprianou.Ch07.pureJumpCreepingNormalizedVigonBoundsV1 P X b sigma2 Pi
      hX hNonCompound hTriplet hGaussianZero hUnboundedVariation hCreep
  exact Kyprianou.Ch07.twoPassVigonPositiveDriftImpliesFiniteIntegralV1
    Pi PiPos PiNeg Aplus Aminus d c C D hData
