-- Prove2me | solution 1 for Kyprianou.Ch07.pureJumpUBVFinitePositiveJumpMomentCreepsV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T08:06:24.939509+00:00
-- url     : https://prove2.me/submissions/8fe8181f-3b16-4302-9164-bdd25ad5410a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_3b.hex_0e.Thm_Kyprianou_Ch07_pureJumpNoCreepIntegratedFriendlyBoundsV1
import Theorems.hex_1b.hex_41.Thm_Kyprianou_Ch07_integratedFriendlyBoundsForceFiniteJumpVariationV1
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
      ENNReal.ofReal |x| ∂Pi) < ⊤))
    (hPositive : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) < ⊤) :
    0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 := by
  by_contra hnc
  obtain ⟨muUp, muDown, K, hBounds⟩ :=
    Kyprianou.Ch07.pureJumpNoCreepIntegratedFriendlyBoundsV1 P X b sigma2 Pi
      hX hNonCompound hTriplet hGaussianZero hUnboundedVariation hnc
  exact hUnboundedVariation (Kyprianou.Ch07.integratedFriendlyBoundsForceFiniteJumpVariationV1
    Pi muUp muDown K hPositive hBounds)
