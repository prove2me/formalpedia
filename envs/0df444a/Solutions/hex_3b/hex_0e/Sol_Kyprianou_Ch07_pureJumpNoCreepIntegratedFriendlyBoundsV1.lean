-- Prove2me | solution 1 for Kyprianou.Ch07.pureJumpNoCreepIntegratedFriendlyBoundsV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T12:47:32.469563+00:00
-- url     : https://prove2.me/submissions/9685338a-d164-4644-b7eb-26f0b8f2db4f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_c2.hex_b5.Thm_Kyprianou_Ch07_pureJumpCenteredUnitBoundedLawWithMarginalControlV1
import Theorems.hex_9c.hex_aa.Thm_Kyprianou_Ch07_pureJumpUBVCreepingInvariantOfMarginalControlV1
import Theorems.hex_70.hex_0f.Thm_Kyprianou_Ch07_centeredUnitBoundedNoCreepFriendlyIdentitiesV1
import Theorems.hex_bd.hex_3e.Thm_Kyprianou_Ch07_unitBandEndpointCentringMomentBoundsV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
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
    (hNoCreep : ¬ (0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1)) :
    ∃ (muUp muDown : Measure ℝ) (K : NNReal),
      ∀ x : ℝ, 0 < x →
        (∫⁻ u : ℝ in Ioi 0, muUp (Ioi (x+u)) * muDown (Ioi u) ∂volume)
          ≤ (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal) ∧
        (∫⁻ z : ℝ in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi)
          ≤ (∫⁻ u : ℝ in Ioi 0, muUp (Ioi u) * muDown (Ioi (x+u)) ∂volume) := by
  obtain ⟨Omega', m', Q, hQ, Y, b', Kp, Kn, R, hY, hNCY, hTY, hUVY, hInt, hMean, hClose⟩ :=
    Kyprianou.Ch07.pureJumpCenteredUnitBoundedLawWithMarginalControlV1
      P X b sigma2 Pi hX hNonCompound hTriplet hGaussianZero hUnboundedVariation
  letI : MeasurableSpace Omega' := m'
  letI : IsProbabilityMeasure Q := hQ
  let Pi' := Pi.restrict (Icc (-1) 1) + (Kp : ENNReal) • Measure.dirac 1 + (Kn : ENNReal) • Measure.dirac (-1)
  have hInv := Kyprianou.Ch07.pureJumpUBVCreepingInvariantOfMarginalControlV1
    P X b sigma2 Pi hX hNonCompound hTriplet hGaussianZero hUnboundedVariation
    Q Y b' Pi' hY hNCY hTY hUVY R hClose
  have hnY : ¬ (0 < Kyprianou.Ch05.creepingProbability Q Y (fun _ => (⊤ : WithTop NNReal)) 1) := fun h => hNoCreep (hInv.mpr h)
  obtain ⟨hsupp, hpos, hneg⟩ := Kyprianou.Ch07.unitBandEndpointCentringMomentBoundsV1 Pi Kp Kn
  obtain ⟨muUp, muDown, hBounds⟩ :=
    Kyprianou.Ch07.centeredUnitBoundedNoCreepFriendlyIdentitiesV1 Q Y b' Pi'
      hY hNCY hTY hUVY hsupp hInt hMean hnY
  refine ⟨muUp, muDown, Kp, fun x hx => ?_⟩
  exact ⟨(hBounds x hx).1.trans (le_of_eq hpos), (hneg x).trans (hBounds x hx).2⟩
