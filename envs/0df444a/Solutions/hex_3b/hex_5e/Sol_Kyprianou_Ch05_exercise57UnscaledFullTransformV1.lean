-- Prove2me | solution 1 for Kyprianou.Ch05.exercise57UnscaledFullTransformV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:28:16.940069+00:00
-- url     : https://prove2.me/submissions/f6b398a2-37a9-430a-9557-8b4a795eb920

import Theorems.hex_cd.hex_b7.Thm_Kyprianou_Ch05_positiveWeightedPassageSpatialIntegrableV1
import Theorems.hex_dd.hex_d8.Thm_Kyprianou_Ch05_unkilledCreepingLaplaceFromJumpTransformV1
import Theorems.hex_b3.hex_ea.Thm_Kyprianou_Ch05_jointPassageMomentPartitionAlmostEveryBarrierV1
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Theorems.hex_e9.hex_06.Thm_Kyprianou_Ch05_exercise57JumpTransformV1
import Theorems.hex_ea.hex_51.Thm_Kyprianou_Ch05_zeroExponentJointPassageMomentV1
import Theorems.hex_1c.hex_0d.Thm_Kyprianou_Ch05_unkilledZeroExponentForcesAllZeroV1
import Theorems.hex_55.hex_e4.Thm_Kyprianou_Ch05_killedLaplaceExponent_nonneg
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The unscaled full first-passage transform including continuous crossings. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (q beta gamma : Real) (hb : 0 ≤ beta) (hg : 0 ≤ gamma) (hq : gamma < q) :
    (∫ x in Ioi (0 : Real), Real.exp (-q*x)*
      jointFirstPassageMoment P Y Yleft death beta gamma x false) =
      (Phi q-Phi gamma)/((q-gamma)*Phi (q+beta)) := by
  have hq' : 0 < q := hg.trans_lt hq
  have hqb : 0 < q+beta := add_pos_of_pos_of_nonneg hq' hb
  by_cases h1 : 0 < Phi 1
  · have hF (x : Real) (_ : 0 < x) :=
      unkilledPassageAEFromPositiveLaplaceV1 P Y death Phi hKilled hLaplaceLaw h1 x
    have hJ := positiveWeightedPassageSpatialIntegrableV1 P Y Yleft death d Pi Phi U
      hKilled hTriplet hLaplaceLaw hLeft hPotential h1 q beta gamma hq' hb hg
    have hC := unkilledCreepingLaplaceFromJumpTransformV1 P Y Yleft death d Pi Phi U
      hKilled hTriplet hLaplaceLaw hLeft hPotential h1 (q+beta) hqb
    have hA := jointPassageMomentPartitionAlmostEveryBarrierV1 P Y Yleft death
      hKilled hLeft beta gamma hb hg hF
    have he : (fun x => Real.exp (-q*x)*jointFirstPassageMoment P Y Yleft death beta gamma x false) =ᵐ[
        volume.restrict (Ioi (0 : Real))]
        (fun x => Real.exp (-q*x)*jointFirstPassageMoment P Y Yleft death beta gamma x true +
          Real.exp (-(q+beta)*x)*creepingProbability P Y death x) := by
      filter_upwards [hA] with x hx
      rw [hx,mul_add,← mul_assoc,← Real.exp_add]
      congr 3
      ring
    rw [integral_congr_ae he,integral_add hJ hC.1,
      exercise57JumpTransformV1 P Y Yleft death d Pi Phi U hKilled hTriplet hLaplaceLaw
        hPotential hLeft beta gamma q hb hg hq,hC.2]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · have hz : Phi 1 = 0 := le_antisymm (le_of_not_gt h1)
      (killedLaplaceExponent_nonneg 0 d Pi Phi hTriplet 1 zero_le_one)
    have hzero := (unkilledZeroExponentForcesAllZeroV1 P Y death Phi hKilled
      hLaplaceLaw 1 zero_lt_one hz).2
    rw [hzero (q+beta) hqb.le,mul_zero,div_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [zeroExponentJointPassageMomentV1 P Y death Phi hKilled hLaplaceLaw Yleft
      hz x beta gamma hx false,mul_zero]
    rfl
