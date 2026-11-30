-- Prove2me | solution 1 for Kyprianou.Ch05.positiveDriftPotentialDominatedVolumeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:20:33.045029+00:00
-- url     : https://prove2.me/submissions/11323672-5f2d-4140-8985-a298cf8c7e5b

import Theorems.hex_50.hex_89.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoPositiveDriftV1
import Theorems.hex_6b.hex_2b.Thm_Kyprianou_Ch05_killedPotentialRestrictedPositiveOfStrictMonoV1
import Theorems.hex_e7.hex_2f.Thm_Kyprianou_Ch05_creepingProbabilityOccupationMeasurePositiveDriftV1
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- The occupation density is bounded by one divided by the drift. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * (Phi theta-eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hd : 0 < d)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U) :
    U 0 ≤ (ENNReal.ofReal d)⁻¹ • (volume : Measure Real) := by
  have hstrict := killedSubordinatorStrictMonoPositiveDriftV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hd
  have hr := killedPotentialRestrictedPositiveOfStrictMonoV1 P Y death eta hKilled
    hstrict U hPotential
  have hId := creepingProbabilityOccupationMeasurePositiveDriftV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hd U hPotential
  rw [hr] at hId
  have hle : ENNReal.ofReal d • U 0 ≤ (volume : Measure Real) := by
    rw [← hId]
    calc
      _ ≤ ((volume : Measure Real).restrict (Ioi 0)).withDensity 1 :=
        withDensity_mono (Eventually.of_forall fun t =>
          ENNReal.ofReal_le_one.mpr (creepingProbabilityRangeV1 P Y death t).2)
      _ ≤ _ := by rw [withDensity_one]; exact Measure.restrict_le_self
  intro s
  have h := hle s
  rw [Measure.smul_apply,smul_eq_mul] at h
  rw [Measure.smul_apply,smul_eq_mul]
  calc
    U 0 s = (ENNReal.ofReal d)⁻¹ * (ENNReal.ofReal d * U 0 s) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hd))
        ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_left h ((ENNReal.ofReal d)⁻¹)
