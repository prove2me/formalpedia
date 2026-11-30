-- Prove2me | solution 1 for Kyprianou.Ch05.noLandingByJumpInfiniteActivity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:31.716606+00:00
-- url     : https://prove2.me/submissions/952501a6-012b-4b3b-9ba9-062ecda8ed12

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_7d.hex_ce.Thm_Kyprianou_Ch05_potentialSigmaFiniteOfFiniteLaplaceV1
import Theorems.hex_38.hex_46.Thm_Kyprianou_Ch05_creepingPhiPositiveOfInfiniteActivityV1
import Theorems.hex_0e.hex_52.Thm_Kyprianou_Ch05_creepingRationalPassageCoverV1
import Theorems.hex_34.hex_8d.Thm_Kyprianou_Ch05_creepingSingletonKernelZeroV1
import Theorems.hex_93.hex_1e.Thm_Kyprianou_Ch05_killedSubordinatorPotentialLattice
import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_c3.hex_fe.Thm_Kyprianou_Ch05_killedSubordinatorPositiveLevyMeasureV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
open MeasureTheory Filter ProbabilityTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Rational intermediate crossings reduce exact jump landings to
    countably many zero-mass singleton positive overshoot events. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤) :
    ∀ x : Real, 0 < x →
      P {omega : Omega |
        PassageFinite Y death x omega ∧
        passageOvershoot Y death x omega = 0 ∧
        0 < passageUndershoot Y Yleft death x omega} = 0 := by
  obtain ⟨U,hU⟩ := canonicalKilledPotentialFamilyV1 P Y death eta hKilled
  have hp := creepingPhiPositiveOfInfiniteActivityV1
    P Y death eta d Pi Phi hKilled hTriplet hLaplaceLaw hInfinite
  have he := killedPotential_laplaceTransform P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw U hU 0 le_rfl 1 (by norm_num)
  have hfin : (∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂U 0) < ⊤ := by
    have he' : (∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂U 0) =
        (ENNReal.ofReal (Phi 1))⁻¹ := by simpa using he
    rw [he']
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hp)
  letI : SigmaFinite (U 0) := potentialSigmaFiniteOfFiniteLaplaceV1 (U 0) hfin
  letI : SigmaFinite Pi :=
    (killedSubordinatorPositiveLevyMeasureV1 eta d Pi Phi hTriplet).sigmaFinite
  have hatom := (killedSubordinatorPotentialLattice P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw U hU).1 hInfinite 0 le_rfl
  intro x hx
  let E : ℚ → Set Omega := fun r => {w |
    0 < (r : ℝ) ∧ (r : ℝ) < x ∧
    PassageFinite Y death r w ∧ 0 < passageOvershoot Y death r w ∧
    passageOvershoot Y death r w ∈ ({x - (r : ℝ)} : Set ℝ) ∧
    passageUndershoot Y Yleft death r w ∈ Icc 0 (r : ℝ)}
  have hE : ∀ r : ℚ, P (E r) = 0 := by
    intro r
    by_cases hr : 0 < (r : ℝ) ∧ (r : ℝ) < x
    · have heq : E r = {w | PassageFinite Y death r w ∧
          0 < passageOvershoot Y death r w ∧
          passageOvershoot Y death r w ∈ ({x - (r : ℝ)} : Set ℝ) ∧
          passageUndershoot Y Yleft death r w ∈ Icc 0 (r : ℝ)} := by
        ext w
        exact ⟨fun h => h.2.2, fun h => ⟨hr.1,hr.2,h⟩⟩
      rw [heq]
      change positiveJointPassageLaw P Y Yleft death r {x - (r : ℝ)} (Icc 0 (r : ℝ)) = 0
      have hA : ({x - (r : ℝ)} : Set ℝ) ⊆ Ioi 0 := by
        intro z hz
        have hez : z = x - (r : ℝ) := hz
        rw [hez]
        exact sub_pos.mpr hr.2
      rw [killedJointPassageKernel P Y Yleft death eta d Pi Phi hKilled hTriplet
        hLaplaceLaw hLeft U hU r hr.1 _ _ (measurableSet_singleton _)
        measurableSet_Icc hA Subset.rfl]
      exact creepingSingletonKernelZeroV1 (U 0) Pi hatom r x
    · have heq : E r = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact hr ⟨hw.1,hw.2.1⟩
      rw [heq,measure_empty]
  have hsub : ∀ᵐ w ∂P, w ∈ {w | PassageFinite Y death x w ∧
      passageOvershoot Y death x w = 0 ∧
      0 < passageUndershoot Y Yleft death x w} → w ∈ ⋃ r, E r := by
    filter_upwards [creepingRationalPassageCoverV1 P Y Yleft death eta hKilled hLeft x hx]
      with w hw h
    obtain ⟨r,hr⟩ := hw h.1 h.2.1 h.2.2
    exact mem_iUnion.mpr ⟨r,hr⟩
  have hzero : P (⋃ r, E r) = 0 := measure_iUnion_null hE
  exact le_antisymm ((measure_mono_ae hsub).trans_eq hzero) bot_le
