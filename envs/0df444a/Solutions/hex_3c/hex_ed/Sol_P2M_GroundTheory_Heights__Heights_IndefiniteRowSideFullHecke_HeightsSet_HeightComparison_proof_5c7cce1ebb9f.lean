-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_HeightComparison_proof_5c7cce1ebb9f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:42:09.965333+00:00
-- url     : https://prove2.me/submissions/a633edbd-f5ca-490a-b656-472f8bea2979

import Mathlib
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_c8.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Comparison
import Definitions.hex_af.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_ImportsAlt
import Theorems.hex_e3.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_exists_chartMon_bound_d59f0233b978
import Theorems.hex_84.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_exists_chartMon_notMem_e87367534077
import Theorems.hex_a8.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_constLine_le_01b8fc7367e5
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_invLine_68acaf41f64a
import Theorems.hex_ef.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_nonneg_e78e6ba11343
import Theorems.hex_d2.hex_02.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_powLine_73e11ea1afb0
import Theorems.hex_f2.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_inter_tensor_535c04646f1c
import Theorems.hex_f6.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_constLine_57fa38cec3e1
import Theorems.hex_9e.hex_32.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_invLine_08664d56f432
import Theorems.hex_4c.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_powLine_0fa680ec5448
import Theorems.hex_ca.hex_55.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_tensor_4ba53c5a7da7
import Theorems.hex_e0.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_powLine_a_f9bfe1b1482d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
namespace HeightComparison
theorem _root_.solution (hV : CurveDivVertical.Statement) : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet.HeightComparison.Statement := by
  intro K _ ι _ I A H hI hA hH hHa
  set m : ℕ := ∑ k, (A.a k).natAbs
  have hm : ∀ k, (A.a k).natAbs ≤ m := fun k ↦
    Finset.single_le_sum (f := fun k ↦ (A.a k).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k)
  have hHk : ∀ k, H.a k = 1 := fun k ↦ by rw [hHa]; rfl
  set Ep := (powLine H m).tensor (invLine A)
  set Em := (powLine H m).tensor A
  have hPow := isSmoothHerm_powLine hH m
  have hEp : IsSmoothHerm Ep := isSmoothHerm_tensor hPow (isSmoothHerm_invLine hA)
  have hEm : IsSmoothHerm Em := isSmoothHerm_tensor hPow hA
  set dp : K → ℕ := fun k ↦ ((m : ℤ) - A.a k).toNat
  set dm : K → ℕ := fun k ↦ ((m : ℤ) + A.a k).toNat
  have hdp : ∀ k, Ep.a k = dp k := fun k ↦ by
    have := hm k
    show (powLine H m).a k + -A.a k = (((m : ℤ) - A.a k).toNat : ℤ)
    rw [powLine_a, hHk]
    omega
  have hdm : ∀ k, Em.a k = dm k := fun k ↦ by
    have := hm k
    show (powLine H m).a k + A.a k = (((m : ℤ) + A.a k).toNat : ℤ)
    rw [powLine_a, hHk]
    omega
  obtain ⟨Mp, hMp1, hMp⟩ := exists_chartMon_bound hEp hdp
  obtain ⟨Mm, hMm1, hMm⟩ := exists_chartMon_bound hEm hdm
  have hMp0 : 0 < Mp := by linarith
  have hMm0 : 0 < Mm := by linarith
  set C := max (Real.log Mp) (Real.log Mm)
  refine ⟨m, C, fun W hW ↦ ?_⟩
  have hC : 0 ≤ C := le_max_of_le_left (Real.log_nonneg hMp1)
  unfold height
  rcases Nat.eq_zero_or_pos (degC W) with hdeg | hdeg
  · simp [hdeg, hC]
  obtain ⟨c, hc⟩ := exists_chartMon_notMem hW
  have hp := inter_nonneg I hV hI hW (isSmoothHerm_tensor hEp (isSmoothHerm_constLine Mp hMp0))
    (d := dp) (fun k ↦ by show Ep.a k + 0 = _; rw [add_zero, hdp k]) c (hc dp)
    (fun z hz ↦ by show _ ≤ Ep.h z * Mp; rw [mul_comm]; exact hMp c z hz.1)
  have hn := inter_nonneg I hV hI hW (isSmoothHerm_tensor hEm (isSmoothHerm_constLine Mm hMm0))
    (d := dm) (fun k ↦ by show Em.a k + 0 = _; rw [add_zero, hdm k]) c (hc dm)
    (fun z hz ↦ by show _ ≤ Em.h z * Mm; rw [mul_comm]; exact hMm c z hz.1)
  rw [inter_tensor I hI hW hEp (isSmoothHerm_constLine Mp hMp0),
    inter_tensor I hI hW hPow (isSmoothHerm_invLine hA), inter_powLine I hI hW hH,
    inter_invLine I hI hW hA] at hp
  rw [inter_tensor I hI hW hEm (isSmoothHerm_constLine Mm hMm0), inter_tensor I hI hW hPow hA,
    inter_powLine I hI hW hH] at hn
  have hcp := inter_constLine_le I hI hW hMp0 hMp1 hdeg
  have hcn := inter_constLine_le I hI hW hMm0 hMm1 hdeg
  have hD : (0 : ℝ) < degC W := by exact_mod_cast hdeg
  have hCp : Real.log Mp * degC W ≤ C * degC W :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le
  have hCn : Real.log Mm * degC W ≤ C * degC W :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hD.le
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, add_mul, mul_assoc, div_mul_cancel₀ _ hD.ne', abs_le]
  constructor <;> linarith
end HeightComparison
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
