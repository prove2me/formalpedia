-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_exists_bddB_eq___mul_add_6d3e9472df63
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:02:49.138283+00:00
-- url     : https://prove2.me/submissions/1e9f6bdd-f721-4fa3-8153-c1a461967965

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Theorems.hex_99.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_exists_lift_value
import Theorems.hex_2d.hex_5d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___mul_of_ptE_eq_zero_9b3752d4741b
import Theorems.hex_c9.hex_6b.Thm_GroundTheory_PAdicHodge_TeichLift_ptEvalB_bddB
import Theorems.hex_93.hex_2e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptE___pow_dac862aae13e
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_e9.hex_41.Thm_GroundTheory_PAdicHodge_TeichLift_ptE_neg
import Theorems.hex_38.hex_78.Thm_GroundTheory_PAdicHodge_TeichLift_teich_mem_int
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {U : Γ} (hU : T.IsBddElt U) (N : ℕ)
    (hw : ‖T.ptEvalB hξ (T.bddB U N)‖ ≤ 1) :
    ∃ Y : Γ, T.IsBddElt Y ∧ ∃ z : L, ‖z‖ = ‖T.ptEvalB hξ (T.bddB U N)‖ ∧ ∃ V ∈ T.int,
      T.bddB U N = algebraMap Γ T.B ξ * T.bddB Y N + algebraMap Γ T.B (T.teich z * V) := by
  obtain ⟨z, hz, V, hV, hzV⟩ := T.exists_lift_value hξ hw
  have hr0 := T.ptRad_pos' hξ
  have hr1 := T.ptRad_lt_one' hξ
  have hzVint : T.teich z * V ∈ T.int := by
    have hz1 : ‖z‖ ≤ 1 := hz ▸ hw
    exact T.int.mul_mem (T.teich_mem_int hz1) hV
  have hπint : T.π ^ N * (T.teich z * V) ∈ T.int := T.int.mul_mem (T.int.pow_mem T.π_mem_int N) hzVint
  have hbdd1 : T.IsBddElt (T.π ^ N * (T.teich z * V)) :=
    ⟨1, one_ne_zero, by simp, by rw [T.teich_one, one_mul]; exact hπint⟩
  have hW : T.IsBddElt (U - T.π ^ N * (T.teich z * V)) := hU.sub T hbdd1
  have hUc := T.convergesAt_of_isBddElt hU hr0 hr1
  have h1c := T.convergesAt_of_isBddElt hbdd1 hr0 hr1
  have hW0 : T.ptE hξ (U - T.π ^ N * (T.teich z * V)) = 0 := by
    rw [sub_eq_add_neg, T.ptE_add hξ hUc (T.convergesAt_zcoeff_neg hr0 hr1 h1c), T.ptE_neg hξ h1c,
      T.ptE_mul hξ (T.convergesAt_of_mem_int (T.int.pow_mem T.π_mem_int N) hr0 hr1)
        (T.convergesAt_of_mem_int hzVint hr0 hr1), ptE_π_pow, hzV, T.ptEvalB_bddB hξ U N]
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (T.ptPi_ne_zero hξ), add_neg_cancel, zpow_zero,
      one_mul, add_neg_cancel]
  obtain ⟨Y, hY, hWY⟩ := T.exists_eq_ξ_mul_of_ptE_eq_zero hξ hW hW0
  refine ⟨Y, hY, z, hz, V, hV, ?_⟩

  have hπ : IsUnit (algebraMap Γ T.B T.π ^ N) := (IsLocalization.Away.algebraMap_isUnit T.π).pow N
  refine hπ.mul_left_injective ?_
  simp only
  rw [T.bddB_mul_pow, add_mul, mul_assoc, T.bddB_mul_pow, ← map_mul, ← map_pow, ← map_mul,
    ← map_add, ← hWY]
  congr 1; ring
end GroundTheory.PAdicHodge.TeichLift
