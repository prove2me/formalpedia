-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_step_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:11:05.811748+00:00
-- url     : https://prove2.me/submissions/5f35fd53-6ac9-49d1-be73-f01aa19d9fca

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
import Theorems.hex_2b.hex_7e.Thm_GroundTheory_PAdicHodge_TeichLift_intEval_apply
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_a2.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annIoc
import Theorems.hex_77.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annRadOf
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b1.hex_f7.Thm_GroundTheory_PAdicHodge_TeichLift_coreVal_coreOf
import Theorems.hex_99.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_exists_lift_value
import Theorems.hex_38.hex_78.Thm_GroundTheory_PAdicHodge_TeichLift_teich_mem_int
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annIoc
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annRadOf
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coreVal_coreOf
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {P Q : T.Pt} {δ : ℝ} (hrad : T.ptRad Q.1 = T.ptRad P.1) (hδ : δ < T.ptRad P.1)
    (hv : ‖T.ptE P.2 (Q.1 : Γ)‖ ≤ δ) :
    ∃ (q : T.int) (z : L) (V : Γ), IsUnit q ∧ ‖z‖ ≤ δ ∧ V ∈ T.int ∧
      (Q.1 : Γ) = P.1 * q + T.teich z * V := by
  have hr1 := T.ptRad_lt_one' P.2
  have hw1 : ‖T.ptE P.2 (Q.1 : Γ)‖ ≤ 1 := hv.trans (hδ.trans hr1).le
  obtain ⟨z, hz, V, hV, hzV⟩ := T.exists_lift_value P.2 hw1
  have hz1 : ‖z‖ ≤ 1 := hz ▸ hw1
  set W : T.int := ⟨T.teich z * V, T.int.mul_mem (T.teich_mem_int hz1) hV⟩
  have h0 : T.toUntilt P.1 (Q.1 - W) = 0 := by
    rw [← T.toUntiltField_eq_zero_iff P]
    change T.intEval P.2 (Q.1 - W) = 0
    rw [map_sub, intEval_apply, intEval_apply]
    show T.ptE P.2 (Q.1 : Γ) - T.ptE P.2 (T.teich z * V) = 0
    rw [hzV, sub_self]
  obtain ⟨B, hB, hQB⟩ := (T.toUntilt_eq_zero_iff).1 h0
  refine ⟨⟨B, hB⟩, z, V, ?_, hz ▸ hv, hV, ?_⟩
  · rw [T.isUnit_int_iff]
    have hred : T.red (Q.1 : Γ) = T.red (P.1 : Γ) * T.red B + z * T.red V := by
      have : (Q.1 : Γ) = P.1 * B + T.teich z * V := by
        have h := hQB
        simp only [AddSubgroupClass.coe_sub] at h
        rw [show (W : Γ) = T.teich z * V from rfl] at h
        linear_combination h
      rw [this, map_add, map_mul, map_mul, red_teich]
    have hQ : ‖T.red (Q.1 : Γ)‖ = T.ptRad P.1 := by rw [← coeff_zero, ← hrad]; rfl
    have hP : ‖T.red (P.1 : Γ)‖ = T.ptRad P.1 := by rw [← coeff_zero]; rfl
    have hzV' : ‖z * T.red V‖ < T.ptRad P.1 := by
      rw [norm_mul]
      calc ‖z‖ * ‖T.red V‖ ≤ δ * 1 :=
            mul_le_mul (hz ▸ hv) (T.norm_red_le_one V hV) (norm_nonneg _) ((norm_nonneg _).trans (hz ▸ hv))
        _ < T.ptRad P.1 := by rw [mul_one]; exact hδ
    have hPB : ‖T.red (P.1 : Γ) * T.red B‖ = T.ptRad P.1 := by
      have e : T.red (P.1 : Γ) * T.red B = T.red (Q.1 : Γ) - z * T.red V := by rw [hred]; ring
      rw [e, ultra_norm_sub_eq_left (by rw [hQ]; exact hzV'), hQ]
    rw [norm_mul, hP] at hPB
    have hr0 := T.ptRad_pos' P.2
    field_simp at hPB
    linarith [hPB]
  · have h := hQB
    simp only [AddSubgroupClass.coe_sub] at h
    rw [show (W : Γ) = T.teich z * V from rfl] at h
    show (Q.1 : Γ) = P.1 * B + T.teich z * V
    linear_combination h
end GroundTheory.PAdicHodge.TeichLift
