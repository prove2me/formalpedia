-- Prove2me | solution 1 for GlobalTheory.CompactHarm.mem_iff_jointTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:14:45.989128+00:00
-- url     : https://prove2.me/submissions/537feeca-6553-464d-830f-951686a3d88e

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Theorems.hex_22.hex_0b.Thm_GlobalTheory_CompactHarm_fockFirstAction_matrixUnit_eq
import Theorems.hex_ed.hex_82.Thm_GlobalTheory_CompactHarm_fock_action_left_block
import Theorems.hex_05.hex_14.Thm_GlobalTheory_CompactHarm_fock_action_right_block
import Theorems.hex_bb.hex_16.Thm_GlobalTheory_CompactHarm_mem_hwSub_iff
import Theorems.hex_07.hex_b7.Thm_GlobalTheory_CompactHarm_mem_harm1_iff
import Theorems.hex_06.hex_7b.Thm_GlobalTheory_CompactHarm_mem_span_harm1_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm
open GlobalTheory GlobalTheory.CompactHarm
variable {m k l : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (μ : Ix m 0 → ℚ) (μ' : Ix k l → ℚ) (P : Pol m 0 k l) :
    P ∈ hwSub (fockAct1 m 0 k l) μ ⊓ hwSub (fockAct2 m 0 k l) μ' ⊓
      Submodule.span ℂ (harm1 m 0 k l) ↔
    JointTop (zVar m k l) (yVar' m k l) (fun i => (shiftNu (cPair k l) μ (.inl i) : ℚ))
      (fun c => (shiftNu (cPair m 0) μ' (.inl c) : ℚ))
      (fun d => (-shiftNu (cPair m 0) μ' (.inr d.rev) : ℚ)) P := by
  simp only [Submodule.mem_inf, mem_hwSub_iff, mem_span_harm1_iff, mem_harm1_iff, JointTop,
    Sum.forall, posC, IsEmpty.forall_iff, false_imp_iff, implies_true, and_true, true_and,
    fockFirstAction_matrixUnit_eq, fock_action_left_block, if_true, shiftNu]
  have e1 : (∀ a b : Fin m, a < b → mixedOp ℂ (zVar m k l) (yVar' m k l) a b P +
      (if a = b then ((cPair k l : ℚ) : ℂ) else 0) • P = 0) ↔
      ∀ a b : Fin m, a < b → mixedOp ℂ (zVar m k l) (yVar' m k l) a b P = 0 :=
    forall₃_congr fun a b h => by simp [h.ne]
  have e2 : (∀ a b : Fin k, a < b → rowOp ℂ (zVar m k l) a b P +
      (if a = b then ((cPair m 0 : ℚ) : ℂ) else 0) • P = 0) ↔
      ∀ a b : Fin k, a < b → rowOp ℂ (zVar m k l) a b P = 0 :=
    forall₃_congr fun a b h => by simp [h.ne]
  have e3 : (∀ a b : Fin l, a < b → fockAct2 m 0 k l (Eab (.inr a) (.inr b)) P = 0) ↔
      ∀ a b : Fin l, a < b → rowOp ℂ (yVar' m k l) a b P = 0 := by
    constructor
    · intro h a b hab
      have := h _ _ (Fin.rev_lt_rev.2 hab)
      rw [fock_action_right_block] at this
      simpa [hab.ne'] using this
    · intro h a b hab
      rw [← a.rev_rev, ← b.rev_rev, fock_action_right_block, h _ _ (Fin.rev_lt_rev.2 hab)]
      simp [hab.ne]
  have e4 : (∀ a : Fin l, fockAct2 m 0 k l (Eab (.inr a) (.inr a)) P = (μ' (.inr a) : ℂ) • P) ↔
      ∀ a : Fin l, rowOp ℂ (yVar' m k l) a a P =
        ((-(μ' (.inr a.rev) + cPair m 0) : ℚ) : ℂ) • P := by
    rw [← Fin.revPerm.forall_congr_right]
    refine forall_congr' fun a => ?_
    rw [Fin.revPerm_apply, fock_action_right_block, if_pos rfl, sub_eq_iff_eq_add, neg_eq_iff_eq_neg]
    push_cast
    rw [neg_smul, add_smul]
  simp only [e1, e2, e3, e4, Rat.cast_sub, sub_smul, eq_sub_iff_add_eq]
  tauto
end GlobalTheory.CompactHarm
