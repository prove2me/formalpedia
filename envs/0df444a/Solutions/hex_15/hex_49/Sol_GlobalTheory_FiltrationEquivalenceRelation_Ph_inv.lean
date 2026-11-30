-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.Ph_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:17:00.251514+00:00
-- url     : https://prove2.me/submissions/5c1b1861-7f9a-4fcf-b228-eaee1f6dc5f5

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_3b.hex_a1.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_comm
import Theorems.hex_54.hex_ff.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_EN
import Theorems.hex_cf.hex_c8.Thm_GlobalTheory_FiltrationEquivalenceRelation_Ph_inner
import Theorems.hex_7a.hex_14.Thm_GlobalTheory_FiltrationEquivalenceRelation_Ph_succ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution (h : Rep E) (hU : KSt E U) (hπ : IsPr π U) {a b : Ix p q} (hab : sameBlock a b) :
    ∀ (k : ℕ) (x y : V), ⟪Ph E π k (E a b x), Ph E π k y⟫_ℂ = ⟪Ph E π k x, Ph E π k (E b a y)⟫_ℂ
  | 0, x, y => by
    simp only [Ph_inner, Ew, Module.End.one_apply]
    rw [hπ.comm h hU hab, hπ.comm h hU (sb_symm hab), h.2.1 a b hab]
  | k + 1, x, y => by
    simp only [Ph_succ]
    have e1 : ∀ c d, Nc E c d (E a b x) = E a b (Nc E c d x) -
      ((if b = c then Nc E a d x else 0) - (if d = a then Nc E c b x else 0)) := fun c d => by
        rw [h.EN hab]; abel
    have e2 : ∀ c d, Nc E c d (E b a y) = E b a (Nc E c d y) -
      ((if a = c then Nc E b d y else 0) - (if d = b then Nc E c a y else 0)) := fun c d => by
        rw [h.EN (sb_symm hab)]; abel
    simp only [e1, e2, map_sub, inner_sub_left, inner_sub_right, solution h hU hπ hab k,
      Finset.sum_sub_distrib, apply_ite (Ph E π k), map_zero,
      apply_ite (fun z => ⟪z, _⟫_ℂ), apply_ite (fun z => ⟪_, z⟫_ℂ)]
    have i1 : ∀ (P : Prop) [Decidable P] (u v : PiLp 2 (fun _ : Fin k → Ix p q × Ix p q => V)),
      ⟪(if P then u else 0), v⟫_ℂ = if P then ⟪u, v⟫_ℂ else 0 := by
        intro P _ u v; split_ifs <;> simp
    have i2 : ∀ (P : Prop) [Decidable P] (u v : PiLp 2 (fun _ : Fin k → Ix p q × Ix p q => V)),
      ⟪u, (if P then v else 0)⟫_ℂ = if P then ⟪u, v⟫_ℂ else 0 := by
        intro P _ u v; split_ifs <;> simp
    simp only [i1, i2]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm (f := fun c d => if b = c then _ else (0 : ℂ)),
      Finset.sum_comm (f := fun c d => if a = c then _ else (0 : ℂ))]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
end GlobalTheory.FiltrationEquivalenceRelation
