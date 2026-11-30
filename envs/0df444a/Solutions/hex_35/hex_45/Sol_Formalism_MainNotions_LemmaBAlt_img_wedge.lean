-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.img_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:50:26.201964+00:00
-- url     : https://prove2.me/submissions/8d329300-7cca-4e58-9bb9-b41091d9057c

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
import Theorems.hex_b3.hex_63.Thm_Formalism_MainNotions_LemmaBAlt_Wop_apply
import Theorems.hex_f7.hex_47.Thm_Formalism_MainNotions_LemmaBAlt_Wop_anti
import Theorems.hex_ea.hex_f9.Thm_Formalism_MainNotions_LemmaBAlt_Wop_sq
import Theorems.hex_cc.hex_3c.Thm_Formalism_MainNotions_LemmaBAlt_img_insert_max
import Theorems.hex_a5.hex_d6.Thm_Formalism_MainNotions_LemmaBAlt_sg_top
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_28.hex_9a.Thm_Formalism_MainNotions_LemmaBAlt_exterior_sign_insert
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {k : ℕ} {A : Type*} [CommRing A]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (m : Matrix (Fin k) (Fin k) A) (I : Finset (Fin k)) :
    ∀ a, (a ∈ I → Wop (m a) (img m I) = 0) ∧
      (a ∉ I → Wop (m a) (img m I) = exteriorSign A (insert a I) a • img m (insert a I)) := by
  induction I using Finset.induction_on_max with
  | empty =>
    intro a
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    rw [sg_top a ∅ (by simp), one_smul, img_insert_max m a ∅ (by simp), Wop_apply]
  | insert b s hb ih =>
    have hbs : b ∉ s := fun h => lt_irrefl b (hb b h)
    have himg : img m (insert b s) = Wop (m b) (img m s) := by
      rw [img_insert_max m b s hb, Wop_apply]
    intro a
    have hanti : ∀ v, Wop (m a) (Wop (m b) v) = -(Wop (m b) (Wop (m a) v)) := fun v => by
      have h := congrArg (fun f => f v) (Wop_anti (m a) (m b))
      simpa only [Module.End.mul_apply, LinearMap.neg_apply] using h
    constructor
    · intro ha
      rcases Finset.mem_insert.1 ha with rfl | ha'
      · rw [himg]
        have h := congrArg (fun f => f (img m s)) (Wop_sq (m a))
        simpa only [Module.End.mul_apply, LinearMap.zero_apply] using h
      · rw [himg, hanti, (ih a).1 ha', map_zero, neg_zero]
    · intro ha
      have hab : a ≠ b := fun h => ha (h ▸ Finset.mem_insert_self b s)
      have has : a ∉ s := fun h => ha (Finset.mem_insert_of_mem h)
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hins : ∀ x ∈ insert a s, x < b := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hlt
          · exact hb x hx
        have hba : b ∉ insert a s := by simp [Ne.symm hab, hbs]
        rw [himg, hanti, (ih a).2 has, map_smul, Wop_apply, ← img_insert_max m b (insert a s) hins,
          Finset.insert_comm a b s, exterior_sign_insert b a (insert a s), if_pos ⟨hba, hlt⟩, neg_one_mul, neg_smul]
      · have hins : ∀ x ∈ insert b s, x < a := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hgt
          · exact (hb x hx).trans hgt
        rw [sg_top a (insert b s) hins, one_smul, img_insert_max m a (insert b s) hins, Wop_apply]
end Formalism.MainNotions.LemmaBAlt
