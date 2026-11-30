-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.restJointDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:17:06.224128+00:00
-- url     : https://prove2.me/submissions/e9f4244f-2667-4fb8-8ab1-52bda27e685b

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Theorems.hex_e5.hex_93.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_component_sum_iff
import Theorems.hex_42.hex_fc.Thm_Formalism_MainNotions_G_ColumnFamilies_projector_product_fixed
import Theorems.hex_8a.hex_a6.Thm_Formalism_MainNotions_G_ColumnFamilies_projector_product_kill
import Theorems.hex_fe.hex_00.Thm_Formalism_MainNotions_G_ColumnFamilies_projector_product_mem_component
import Theorems.hex_d4.hex_2d.Thm_Formalism_MainNotions_G_ColumnFamilies_projector_product_stable
import Theorems.hex_ca.hex_b3.Thm_Formalism_MainNotions_G_ColumnFamilies_strict_joint_lower_le
import Theorems.hex_6f.hex_a9.Thm_Formalism_MainNotions_G_ColumnFamilies_sub_projector_product_mem_strict
import Theorems.hex_7e.hex_66.Thm_Formalism_MainNotions_G_ColumnFamilies_joint_lower_part_eq_span
import Theorems.hex_8e.hex_a0.Thm_Formalism_MainNotions_G_ColumnFamilies_strict_joint_lower_eq_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : RestJointDim := by
  intro K V _ _ _ κ _ _ Λ X _ J lam
  classical
  haveI : Fintype X := Fintype.ofFinite X
  haveI hPl : FiniteDimensional K J.Pl := J.span ▸ FiniteDimensional.span_of_finite K (Set.finite_range J.b)
  set U := J.Pl ⊓ ⨅ i, J.W i (lam i) with hU
  haveI : FiniteDimensional K U := Submodule.finiteDimensional_of_le (inf_le_left : U ≤ J.Pl)
  haveI : FiniteDimensional K (strictJointLower J lam) :=
    Submodule.finiteDimensional_of_le ((strict_joint_lower_le J lam).trans inf_le_left)
  have hl : ∀ i, i ∈ (Finset.univ : Finset κ).toList := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  set l := (Finset.univ : Finset κ).toList
  have hPU : ∀ x ∈ J.Pl, projectorProduct J lam l x ∈ U := fun x hx =>
    Submodule.mem_inf.mpr ⟨projector_product_stable J lam l J.Pl J.stab x hx,
      (Submodule.mem_iInf _).mpr fun i => projector_product_mem_component J lam l i (hl i) x⟩
  have hfix : ∀ x ∈ U, projectorProduct J lam l x = x := fun x hx =>
    projector_product_fixed J lam l x fun i => (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp hx).2 i
  have hkill : ∀ y ∈ strictJointLower J lam, projectorProduct J lam l y = 0 := by
    intro y hy
    refine Submodule.iSup_induction (fun j => strictLowerPart J lam j) (motive := fun z => projectorProduct J lam l z = 0) hy
      (fun j z hz => ?_) (map_zero _) (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
    have hz' := (Submodule.mem_inf.mp hz).2
    rw [mem_component_sum_iff] at hz'
    exact projector_product_kill J lam l j (hl j) z (hz' (lam j) (fun h => h.2.2 rfl))
  have hUle : U ≤ jointLowerPart J lam := by
    intro x hx
    have hx' := Submodule.mem_inf.mp hx
    simp only [jointLowerPart, Submodule.mem_inf, Submodule.mem_iInf]
    refine ⟨hx'.1, fun i => ?_⟩
    rw [mem_component_sum_iff]
    intro a ha
    have hxi := (Submodule.mem_iInf _).mp hx'.2 i
    by_cases hal : a = lam i
    · subst hal
      have hnd : ¬ J.dom i (lam i) := fun hd => ha ⟨hd, J.le_refl i _⟩
      rw [J.bot i _ hnd, Submodule.mem_bot] at hxi
      rw [hxi, map_zero]
    · exact (J.sys i).zero_on a (lam i) (Ne.symm hal) x hxi
  have hsup : U ⊔ strictJointLower J lam = jointLowerPart J lam := by
    apply le_antisymm (sup_le hUle (strict_joint_lower_le J lam))
    intro x hx
    have hxP : x ∈ J.Pl := (Submodule.mem_inf.mp hx).1
    have hsplit : x = projectorProduct J lam l x + (x - projectorProduct J lam l x) := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup (hPU x hxP) (sub_projector_product_mem_strict J lam l x hx)
  have hinf : U ⊓ strictJointLower J lam = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h1 := hfix x (Submodule.mem_inf.mp hx).1
    have h2 := hkill x (Submodule.mem_inf.mp hx).2
    rw [Submodule.mem_bot, ← h1, h2]
  have hfin : ∀ s : Set X, Module.finrank K (Submodule.span K (J.b '' s)) = Nat.card s := by
    intro s
    rw [Set.image_eq_range]
    exact (finrank_span_eq_card (J.li.comp _ Subtype.val_injective)).trans Nat.card_eq_fintype_card.symm
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U (strictJointLower J lam)
  rw [hsup, hinf, finrank_bot, add_zero, joint_lower_part_eq_span, strict_joint_lower_eq_span, hfin, hfin] at hdim
  have hset : {x | ∀ i, J.P x i ∈ lowerLabels J lam i} =
      {x | (∀ i, J.P x i ∈ lowerLabels J lam i) ∧ J.P x ≠ lam} ∪ {x | J.P x = lam} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro h
      by_cases hx : J.P x = lam
      · exact Or.inr hx
      · exact Or.inl ⟨h, hx⟩
    · rintro (h | h)
      · exact h.1
      · intro i
        have hd := J.Pdom x i
        rw [h] at hd ⊢
        exact ⟨hd, J.le_refl i _⟩
  have hdisj : Disjoint {x | (∀ i, J.P x i ∈ lowerLabels J lam i) ∧ J.P x ≠ lam} {x | J.P x = lam} := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact h1.2 h2
  have hcard : Nat.card {x | ∀ i, J.P x i ∈ lowerLabels J lam i} =
      Nat.card {x | (∀ i, J.P x i ∈ lowerLabels J lam i) ∧ J.P x ≠ lam} + Nat.card {x // J.P x = lam} := by
    rw [hset, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    rfl
  omega
end Formalism.MainNotions.G.ColumnFamilies
