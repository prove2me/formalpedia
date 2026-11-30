-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__class_count_fibres_93c1e6f5181a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:04:05.679502+00:00
-- url     : https://prove2.me/submissions/6c67f1b9-68f4-4528-a626-bb2868b2120f

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {α β : Type} (X : Set α) (R : α → α → Prop) (hR : Equivalence R) (φ : α → β) (B : Set β)
    (hφ : ∀ a ∈ X, φ a ∈ B) (K : ℝ≥0∞) (hK : ∀ y ∈ B, (cntCl {a | a ∈ X ∧ φ a = y} R : ℝ≥0∞) ≤ K) :
    (cntCl X R : ℝ≥0∞) ≤ (B.encard : ℝ≥0∞) * K := by
  set OO : Set (Set α) := {O | ∃ a ∈ X, O = {b | b ∈ X ∧ R a b}} with hOO
  have hrep : ∀ O : OO, ∃ a ∈ X, (O : Set α) = {b | b ∈ X ∧ R a b} := fun O => O.2
  choose rep hrepX hrepE using hrep
  let S : β → Set (Set α) := fun y => {O | ∃ h : O ∈ OO, φ (rep ⟨O, h⟩) = y}
  have hS : ∀ y, (S y).encard ≤ cntCl {a | a ∈ X ∧ φ a = y} R := by
    intro y
    have hinj : Set.InjOn (fun O : Set α => O ∩ {a | φ a = y}) (S y) := by
      rintro O₁ ⟨h₁, hy₁⟩ O₂ ⟨h₂, hy₂⟩ hEq
      have e₁ := hrepE ⟨O₁, h₁⟩
      have e₂ := hrepE ⟨O₂, h₂⟩
      simp only at e₁ e₂
      have q₁ := Set.ext_iff.1 e₁
      have q₂ := Set.ext_iff.1 e₂
      have m₁ : rep ⟨O₁, h₁⟩ ∈ O₁ ∩ {a | φ a = y} := ⟨(q₁ _).2 ⟨hrepX _, hR.refl _⟩, hy₁⟩
      have hEq' : O₁ ∩ {a | φ a = y} = O₂ ∩ {a | φ a = y} := hEq
      have m₂ : rep ⟨O₁, h₁⟩ ∈ O₂ := ((Set.ext_iff.1 hEq' _).1 m₁).1
      have r21 : R (rep ⟨O₂, h₂⟩) (rep ⟨O₁, h₁⟩) := ((q₂ _).1 m₂).2
      ext b
      rw [q₁ b, q₂ b]
      constructor
      · rintro ⟨hb, hr⟩; exact ⟨hb, hR.trans r21 hr⟩
      · rintro ⟨hb, hr⟩; exact ⟨hb, hR.trans (hR.symm r21) hr⟩
    rw [← hinj.encard_image]
    unfold cntCl
    apply Set.encard_le_encard
    rintro _ ⟨O, ⟨h, hy⟩, rfl⟩
    refine ⟨rep ⟨O, h⟩, ⟨hrepX _, hy⟩, ?_⟩
    have e := hrepE ⟨O, h⟩
    simp only at e
    have q := Set.ext_iff.1 e
    show O ∩ {a | φ a = y} = _
    ext b
    constructor
    · rintro ⟨hbO, hy'⟩
      obtain ⟨hb, hr⟩ := (q b).1 hbO
      exact ⟨⟨hb, hy'⟩, hr⟩
    · rintro ⟨⟨hb, hy'⟩, hr⟩; exact ⟨(q b).2 ⟨hb, hr⟩, hy'⟩
  have hcover : OO ⊆ ⋃ y ∈ B, S y := by
    intro O hO
    simp only [Set.mem_iUnion]
    exact ⟨φ (rep ⟨O, hO⟩), hφ _ (hrepX _), hO, rfl⟩
  have hSK : ∀ y ∈ B, ((S y).encard : ℝ≥0∞) ≤ K := fun y hy =>
    le_trans (ENat.toENNReal_le.2 (hS y)) (hK y hy)
  show (OO.encard : ℝ≥0∞) ≤ _
  by_cases hB : B.Finite
  · have h1 : OO.encard ≤ ∑ y ∈ hB.toFinset, (S y).encard := by
      refine le_trans (Set.encard_le_encard ?_) (Finset.set_encard_biUnion_le hB.toFinset S)
      intro O hO
      have := hcover hO
      simpa using this
    have h2 : ((∑ y ∈ hB.toFinset, (S y).encard : ℕ∞) : ℝ≥0∞) = ∑ y ∈ hB.toFinset, ((S y).encard : ℝ≥0∞) :=
      map_sum ENat.toENNRealRingHom _ _
    calc (OO.encard : ℝ≥0∞) ≤ ((∑ y ∈ hB.toFinset, (S y).encard : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 h1
      _ = ∑ y ∈ hB.toFinset, ((S y).encard : ℝ≥0∞) := h2
      _ ≤ ∑ _y ∈ hB.toFinset, K := Finset.sum_le_sum fun y hy => hSK y (by simpa using hy)
      _ = (B.encard : ℝ≥0∞) * K := by
        rw [Finset.sum_const, nsmul_eq_mul, hB.encard_eq_coe_toFinset_card]; rfl
  · have hinf : B.encard = ⊤ := Set.Infinite.encard_eq hB
    rw [hinf, ENat.toENNReal_top]
    by_cases hK0 : K = 0
    · have hemp : OO = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro O hO
        have := hcover hO
        simp only [Set.mem_iUnion] at this
        obtain ⟨y, hy, hOy⟩ := this
        have h0 : ((S y).encard : ℝ≥0∞) ≤ 0 := hK0 ▸ hSK y hy
        have h0' : (S y).encard = 0 := by
          have : ((S y).encard : ℝ≥0∞) = 0 := le_antisymm h0 bot_le
          simpa using this
        rw [Set.encard_eq_zero] at h0'
        rw [h0'] at hOy
        exact hOy
      rw [hemp]; simp
    · rw [ENNReal.top_mul hK0]; exact le_top
end Formalism.MainNotions.BridgeLemma₂
