-- Prove2me | solution 1 for GlobalTheory.TypeCharProduct.hcL_eq_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:56:47.715717+00:00
-- url     : https://prove2.me/submissions/629e953d-ed69-4dea-b1c6-2408300b43a3

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
import Definitions.hex_0e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInducedTypeCharEqProductList
import Theorems.hex_c4.hex_6e.Thm_GlobalTheory_TypeCharProduct_ind_congr
import Theorems.hex_7a.hex_a4.Thm_GlobalTheory_TypeCharProduct_ind_trans
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_TypeCharProduct_coe_toG
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cb.hex_00.Thm_GlobalTheory_GLm_Cell_coe_toG
import Theorems.hex_b2.hex_02.Thm_GlobalTheory_GLm_HcAssoc_coe_toG
import Theorems.hex_5e.hex_d5.Thm_GlobalTheory_GLm_ParBasic_par_basic
import Theorems.hex_91.hex_5a.Thm_GlobalTheory_GLm_Recip_coe_toG
import Theorems.hex_cd.hex_ef.Thm_GlobalTheory_GLq_hcL_cons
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
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel GlobalTheory.GLq
open scoped Classical
open GlobalTheory GlobalTheory.TypeCharProduct
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TypeCharProduct
theorem _root_.solution (L : List (Pc p)) (hL : ∀ q ∈ L, IsClass q.2) :
    hcL L (degL L) = ind (fun g : Gn p (degL L) => stdP L _ (g : Mt p (degL L)))
      (fun g => stdF L _ (g : Mt p (degL L))) := by
  induction L with
  | nil =>
    funext x
    have hG : (Fintype.card (Gn p (degL ([] : List (Pc p)))) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    show 1 = ind (fun _ => True) (fun _ => 1) x
    simp only [ind, if_true, Finset.sum_const, Finset.filter_true, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ hG]
  | cons q L ih =>
    obtain ⟨⟨Q, hQ⟩, -, hu, hm, hfib, -⟩ :=
      GlobalTheory.GLm.ParBasic.par_basic p q.1 (degL L) (degL (q :: L)) rfl
    have htl : ∀ a ∈ Q, ∀ b ∈ Q, toG (tl q.1 (a * b).val) =
        toG (tl q.1 a.val) * toG (tl q.1 b.val) := by
      intro a ha b hb
      apply Units.ext
      rw [Units.val_mul (toG _), coe_toG (hu _ ((hQ _).1 ha)).1, coe_toG (hu _ ((hQ _).1 hb)).1,
        coe_toG (hu _ ((hQ _).1 (Q.mul_mem ha hb))).1]
      exact (hm _ _ ((hQ _).1 ha) ((hQ _).1 hb)).1
    have hbr : ∀ a ∈ Q, ∀ b ∈ Q, toG (br q.1 (degL L) (a * b).val) =
        toG (br q.1 (degL L) a.val) * toG (br q.1 (degL L) b.val) := by
      intro a ha b hb
      apply Units.ext
      rw [Units.val_mul (toG _), coe_toG (hu _ ((hQ _).1 ha)).2, coe_toG (hu _ ((hQ _).1 hb)).2,
        coe_toG (hu _ ((hQ _).1 (Q.mul_mem ha hb))).2]
      exact (hm _ _ ((hQ _).1 ha) ((hQ _).1 hb)).2
    have hsurj : ∀ l : Gn p (degL L), ∃ g ∈ Q, toG (br q.1 (degL L) g.val) = l := by
      intro l
      have h := hfib 1 l
      have hpos : 0 < p ^ (q.1 * degL L) := pow_pos (Fact.out : p.Prime).pos _
      rw [← h] at hpos
      obtain ⟨g, hg⟩ := Finset.card_pos.1 hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨g, (hQ _).2 hg.1, Units.ext ?_⟩
      rw [coe_toG (hu _ hg.1).2, hg.2.2]
    have hA : ∀ z ∈ Q, ∀ y ∈ Q, q.2 (toG (tl q.1 (y⁻¹ * z * y).val)) =
        q.2 (toG (tl q.1 z.val)) := by
      intro z hz y hy
      let φ : Q →* Gn p q.1 := MonoidHom.mk' (fun a : Q => toG (tl q.1 a.val.val))
        fun a b => htl _ a.2 _ b.2
      have h := map_mul φ (⟨y, hy⟩⁻¹ * ⟨z, hz⟩) ⟨y, hy⟩
      rw [map_mul φ _ ⟨z, hz⟩, map_inv] at h
      have h2 := hL q List.mem_cons_self (φ ⟨z, hz⟩) (φ ⟨y, hy⟩)⁻¹
      rw [inv_inv, ← h] at h2
      exact h2
    have h := ind_trans (G := Gn p (degL (q :: L))) (L := Gn p (degL L)) Q
      (fun g : Gn p (degL (q :: L)) => toG (br q.1 (degL L) g.val)) hbr hsurj
      (fun g : Gn p (degL (q :: L)) => q.2 (toG (tl q.1 g.val))) hA
      (fun g : Gn p (degL L) => stdP L _ (g : Mt p (degL L))) (fun g => stdF L _ (g : Mt p (degL L)))
    rw [← ih fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')] at h
    have e1 : hcL (q :: L) (degL (q :: L)) = ind (fun g : Gn p (degL (q :: L)) => InPar q.1 g.val)
        (fun g => q.2 (toG (tl q.1 g.val)) * hcL L (degL L) (toG (br q.1 (degL L) g.val))) := by
      funext x
      rw [hcL_cons]
      unfold hc hcT ind
      congr!
    rw [e1]
    refine (ind_congr 1 (fun g => ?_) fun g _ => ?_).trans (h.trans (ind_congr 1 (fun g => ?_) fun g hg => ?_))
    · simp [hQ]
    · simp
    · rw [inv_one, one_mul, mul_one, hQ]
      refine and_congr_right fun hg => ?_
      rw [coe_toG (hu _ hg).2]
      rfl
    · rw [inv_one, one_mul, mul_one, coe_toG (hu _ ((hQ _).1 hg.1)).2]
      rfl
end GlobalTheory.TypeCharProduct
