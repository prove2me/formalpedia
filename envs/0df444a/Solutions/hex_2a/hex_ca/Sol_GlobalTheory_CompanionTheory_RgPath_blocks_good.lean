-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgPath.blocks_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:45:10.962173+00:00
-- url     : https://prove2.me/submissions/bea9ea80-5e3b-4fb1-bb23-f4f2edf20ea9

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_00.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GoodPathReplicate
import Theorems.hex_a9.hex_b7.Thm_GlobalTheory_CompanionTheory_RgPath_pathEnd_append
import Theorems.hex_82.hex_e3.Thm_GlobalTheory_CompanionTheory_RgPath_goodPath_append
import Theorems.hex_7d.hex_c8.Thm_GlobalTheory_CompanionTheory_RgPath_pathEnd_replicate
import Theorems.hex_95.hex_4a.Thm_GlobalTheory_CompanionTheory_RgPath_goodPath_replicate
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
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
open Finset CompanionTheory.RgExh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgPath
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgPath
theorem _root_.solution (χ : Fin n → ℂ) (m : Fin n → ℕ) (f : Fin n → ℝ)
    (hf : ∀ a, f a = (χ a).re + m a)
    (hmono : ∀ a b, (χ a).re < (χ b).re → m a ≤ m b) (l : List (Fin n)) :
    ∀ χ' : Fin n → ℂ, l.Pairwise (fun a b => f b < f a) → (∀ r, r ∈ l → χ' r = χ r) →
      (∀ r, r ∉ l → χ' r = χ r + m r) → (∀ r, r ∉ l → ∀ a ∈ l, f a < f r) →
      GoodPath χ' (blocks m l) ∧ pathEnd χ' (blocks m l) = fun a => χ a + m a := by
  induction l with
  | nil =>
    intro χ' _ _ h2 _
    exact ⟨trivial, funext fun r => h2 r (by simp)⟩
  | cons a l ih =>
    intro χ' hp h1 h2 h3
    obtain ⟨hlt, hp'⟩ := List.pairwise_cons.1 hp
    have hb : blocks m (a :: l) = List.replicate (m a) a ++ blocks m l := by
      simp [blocks, List.flatMap_cons]
    have hχa : χ' a = χ a := h1 a (by simp)
    have hne : ∀ r ∈ l, r ≠ a := fun r hr h => by
      have := hlt r hr
      rw [h] at this
      exact lt_irrefl _ this
    have hI := ih (χ' + Pi.single a (m a : ℂ)) hp'
      (fun r hr => by
        simp [Pi.single_eq_of_ne (hne r hr), h1 r (List.mem_cons_of_mem _ hr)])
      (fun r hr => by
        by_cases h : r = a
        · subst h; simp [hχa]
        · have : r ∉ a :: l := by simp [h, hr]
          simp [Pi.single_eq_of_ne h, h2 r this])
      (fun r hr b hbl => by
        by_cases h : r = a
        · subst h; exact hlt b hbl
        · exact h3 r (by simp [h, hr]) b (List.mem_cons_of_mem _ hbl))
    rw [hb, pathEnd_append, pathEnd_replicate]
    refine ⟨goodPath_append _ _ _ (goodPath_replicate _ _ _ fun j hj r hr => ?_) ?_, hI.2⟩
    · intro he
      by_cases hrl : r ∈ l
      · rw [h1 r (List.mem_cons_of_mem _ hrl), hχa] at he
        have hre : (χ r).re = (χ a).re + j + 1 := by
          have := congrArg Complex.re he
          simpa using this
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hm := hmono a r (by linarith)
        have hm' : (m a : ℝ) ≤ m r := by exact_mod_cast hm
        have := hlt r hrl
        rw [hf, hf] at this
        linarith
      · have hnot : r ∉ a :: l := by simp [hr, hrl]
        rw [h2 r hnot, hχa] at he
        have hre : (χ r).re + m r = (χ a).re + j + 1 := by
          have := congrArg Complex.re he
          simpa using this
        have hjm : (j : ℝ) + 1 ≤ m a := by exact_mod_cast hj
        have := h3 r hnot a (by simp)
        rw [hf, hf] at this
        linarith
    · rw [pathEnd_replicate]
      exact hI.1
end GlobalTheory.CompanionTheory.RgPath
