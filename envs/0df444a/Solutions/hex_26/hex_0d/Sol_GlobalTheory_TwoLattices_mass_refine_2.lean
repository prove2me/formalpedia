-- Prove2me | solution 2 for GlobalTheory.TwoLattices.mass_refine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:27:38.398481+00:00
-- url     : https://prove2.me/submissions/fd184658-87e8-4e12-969f-fbc2367b2e42

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
import Theorems.hex_ad.hex_f6.Thm_GlobalTheory_TwoLattices_dsum_refine
import Theorems.hex_7b.hex_0e.Thm_GlobalTheory_TwoLattices_dsum_mul
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_TwoLattices_ind_left
import Theorems.hex_99.hex_3d.Thm_GlobalTheory_TwoLattices_ind_right
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr
import Theorems.hex_9a.hex_ce.Thm_GlobalTheory_ClassPet_exists_cosetReps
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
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
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
namespace GlobalTheory.TwoLattices
theorem _root_.solution (Δ : Subgroup G) {H H' : Subgroup G} (hle : H' ≤ H) (hne : H'.relIndex H ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ Γ : Subgroup G, Γ ≤ Δ → Cover Γ H' → dsum Γ H' (ind Δ H' 1) = n * dsum Γ H (ind Δ H 1) := by
  obtain ⟨F, h1, h2, -⟩ := exists_cosetReps hle hne
  refine ⟨(F.filter fun u => ∃ δ ∈ Δ, ∃ κ ∈ H', u = δ * 1 * κ).card, ?_, fun Γ hΓ hc => ?_⟩
  · obtain ⟨u, ⟨hu, hu'⟩, -⟩ := h2 1 H.one_mem
    exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨hu, 1, Δ.one_mem, u, by simpa using hu', by simp⟩)
  rw [dsum_refine hle hc (fun γ => ind_left (hΓ γ.2)) (fun κ hκ => ind_right hκ) h1 h2, ← dsum_mul]
  congr 1
  funext g
  by_cases hg : ∃ δ ∈ Δ, ∃ κ ∈ H, g = δ * 1 * κ
  · obtain ⟨δ, hδ, κ, hκ, rfl⟩ := hg
    have e : ∑ u ∈ F, ind Δ H' 1 (κ * u) = ∑ u ∈ F, ind Δ H' 1 u := by
      choose! r hr hru using fun u (hu : u ∈ H) => h2 u hu
      have hm : ∀ u ∈ F, κ * u ∈ H := fun u hu => H.mul_mem hκ (h1 u hu)
      refine Finset.sum_bij (fun u _ => r (κ * u)) (fun u hu => (hr _ (hm u hu)).1) (fun a ha b hb e => ?_) (fun b hb => ?_)
        (fun u hu => ?_)
      · have h3 := (hr _ (hm a ha)).2
        have h4 := (hr _ (hm b hb)).2
        rw [e] at h3
        have := H'.mul_mem (H'.inv_mem h3) h4
        exact (hru b (h1 b hb) a ⟨ha, by simpa [mul_assoc] using this⟩).trans
          (hru b (h1 b hb) b ⟨hb, by simp [H'.one_mem]⟩).symm
      · have hb' : κ⁻¹ * b ∈ H := H.mul_mem (H.inv_mem hκ) (h1 b hb)
        refine ⟨r (κ⁻¹ * b), (hr _ hb').1, (hru _ (hm _ (hr _ hb').1) b ⟨hb, ?_⟩).symm⟩
        simpa [mul_assoc] using H'.inv_mem (hr _ hb').2
      · rw [← ind_right (hr _ (hm u hu)).2 (r (κ * u))]
        simp
    simp_rw [mul_one, mul_assoc, ind_left hδ]
    rw [e, ← one_mul κ, ind_right hκ]
    simp only [ind]
    rw [if_pos ⟨1, Δ.one_mem, 1, H.one_mem, by simp⟩, Finset.sum_boole, mul_one]
    simp only [mul_one]
  · rw [ind, if_neg hg, mul_zero]
    refine Finset.sum_eq_zero fun u hu => if_neg fun ⟨δ, hδ, κ, hκ, e⟩ => hg ⟨δ, hδ, κ * u⁻¹, H.mul_mem (hle hκ) (H.inv_mem (h1 u hu)), ?_⟩
    rw [← mul_assoc, ← e]; group
end GlobalTheory.TwoLattices
