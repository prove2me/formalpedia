-- Prove2me | solution 2 for GlobalTheory.TwoLattices.dsum_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:41:27.206736+00:00
-- url     : https://prove2.me/submissions/73f4610b-0ec6-4dd3-b359-f706dde9cabd

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_TwoLattices_Cover_reps
import Theorems.hex_e5.hex_b6.Thm_GlobalTheory_TwoLattices_Cover_of_relIndex
import Theorems.hex_7b.hex_0e.Thm_GlobalTheory_TwoLattices_dsum_mul
import Theorems.hex_df.hex_56.Thm_GlobalTheory_TwoLattices_dsum_sum
import Theorems.hex_dd.hex_70.Thm_GlobalTheory_TwoLattices_dsum_conj
import Theorems.hex_1b.hex_22.Thm_GlobalTheory_TwoLattices_cj_one
import Theorems.hex_5c.hex_04.Thm_GlobalTheory_TwoLattices_relIndex_cj
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_TwoLattices_ind_left
import Theorems.hex_99.hex_3d.Thm_GlobalTheory_TwoLattices_ind_right
import Theorems.hex_26.hex_0d.Thm_GlobalTheory_TwoLattices_mass_refine
import Theorems.hex_c0.hex_9c.Thm_GlobalTheory_TwoLattices_mass_pos
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
theorem _root_.solution {Δ Γ Γ' K : Subgroup G} (hK : ∀ x, (cj K x).relIndex K ≠ 0) (hΓ : Γ ≤ Δ) (hΓ' : Γ' ≤ Δ)
    (hc : Cover Γ K) (hc' : Cover Γ' K) (hf : ∀ t, Finite (stabQ Γ K t)) (hf' : ∀ t, Finite (stabQ Γ' K t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ Φ : G → ℂ, (∀ δ ∈ Δ, ∀ g, Φ (δ * g) = Φ g) → (∀ κ ∈ K, ∀ g, Φ (g * κ) = Φ g) →
      dsum Γ K Φ = c * dsum Γ' K Φ := by
  obtain ⟨m, hm, em⟩ := mass_pos hΓ hc hf
  obtain ⟨m', hm', em'⟩ := mass_pos hΓ' hc' hf'
  have key : ∀ x, ∃ q : ℂ, ∀ Γ : Subgroup G, Γ ≤ Δ → Cover Γ K → dsum Γ K (ind Δ K x) = q * dsum Γ K (ind Δ K 1) := by
    intro x
    have h1 : (cj K x ⊓ K).relIndex K ≠ 0 := by rw [Subgroup.inf_relIndex_right]; exact hK x
    have h2 : (cj K x ⊓ K).relIndex (cj K x) ≠ 0 := by rw [Subgroup.inf_relIndex_left]; exact relIndex_cj hK x
    obtain ⟨n, -, en⟩ := mass_refine Δ inf_le_right h1
    obtain ⟨n', hn', en'⟩ := mass_refine Δ inf_le_left h2
    refine ⟨n / n', fun Γ hΓ hc => ?_⟩
    have hn'' : (n' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn'
    rw [div_mul_eq_mul_div, ← en Γ hΓ (hc.of_relIndex h1), en' Γ hΓ (hc.of_relIndex h1), mul_div_cancel_left₀ _ hn'',
      ← dsum_conj hc (fun γ => ind_left (hΓ γ.2)) (fun κ hκ => ind_right hκ) 1 x, cj_one]
    congr 1
    funext g
    unfold ind
    refine if_congr ⟨fun ⟨a, ha, k, hk, e⟩ => ⟨a, ha, x * k * x⁻¹, mem_cj.2 (by simpa [mul_assoc] using hk), ?_⟩,
      fun ⟨a, ha, k, hk, e⟩ => ⟨a, ha, _, mem_cj.1 hk, by rw [e]; group⟩⟩ rfl rfl
    have : g = (1⁻¹ * g * x) * x⁻¹ := by group
    rw [this, e]; group
  choose q hq using key
  have hcΔ : Cover Δ K := by
    obtain ⟨S, hS⟩ := hc
    exact ⟨S, fun g => by obtain ⟨s, hs, γ, e⟩ := hS g; exact ⟨s, hs, ⟨γ, hΓ γ.2⟩, e⟩⟩
  obtain ⟨X, hX⟩ := hcΔ.reps
  refine ⟨m / m', div_pos hm hm', fun Φ hl hr => ?_⟩
  have hΦ : Φ = fun g => ∑ x ∈ X, Φ x * ind Δ K x g := by
    funext g
    obtain ⟨x, ⟨hx, δ, κ, hκ, e⟩, hu⟩ := hX g
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hne => ?_]
    · rw [ind, if_pos ⟨δ, δ.2, κ, hκ, e⟩, mul_one, e, hr κ hκ, hl _ δ.2]
    · rw [ind, if_neg fun ⟨a, ha, k, hk, e'⟩ => hne (hu y ⟨hy, ⟨a, ha⟩, k, hk, e'⟩), mul_zero]
  have hm'' : (m' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm'.ne'
  rw [hΦ, dsum_sum, dsum_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dsum_mul, dsum_mul, hq x Γ hΓ hc, hq x Γ' hΓ' hc', em, em']
  push_cast
  field_simp
end GlobalTheory.TwoLattices
