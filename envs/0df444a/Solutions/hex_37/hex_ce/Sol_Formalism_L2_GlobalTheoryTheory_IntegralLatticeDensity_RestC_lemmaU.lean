-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.lemmaU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:10:01.859352+00:00
-- url     : https://prove2.me/submissions/2aed6f7e-2f46-4705-90e3-9e740705f85d

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Theorems.hex_dc.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_norm_nat_coprime
import Theorems.hex_54.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_norm_lam_int
import Theorems.hex_3f.hex_7b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_oneAt_pow_mem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_chi_pow
import Theorems.hex_b1.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_pow_unitary
import Theorems.hex_99.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_star_conj
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_49.hex_35.Thm_Formalism_L2_Th1_F_Cm1_mem_iff
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
theorem _root_.solution : LemmaU D := by
  intro χ hχ p _ lam 𝔞 ha hone
  let _ := D.host.cmStar
  obtain ⟨s, hs, h1, h2⟩ := hone
  obtain ⟨k, hk, z, hz, hspan⟩ := CU.pow_unitary D ha
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hzu : z ∈ unitary D.host.E := by
    rw [Unitary.mem_iff, CU.star_conj]
    exact ⟨by rw [mul_comm]; exact hz, hz⟩
  have hpow : χ 𝔞 ^ k = ∏ τ : D.what₂.Tau, (embT D τ z)⁻¹ := by
    have h := hχ.2 ⟨z, hzu⟩
    simp only at h
    rw [← hspan, CU.chi_pow D χ hχ ha k hk] at h
    exact h
  have hz𝔞 : z ∈ 𝔞 ^ k := by rw [hspan]; exact Submodule.mem_span_singleton_self z
  have hA : (s : D.host.E) ^ k * z ∈ (1 : IdE D) := oneAt_pow_mem h1 k z hz𝔞
  have hsk : (s : D.host.E) ^ k ∈ 𝔞 ^ k := Submodule.pow_mem_pow 𝔞 h2 k
  rw [hspan] at hsk
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hsk
  have hB : (s : D.host.E) ^ k * z⁻¹ ∈ (1 : IdE D) := by
    rw [← hr, Algebra.smul_def, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
    exact Submodule.mem_one.mpr ⟨r, rfl⟩
  have hn : ‖(s : ℂ_[p])‖ = 1 := norm_nat_coprime p hs
  have hτ : ∀ τ, ‖lam (embQ τ z)‖ = 1 := by
    intro τ
    have a1 := norm_lam_int lam τ hA
    have b1 := norm_lam_int lam τ hB
    have hprod : lam (embQ τ ((s : D.host.E) ^ k * z)) * lam (embQ τ ((s : D.host.E) ^ k * z⁻¹)) =
        (s : ℂ_[p]) ^ (2 * k) := by
      rw [← map_mul, ← map_mul]
      have e : (s : D.host.E) ^ k * z * ((s : D.host.E) ^ k * z⁻¹) = (s : D.host.E) ^ (2 * k) := by
        field_simp; ring
      rw [e, map_pow, map_pow, map_natCast, map_natCast]
    have hnorm : ‖lam (embQ τ ((s : D.host.E) ^ k * z))‖ * ‖lam (embQ τ ((s : D.host.E) ^ k * z⁻¹))‖ = 1 := by
      rw [← norm_mul, hprod, norm_pow, hn, one_pow]
    have hA1 : ‖lam (embQ τ ((s : D.host.E) ^ k * z))‖ = 1 := by
      have n0 := norm_nonneg (lam (embQ τ ((s : D.host.E) ^ k * z)))
      have n1 := norm_nonneg (lam (embQ τ ((s : D.host.E) ^ k * z⁻¹)))
      nlinarith
    simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, hn, one_pow, one_mul] at hA1
    exact hA1
  have hmem : χ 𝔞 ∈ Qbar := by
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow (by omega : 0 < k) ?_
    rw [hpow]
    refine IsIntegral.prod _ fun τ _ => ?_
    have := mem_algebraicClosure_iff'.mp (emb_mem τ z⁻¹)
    rwa [map_inv₀] at this
  refine ⟨hmem, ?_⟩
  set c : Qbar := ⟨χ 𝔞, hmem⟩ with hc
  have hcpow : c ^ k = ∏ τ : D.what₂.Tau, (embQ τ z)⁻¹ := by
    apply Subtype.val_injective
    change Qbar.val (c ^ k) = Qbar.val (∏ τ : D.what₂.Tau, (embQ τ z)⁻¹)
    rw [map_pow, map_prod]
    simp only [map_inv₀]
    exact hpow
  have hl : lamC lam (χ 𝔞) = lam c := by simp only [lamC, dif_pos hmem]; try rfl
  rw [hl]
  have hk1 : ‖lam c‖ ^ k = 1 := by
    rw [← norm_pow, ← map_pow, hcpow, map_prod, norm_prod]
    exact Finset.prod_eq_one fun τ _ => by rw [map_inv₀, norm_inv, hτ τ, inv_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp hk1
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
