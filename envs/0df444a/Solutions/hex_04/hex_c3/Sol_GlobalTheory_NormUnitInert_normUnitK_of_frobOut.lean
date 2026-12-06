-- Prove2me | solution 1 for GlobalTheory.NormUnitInert.normUnitK_of_frobOut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:17.471501+00:00
-- url     : https://prove2.me/submissions/c901fc83-ab47-4cb8-8ec5-77002ccc2b0f

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Theorems.hex_b9.hex_69.Thm_GlobalTheory_NormUnitInert_Arith_fractionalIdealUnitAtPrime_of_conj_inverse
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_NormUnitInert_lamC_of_mem
import Theorems.hex_2c.hex_6f.Thm_P2M_GlobalTheory_NormUnitInert_sigmaOf_mul__d8f2d115124a
import Theorems.hex_b0.hex_d6.Thm_P2M_GlobalTheory_NormUnitInert_conj_eq__d979b0e7bdf6
import Theorems.hex_4a.hex_bb.Thm_GlobalTheory_NormUnitInert_conj_sigmaOf
import Theorems.hex_a9.hex_cf.Thm_P2M_GlobalTheory_NormUnitInert_conj_conj__d0c259197661
import Theorems.hex_0a.hex_0b.Thm_GlobalTheory_NormUnitInert_nPsi_inv
import Theorems.hex_2c.hex_7c.Thm_GlobalTheory_NormUnitInert_nPsi_conj
import Theorems.hex_a4.hex_82.Thm_GlobalTheory_NormUnitInert_prod_embT
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_39.hex_42.Thm_Formalism_FrobeniusOrbits_mem_Psi_iff
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_norm_lam_int
import Theorems.hex_dc.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_norm_nat_coprime
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_57.hex_41.Thm_GlobalTheory_TwU_KapLawLt_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.FrobeniusOrbits
open scoped TensorProduct
open GlobalTheory GlobalTheory.NormUnitInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.NormUnitInert
theorem _root_.solution {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (hF : FrobOut D p) :
    NormUnitK D p lam := by
  intro z hz
  obtain ⟨g, hg, hst⟩ := hF
  set y := nPsi D z with hy
  have hyc : y * D.host.conj y = 1 := nPsi_conj hz
  have hy0 : y ≠ 0 := by rintro h; rw [h, zero_mul] at hyc; exact zero_ne_one hyc

  have hρ : (D.R.cc)⁻¹ * g ∈ D.R.Psi := by
    rw [Formalism.HC.Frame.mem_Psi_iff] at hg ⊢
    have h1 : ((D.R.cc)⁻¹ * g).1.2 = (D.R.cc).1.2⁻¹ * g.1.2 := rfl
    have h2 : (D.R.cc).1.2 = -1 := rfl
    rw [h1, h2]
    rcases Int.units_eq_one_or g.1.2 with h | h
    · exact absurd h hg
    · rw [h]; decide
  have hgy : D.host.sigmaOf g y = D.host.conj y := by
    have : g = D.R.cc * ((D.R.cc)⁻¹ * g) := by rw [mul_inv_cancel_left]
    rw [this, sigmaOf_mul', AlgEquiv.mul_apply, nPsi_inv hρ, ← conj_eq']
  have hgcy : D.host.sigmaOf g (D.host.conj y) = y := by
    rw [← conj_sigmaOf, hgy, conj_conj']

  set c : D.host.E ≃+* D.host.E := (D.host.sigmaOf g : D.host.E ≃+* D.host.E) with hc
  have hcx : ∀ x, c x = D.host.sigmaOf g x := fun x => rfl
  have hb : ∀ x, x ∈ Submodule.span (𝓞 D.host.E) {D.host.conj y} ↔ c x ∈ Submodule.span (𝓞 D.host.E) {y} := by
    intro x
    simp only [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨RingOfIntegers.mapRingEquiv c r, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcx (D.host.conj y), hgcy]
      rfl
    · rintro ⟨r, hr⟩
      refine ⟨(RingOfIntegers.mapRingEquiv c).symm r, c.injective ?_⟩
      rw [Algebra.smul_def, map_mul, hcx (D.host.conj y), hgcy, ← hr, Algebra.smul_def]
      congr 1
      change c (c.symm (r : D.host.E)) = (r : D.host.E)
      exact c.apply_symm_apply _
  have hab : Submodule.span (𝓞 D.host.E) {y} * Submodule.span (𝓞 D.host.E) {D.host.conj y} = 1 := by
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, hyc, ← Submodule.one_eq_span]
  obtain ⟨s, hs, h1, h2⟩ := Arith.fractionalIdealUnitAtPrime_of_conj_inverse (c := c) (p := p) hst hb hab
  have hA : (s : D.host.E) * y ∈ (1 : TaylorLogMetric.IdE D) := h1 y (Submodule.mem_span_singleton_self y)
  have hB : (s : D.host.E) * D.host.conj y ∈ (1 : TaylorLogMetric.IdE D) := by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h2
    rw [← hr, Algebra.smul_def, mul_assoc, hyc, mul_one]
    exact Submodule.mem_one.mpr ⟨r, rfl⟩
  let τ₁ : D.what₂.Tau := D.eTau.symm 1
  have hemb : ∀ x, TaylorLogMetric.embT D τ₁ x = D.host.φ₀ (D.host.sigmaOf (D.eTau τ₁ : D.R.GG) x) := fun x => rfl
  have hτ₁ : (D.eTau τ₁ : D.R.GG) = 1 := by simp [τ₁]
  have hn : ‖(s : ℂ_[p])‖ = 1 := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.norm_nat_coprime p hs
  have hprod : lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * y)) *
      lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * D.host.conj y)) = (s : ℂ_[p]) ^ 2 := by
    rw [← map_mul, ← map_mul]
    have e : (s : D.host.E) * y * ((s : D.host.E) * D.host.conj y) = (s : D.host.E) ^ 2 := by
      rw [show (s : D.host.E) * y * ((s : D.host.E) * D.host.conj y) = (s : D.host.E) ^ 2 * (y * D.host.conj y) by ring,
        hyc, mul_one]
    rw [e, map_pow, map_pow, map_natCast, map_natCast]
  have a1 := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.norm_lam_int lam τ₁ hA
  have b1 := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.norm_lam_int lam τ₁ hB
  have hnorm : ‖lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * y))‖ *
      ‖lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * D.host.conj y))‖ = 1 := by
    rw [← norm_mul, hprod, norm_pow, hn, one_pow]
  have hA1 : ‖lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * y))‖ = 1 := by
    have n0 := norm_nonneg (lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * y)))
    have n1 := norm_nonneg (lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * D.host.conj y)))
    nlinarith
  simp only [map_mul, map_natCast, norm_mul, hn, one_mul] at hA1

  have hP : ∏ τ : D.what₂.Tau, TaylorLogMetric.embT D τ z = TaylorLogMetric.embT D τ₁ y := by
    rw [prod_embT, hemb, nPsi_inv (D.eTau τ₁).2]
  rw [hP, lamC_of_mem lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.emb_mem τ₁ y)]
  exact hA1
end GlobalTheory.NormUnitInert
