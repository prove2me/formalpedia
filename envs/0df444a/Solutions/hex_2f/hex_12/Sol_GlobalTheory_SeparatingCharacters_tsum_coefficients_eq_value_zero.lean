-- Prove2me | solution 1 for GlobalTheory.SeparatingCharacters.tsum_coefficients_eq_value_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:40:29.595474+00:00
-- url     : https://prove2.me/submissions/b7869c7e-ad11-4b74-9554-35a8f819b26a

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfCoefficientsSeparatingCharactersEqZero
import Definitions.hex_11.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionZeroCompactQuotientSummable
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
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
import Theorems.hex_7c.hex_7f.Thm_P2M_GlobalTheory_OrbitGrowth_mul_apply__1ef562d11778
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Pointwise
open GlobalTheory GlobalTheory.SeparatingCharacters
namespace GlobalTheory.SeparatingCharacters
theorem _root_.solution : ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : AddSubgroup G) [DiscreteTopology Γ] (K : Set G), IsCompact K → (∀ x, ∃ γ ∈ Γ, γ + x ∈ K) → ∀ (A : Type) [AddCommGroup A] (χ : A → G → ℂ), (∀ a, Continuous (χ a)) → (∀ a x y, χ a (x + y) = χ a x * χ a y) → (∀ a b x, χ (a + b) x = χ a x * χ b x) → (∀ x, χ 0 x = 1) → (∀ a x, ‖χ a x‖ = 1) → (∀ x, (∀ a, χ a x = 1) ↔ x ∈ Γ) → (∀ a, (∀ x, χ a x = 1) → a = 0) → ∀ (μ : Measure G) (𝓕 : Set G), μ.IsAddHaarMeasure → IsAddFundamentalDomain Γ 𝓕 μ → μ 𝓕 = 1 → ∀ Φ : G → ℂ, Continuous Φ → (∀ γ ∈ Γ, ∀ x, Φ (γ + x) = Φ x) → Summable (fun a => ∫ x in 𝓕, χ a x * Φ x ∂μ) → ∑' a, ∫ x in 𝓕, χ a x * Φ x ∂μ = Φ 0 := by
  intro G _ _ _ _ _ _ _ _ Γ _ K hK hKcov A _ χ hχc hχmul hχadd hχ0 hχnorm hχker hχinj μ 𝓕 hμ h𝓕 h𝓕1 Φ hΦc hΦper hsum
  classical
  haveI := hμ
  haveI : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance

  have hχz : ∀ a, χ a 0 = 1 := by
    intro a
    have hne : χ a 0 ≠ 0 := by
      intro h; have := hχnorm a 0; rw [h, norm_zero] at this; exact zero_ne_one this
    have h2 : χ a 0 * χ a 0 = χ a 0 * 1 := by rw [← hχmul, add_zero, mul_one]
    exact (mul_left_cancel₀ hne h2)
  have hχne : ∀ a x, χ a x ≠ 0 := by
    intro a x h; have := hχnorm a x; rw [h, norm_zero] at this; exact zero_ne_one this
  have hstar : ∀ a x, star (χ a x) = χ (-a) x := by
    intro a x
    have h1 : star (χ a x) * χ a x = 1 := by
      have := Complex.conj_mul' (χ a x)
      rw [hχnorm] at this
      simpa using this
    have h2 : χ (-a) x * χ a x = 1 := by rw [← hχadd, neg_add_cancel, hχ0]
    exact mul_right_cancel₀ (hχne a x) (h1.trans h2.symm)
  have hχper : ∀ a, ∀ γ ∈ Γ, ∀ x, χ a (γ + x) = χ a x := by
    intro a γ hγ x
    rw [hχmul, (hχker γ).mpr hγ a, one_mul]

  have lift : ∀ f : G → ℂ, Continuous f → (∀ γ ∈ Γ, ∀ x, f (γ + x) = f x) →
      ∃ F : C(G ⧸ Γ, ℂ), ∀ x : G, F (QuotientAddGroup.mk x) = f x := by
    intro f hf hper
    have hwd : ∀ x y : G, (QuotientAddGroup.mk x : G ⧸ Γ) = QuotientAddGroup.mk y → f x = f y := by
      intro x y hxy
      have h1 := hper _ (QuotientAddGroup.eq.mp hxy) x
      have e : -x + y + x = y := by abel
      rw [e] at h1
      exact h1.symm
    refine ⟨⟨fun q => Quotient.liftOn' q f (fun x y h => hwd x y (Quotient.sound' h)), ?_⟩, fun x => rfl⟩
    exact (QuotientAddGroup.isQuotientMap_mk Γ).continuous_iff.mpr hf

  haveI : CompactSpace (G ⧸ Γ) := by
    refine ⟨?_⟩
    have himg : (QuotientAddGroup.mk '' K : Set (G ⧸ Γ)) = Set.univ := by
      refine Set.eq_univ_of_forall fun q => ?_
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨γ, hγ, hk⟩ := hKcov x
      refine ⟨γ + x, hk, QuotientAddGroup.eq.mpr ?_⟩
      rw [show -(γ + x) + x = -γ by abel]
      exact neg_mem hγ
    rw [← himg]
    exact hK.image QuotientAddGroup.continuous_mk
  have hc : ∀ a, ∃ F : C(G ⧸ Γ, ℂ), ∀ x : G, F (QuotientAddGroup.mk x) = χ a x :=
    fun a => lift _ (hχc a) (hχper a)
  choose e he using hc
  obtain ⟨P, hP⟩ := lift Φ hΦc hΦper

  have h𝓕lt : μ 𝓕 < ⊤ := by rw [h𝓕1]; exact ENNReal.one_lt_top
  have hint : ∀ w : C(G ⧸ Γ, ℂ), IntegrableOn (fun x => w (QuotientAddGroup.mk x)) 𝓕 μ := by
    intro w
    exact Measure.integrableOn_of_bounded h𝓕lt.ne
      (w.continuous.comp QuotientAddGroup.continuous_mk).aestronglyMeasurable
      (M := ‖w‖) (Filter.Eventually.of_forall fun x => w.norm_coe_le_norm _)
  obtain ⟨I, hI⟩ : ∃ I : C(G ⧸ Γ, ℂ) →L[ℂ] ℂ,
      ∀ w, I w = ∫ x in 𝓕, w (QuotientAddGroup.mk x) ∂μ := by
    refine ⟨LinearMap.mkContinuous
      { toFun := fun w => ∫ x in 𝓕, w (QuotientAddGroup.mk x) ∂μ
        map_add' := fun v w => by
          simp only [ContinuousMap.add_apply]
          exact integral_add (hint v) (hint w)
        map_smul' := fun c w => by
          simp only [ContinuousMap.smul_apply, RingHom.id_apply]
          exact integral_smul c _ } 1 (fun w => ?_), fun w => rfl⟩
    calc ‖∫ x in 𝓕, w (QuotientAddGroup.mk x) ∂μ‖ ≤ ‖w‖ * μ.real 𝓕 :=
          norm_setIntegral_le_of_norm_le_const h𝓕lt (fun x _ => w.norm_coe_le_norm _)
      _ = 1 * ‖w‖ := by simp [Measure.real, h𝓕1]

  have hprod : ∀ a a', e a * e a' = e (a + a') := by
    intro a a'; ext q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp [he, hχadd]
  have hstarE : ∀ a, star (e a) = e (-a) := by
    intro a; ext q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [ContinuousMap.star_apply, he]
    exact hstar a x
  have hone : e 0 = 1 := by
    ext q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp [he, hχ0]
  have hnorm1 : ∀ a, ‖e a‖ ≤ 1 := by
    intro a
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [he, hχnorm]

  have hortho : ∀ a, I (e a) = if a = 0 then 1 else 0 := by
    intro a
    rw [hI]
    simp_rw [he]
    split_ifs with ha
    · subst ha
      simp [hχ0, Measure.real, h𝓕1]
    · obtain ⟨y, hy⟩ : ∃ y, χ a y ≠ 1 := by
        by_contra hcon
        push_neg at hcon
        exact ha (hχinj a hcon)
      have htr : IsAddFundamentalDomain Γ (y +ᵥ 𝓕) μ := h𝓕.vadd_of_comm y
      have key : (∫ x in 𝓕, χ a x ∂μ) = χ a y * ∫ x in 𝓕, χ a x ∂μ := by
        calc (∫ x in 𝓕, χ a x ∂μ) = ∫ x in y +ᵥ 𝓕, χ a x ∂μ :=
              h𝓕.setIntegral_eq htr (fun γ x => hχper a γ γ.2 x)
          _ = ∫ x in 𝓕, χ a (y + x) ∂μ := by
              rw [← Set.image_vadd]
              exact (measurePreserving_add_left μ y).setIntegral_image_emb
                (measurableEmbedding_addLeft y) _ _
          _ = ∫ x in 𝓕, χ a y * χ a x ∂μ := by simp_rw [hχmul]
          _ = χ a y * ∫ x in 𝓕, χ a x ∂μ := integral_const_mul _ _
      have h1 : (1 - χ a y) * ∫ x in 𝓕, χ a x ∂μ = 0 := by
        rw [sub_mul, one_mul]
        exact sub_eq_zero.mpr key
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd (sub_eq_zero.mp h).symm hy
      · exact h

  set c : A → ℂ := fun b => ∫ x in 𝓕, χ b x * Φ x ∂μ with hcdef
  have hcoef : ∀ b, c b = I (e b * P) := by
    intro b
    rw [hI]
    simp [hcdef, he, hP]
  have hsumn : Summable (fun a => ‖c a‖) := summable_norm_iff.mpr hsum
  have hgs : Summable (fun a => c a • e (-a)) := by
    refine Summable.of_norm_bounded hsumn fun a => ?_
    calc ‖c a • e (-a)‖ ≤ ‖c a‖ * ‖e (-a)‖ := norm_smul_le _ _
      _ ≤ ‖c a‖ * 1 := by gcongr; exact hnorm1 _
      _ = ‖c a‖ := mul_one _
  set g : C(G ⧸ Γ, ℂ) := ∑' a, c a • e (-a) with hgdef
  have hgcoef : ∀ b, I (e b * g) = c b := by
    intro b
    have step : I (e b * g) = ∑' a, (I.comp (ContinuousLinearMap.mul ℂ C(G ⧸ Γ, ℂ) (e b))) (c a • e (-a)) :=
      (I.comp (ContinuousLinearMap.mul ℂ C(G ⧸ Γ, ℂ) (e b))).map_tsum hgs
    rw [step]
    have hterm : ∀ a, (I.comp (ContinuousLinearMap.mul ℂ C(G ⧸ Γ, ℂ) (e b))) (c a • e (-a)) =
        if a = b then c b else 0 := by
      intro a
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_smul_comm, map_smul,
        hprod, hortho, smul_eq_mul]
      by_cases h : a = b
      · subst h; simp
      · have h' : b + -a ≠ 0 := fun h' => h (add_neg_eq_zero.mp h').symm
        simp [h, h']
    rw [tsum_congr hterm, tsum_ite_eq]
  set H : C(G ⧸ Γ, ℂ) := P - g with hHdef
  have hH : ∀ b, I (e b * H) = 0 := by
    intro b
    rw [hHdef, mul_sub, map_sub, ← hcoef, hgcoef, sub_self]

  let V : Submodule ℂ C(G ⧸ Γ, ℂ) := Submodule.span ℂ (Set.range e)
  have hVmul : ∀ u ∈ V, ∀ v ∈ V, u * v ∈ V := by
    intro u hu v hv
    have h1 := Submodule.mul_mem_mul hu hv
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨a', rfl⟩, rfl⟩
    exact ⟨a + a', (hprod a a').symm⟩
  have hVone : (1 : C(G ⧸ Γ, ℂ)) ∈ V := by
    rw [← hone]; exact Submodule.subset_span ⟨0, rfl⟩
  have hVstar : ∀ u ∈ V, star u ∈ V := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hstarE]
      exact Submodule.subset_span ⟨-a, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [star_add]; exact V.add_mem hx hy
    | smul r x _ hx => rw [star_smul]; exact V.smul_mem _ hx
  let S : StarSubalgebra ℂ C(G ⧸ Γ, ℂ) :=
    { carrier := (V : Set C(G ⧸ Γ, ℂ))
      add_mem' := fun ha hb => V.add_mem ha hb
      zero_mem' := V.zero_mem
      mul_mem' := fun ha hb => hVmul _ ha _ hb
      one_mem' := hVone
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact V.smul_mem r hVone
      star_mem' := fun ha => hVstar _ ha }
  have hsep : S.SeparatesPoints := by
    intro q q' hne
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q'
    have hnot : -x + y ∉ Γ := fun h => hne (QuotientAddGroup.eq.mpr h)
    obtain ⟨a, ha⟩ : ∃ a, χ a (-x + y) ≠ 1 := by
      by_contra hcon
      push_neg at hcon
      exact hnot ((hχker _).mp hcon)
    refine ⟨e a, ⟨e a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩, ?_⟩
    simp only [he]
    intro heq
    apply ha
    rw [hχmul, ← heq, ← hχmul, neg_add_cancel, hχz]
  have hcl := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep

  have hZ : IsClosed {q : C(G ⧸ Γ, ℂ) | I (q * H) = 0} :=
    isClosed_eq (I.continuous.comp (continuous_id.mul continuous_const)) continuous_const
  have hSZ : (S : Set C(G ⧸ Γ, ℂ)) ⊆ {q : C(G ⧸ Γ, ℂ) | I (q * H) = 0} := by
    intro u hu
    change u ∈ V at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact hH a
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      rw [add_mul, map_add, hx, hy, add_zero]
    | smul r x _ hx =>
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [smul_mul_assoc, map_smul, hx, smul_zero]
  have hmem : star H ∈ closure (S : Set C(G ⧸ Γ, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hcl]
    simp
  have hHH : I (star H * H) = 0 := closure_minimal hSZ hZ hmem

  set k : G → ℂ := fun x => H (QuotientAddGroup.mk x) with hkdef
  have hkc : Continuous k := H.continuous.comp QuotientAddGroup.continuous_mk
  have hkper : ∀ γ : Γ, ∀ x, k (γ +ᵥ x) = k x := by
    intro γ x
    show H (QuotientAddGroup.mk ((γ : G) + x)) = H (QuotientAddGroup.mk x)
    congr 1
    refine QuotientAddGroup.eq.mpr ?_
    rw [show -((γ : G) + x) + x = -(γ : G) by abel]
    exact neg_mem γ.2
  have hpt : ∀ x, (star H * H) (QuotientAddGroup.mk x) = ((‖k x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.ofReal_pow]
    exact Complex.conj_mul' _
  have hr : ∫ x in 𝓕, ‖k x‖ ^ 2 ∂μ = 0 := by
    rw [hI] at hHH
    simp_rw [hpt] at hHH
    rw [integral_complex_ofReal] at hHH
    exact_mod_cast hHH
  have hkint : Integrable (fun x => ‖k x‖ ^ 2) (μ.restrict 𝓕) := by
    refine (hint (star H * H)).norm.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hpt, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hkint).mp hr
  set t : Set G := {x | k x ≠ 0} with htdef
  have ht : IsOpen t := isOpen_ne_fun hkc continuous_const
  have h1 : μ.restrict 𝓕 t = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    refine measure_mono_null ?_ hae
    intro x hx
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [Measure.restrict_apply ht.measurableSet] at h1
  have h2 : μ t = 0 := by
    refine h𝓕.measure_zero_of_invariant t (fun γ => ?_) h1
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [htdef, Set.mem_setOf_eq, hkper]
  have h3 : t = ∅ := (ht.measure_eq_zero_iff μ).mp h2
  have hk0 : k 0 = 0 := by
    by_contra hne
    have : (0 : G) ∈ t := hne
    rw [h3] at this
    exact this
  have hg0 : g (QuotientAddGroup.mk 0) = ∑' a, c a := by
    have hev := (ContinuousMap.evalCLM ℂ (QuotientAddGroup.mk 0 : G ⧸ Γ)).map_tsum hgs
    simp only [ContinuousMap.evalCLM_apply] at hev
    rw [hgdef, hev]
    congr 1; funext a
    rw [ContinuousMap.smul_apply, he, hχz, smul_eq_mul, mul_one]
  have : k 0 = Φ 0 - ∑' a, c a := by
    rw [hkdef]
    simp only [hHdef, ContinuousMap.sub_apply, hP]
    rw [hg0]
  rw [hk0] at this
  exact (sub_eq_zero.mp this.symm).symm
end GlobalTheory.SeparatingCharacters
