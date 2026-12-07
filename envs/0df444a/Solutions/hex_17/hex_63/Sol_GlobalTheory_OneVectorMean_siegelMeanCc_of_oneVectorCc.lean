-- Prove2me | solution 1 for GlobalTheory.OneVectorMean.siegelMeanCc_of_oneVectorCc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:03:55.137261+00:00
-- url     : https://prove2.me/submissions/d8c5e790-9c7c-4535-812a-837e877f9cae

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_dc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanOfWeilSiegel
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Definitions.hex_69.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramified
import Definitions.hex_d7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrthComplementOfUnitVectorAtRealPlace
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedAdditiveCharacterConductor
import Definitions.hex_43.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ArchimedeanDensityProductTestFunctionAtSignStatement
import Definitions.hex_8f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousDensitySelfDualLatticeIndicatorAtUnitStatement
import Definitions.hex_1a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanCcOfOneVectorCc
import Theorems.hex_ad.hex_d8.Thm_GlobalTheory_OneVectorMean_eq_zero_of_isDens
import Theorems.hex_04.hex_af.Thm_GlobalTheory_OneVectorMean_lintegral_lt_top_of_meanC
import Theorems.hex_f7.hex_54.Thm_GlobalTheory_OneVectorMean_term_nonneg
import Theorems.hex_b5.hex_17.Thm_GlobalTheory_OneVectorMean_measurable_term
import Theorems.hex_60.hex_41.Thm_GlobalTheory_OneVectorMean_qEps_frame
import Theorems.hex_15.hex_b0.Thm_GlobalTheory_OneVectorMean_sum_eq
import Theorems.hex_8d.hex_6e.Thm_GlobalTheory_OneVectorMean_sum_ne_top
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_OneVectorMean_test_eq_term
import Theorems.hex_62.hex_60.Thm_GlobalTheory_OneVectorMean_test_smooth
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_04.hex_de.Thm_GlobalTheory_DensityEuler_hasProd_eulerFac
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5d.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualUnramifiedPlaces_one_lt_resCard
import Theorems.hex_39.hex_8b.Thm_GlobalTheory_LocalDensityValue_isLocalChar
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_b7.hex_6a.Thm_GlobalTheory_Mem_VolEmb_existsUnique_infEmb
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_d9.hex_c4.Thm_GlobalTheory_SiegelWeilMean_const_eq
import Theorems.hex_33.hex_36.Thm_GlobalTheory_SiegelWeilMean_exists_transport
import Theorems.hex_f5.hex_c4.Thm_GlobalTheory_SiegelWeilMean_lintegral_eq_of_meanC
import Theorems.hex_36.hex_79.Thm_GlobalTheory_SiegelWeilMean_measurable_term
import Theorems.hex_32.hex_2f.Thm_GlobalTheory_SiegelWeilMean_term_nonneg
import Theorems.hex_67.hex_88.Thm_GlobalTheory_SiegelWeilMean_test_eq_term
import Theorems.hex_35.hex_f7.Thm_GlobalTheory_T_adelic_character_frequencies_and_conductor_product
import Theorems.hex_0f.hex_c9.Thm_GlobalTheory_T_archimedean_density_product_testFunction_at_sign
import Theorems.hex_88.hex_e2.Thm_GlobalTheory_T_autInst_degree_rootDiscriminant_rank
import Theorems.hex_4f.hex_40.Thm_GlobalTheory_T_cm_euler_product_discr_unramified
import Theorems.hex_44.hex_b4.Thm_GlobalTheory_T_continuousDensity_selfDualLatticeIndicator_at_unit
import Theorems.hex_74.hex_27.Thm_GlobalTheory_T_eventually_localLatticeCompletion_eq_coordinateLattice
import Theorems.hex_7e.hex_92.Thm_GlobalTheory_T_exists_adelic_unitaryGroup_models_equiv
import Theorems.hex_16.hex_5f.Thm_GlobalTheory_T_exists_selfDualLattice_completion_maxOrder
import Theorems.hex_a7.hex_d2.Thm_GlobalTheory_T_indicator_completedLattice_eq_finprod_local
import Theorems.hex_9e.hex_91.Thm_GlobalTheory_T_isSchwartzBruhat_indicator_localLatticeCompletion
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Count GlobalTheory.GaussMean
open Formalism.MainNotions.S (AutInst uMat)
open scoped TensorProduct Pointwise Topology
noncomputable section
open GlobalTheory GlobalTheory.OneVectorMean
variable (I : AutInst) (φ : InfinitePlace I.F → (Fin I.n → ℂ) → ℝ)
namespace GlobalTheory.OneVectorMean
theorem _root_.solution : OneVectorCc → SiegelMeanCc := by
  intro hW I hn s μf _ _ fund hfund
  obtain ⟨hCM, hJ, T, hT1, hT2, hT3⟩ := GlobalTheory.T.exists_adelic_unitaryGroup_models_equiv I
  obtain ⟨a1, b1⟩ := hW I.F I.E I.cm.sig hCM I.n I.J hJ
  choose θ hθ using fun v => (GlobalTheory.Mem.VolEmb.existsUnique_infEmb _ _ _ hCM (I.φ v)).exists
  obtain ⟨μ, S, hμ, hS, hTm, hvol, hint⟩ := GlobalTheory.SiegelWeilMean.exists_transport I T hT1 μf fund hfund
  have hfin : μ S < ⊤ := (a1.2 μ hμ).2 S hS
  refine ⟨hvol ▸ hfin, fun φ D hφ => ?_⟩
  have hc : ∀ v, Continuous (φ v) := fun v => (hφ v).1.continuous
  have hK : ∀ v, HasCompactSupport (φ v) := fun v => (hφ v).2.1
  have h0 : ∀ v y, 0 ≤ φ v y := fun v => (hφ v).2.2.1
  have hs1 : ∀ (R : Type) [Ring R] [Nontrivial R], sgn R s ≠ 0 := fun R _ _ => by cases s <;> simp [sgn]
  by_cases hD : ∏ v, D v (sgn ℝ s) = 0
  · obtain ⟨v, -, hv⟩ := Finset.prod_eq_zero_iff.1 hD
    rw [hD, mul_zero, ENNReal.ofReal_zero, mul_zero]
    refine (lintegral_congr fun x => ENNReal.tsum_eq_zero.2 fun y => ?_).trans lintegral_zero
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (eq_zero_of_isDens (hc v) (hK v) (h0 v) (hφ v).2.2.2 (hs1 ℝ) hv
      (qEps_frame I s y.1 y.2.2 v _)), ENNReal.ofReal_zero]
  have hL : Submodule.IsLattice I.E I.L := ⟨I.L_fg, I.L_span⟩
  haveI : FiniteDimensional I.F I.E := Module.finite_of_finrank_eq_succ hCM.2.2.1
  let b := Module.finBasis I.F I.E
  obtain ⟨g1, g2, g3⟩ := test_smooth I φ θ hθ (fun v => (hφ v).1) hK _ rfl
  have hΦ := test_eq_term I φ θ hθ T hT2 fun v => hT3 v (θ v) (hθ v)
  have hsg : ∀ (R : Type) [CommRing R] [Algebra I.F R], algebraMap I.F R (sgn I.F s) = sgn R s := fun R _ _ => by
    cases s <;> simp [sgn]
  obtain ⟨⟨ψ, hψ⟩, hB⟩ := b1 hn (sgn I.F s) (hs1 _) _ b _ _ _ _ g1 g2 g3
    ⟨GlobalTheory.T.isSchwartzBruhat_indicator_localLatticeCompletion I.F I.E I.n I.L hL, (GlobalTheory.T.eventually_localLatticeCompletion_eq_coordinateLattice I.F I.E I.n _ b I.L hL).mono fun v hv => by rw [hv],
      GlobalTheory.T.indicator_completedLattice_eq_finprod_local I.F I.E I.n I.L hL⟩ fun _ => rfl
  obtain ⟨⟨μi, hμi⟩, ⟨νi, hνi⟩, ⟨μv, hμv⟩, ⟨νv, hνv⟩, hQ⟩ := ((hB ψ hψ).2 μ hμ).2 S hS
  obtain ⟨Fi, Fl, hFi, hFl, -, hmean⟩ := hQ μi νi μv νv hμi hνi hμv hνv
  obtain ⟨lam, m, hlam, hψi, hm, hdual, hprod⟩ := GlobalTheory.T.adelic_character_frequencies_and_conductor_product I θ hθ ψ hψ
  obtain ⟨hE1, hE2, hE3⟩ := GlobalTheory.T.cm_euler_product_discr_unramified I I.n (by omega)
  obtain ⟨n1, n2, n3, -, n5, -⟩ := GlobalTheory.T.autInst_degree_rootDiscriminant_rank I
  have hreal := GlobalTheory.T.archimedean_density_product_testFunction_at_sign I θ hθ lam _ hlam hψi μi νi hμi hνi φ D (fun v => ⟨hc v, hK v, (hφ v).2.2.2⟩) Fi hFi s
  have hloc : ∀ u, Fl u (algebraMap I.F (Fv I.F u) (sgn I.F s)) =
      (((GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.resCard I.F u ^ m u) ^ ((1 / 2 : ℝ) - (I.n : ℝ)) *
        (1 - GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.eta I.F I.E u ^ I.n * (GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.resCard I.F u ^ I.n)⁻¹) : ℝ) : ℂ) := fun u => by
    obtain ⟨Lv, h1, h2⟩ := GlobalTheory.T.exists_selfDualLattice_completion_maxOrder I.F I.E I.cm.sig I.n I.J I.L hJ hL I.L_dual u
    refine GlobalTheory.T.continuousDensity_selfDualLatticeIndicator_at_unit I.F I.E I.cm.sig hCM I.n (by omega) I.J hJ u (hE3 u) (GlobalTheory.LocalDensityValue.localChar I.F ψ u)
      (GlobalTheory.LocalDensityValue.isLocalChar I.F ψ hψ u (m u) (hdual u)) (m u) (hdual u) Lv h1
      _ _ (hμv u) (hνv u) _ (by simpa only [h2] using hFl u) _ ?_
    rw [hsg]
    cases s <;> simp [sgn]
  have hw : 0 < Formalism.HermitianLatticesTheory.vInv I.E := by linarith
  rw [hsg I.E, hsg (Ainf I.F), hreal, tprod_congr hloc, GlobalTheory.SiegelWeilMean.const_eq _
    (fun u => zero_lt_one.trans (GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.one_lt_resCard I.F u))
    m hm _ _ hE1 lam _ hlam (Formalism.HermitianLatticesTheory.vInv I.E) hw I.n I.f n5 (by rw [← hE2]; exact hprod)] at hmean
  rw [← hint, ← hvol]
  haveI : Countable I.E := (Module.finBasis ℚ I.E).equivFun.toEquiv.countable_iff.2 inferInstance
  simp only [sum_eq I φ]
  have hG : Measurable fun h : HA (AF I.F) I.cm.sig I.J =>
      ∑' X : {X : Fin 1 → Fin I.n → I.E | hE I.cm.sig I.J (X 0) (X 0) = sgn I.E s},
        ENNReal.ofReal (term I φ (T h) (X.1 0)) :=
    Measurable.ennreal_tsum fun X => (measurable_term I φ hc _).comp hTm
  have hM : meanC μ S (fun h => ((∑' X : {X : Fin 1 → Fin I.n → I.E | hE I.cm.sig I.J (X 0) (X 0) = sgn I.E s},
      ENNReal.ofReal (term I φ (T h) (X.1 0))).toReal : ℂ)) =
      ((meanConst I.E I.n * ∏ v, D v (sgn ℝ s) : ℝ) : ℂ) := by
    unfold meanConst
    rw [n1, ← hmean]
    congr 1
    funext h
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, Complex.ofReal_tsum]
    exact tsum_congr fun X => by rw [ENNReal.toReal_ofReal (term_nonneg _ _ h0 _ _), ← hΦ]
  have hL0 := (GlobalTheory.DensityEuler.hasProd_eulerFac I.cm.cmUnram I.n (by omega)).2
  have hc0 : 0 < meanConst I.E I.n := by unfold meanConst; positivity
  exact GlobalTheory.SiegelWeilMean.lintegral_eq_of_meanC μ S hfin _ hG
    (lintegral_lt_top_of_meanC μ S _ hG (fun h => sum_ne_top I φ hK _ _)
      (hM ▸ Complex.ofReal_ne_zero.2 (mul_ne_zero hc0.ne' hD))) _ hM
end GlobalTheory.OneVectorMean
