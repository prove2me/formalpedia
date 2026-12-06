-- Prove2me | Definitions.hex_d7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRep
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:17:58.123225+00:00
-- url     : https://prove2.me/theorems/d7de2cde-36ed-5b7c-a7ff-dedfe9aa99c8
-- title:
--   Exists Smooth Cusp Form Frechet Moderate Growth Rep
-- statement:
--   Definitions and structural lemmas for Exists Smooth Cusp Form Frechet Moderate Growth Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSmoothCuspFormFrechetModerateGrowthRep.lean

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RWordRTrAdelic
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspFunctionClosedUnderOperations
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_ec.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCompactKinfAndConj
import Definitions.hex_d7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModerateGrowthSobolevSizeRightTranslatePolyBoundStatement
import Definitions.hex_2a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobolevCauchyTendstoSmoothLimitStatement
import Definitions.hex_06.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspFunOfTendstoModerateGrowthSizeStatement
import Definitions.hex_c0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightRealFrameElementLeHsPowStatement
import Definitions.hex_da.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexDerivativeRightDerivativeCommutatorStatement
import Definitions.hex_8c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoModerateGrowthSizeTranslateNearOneStatement
import Definitions.hex_75.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoModerateGrowthSizeDifferenceQuotientStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_54.hex_2d.Thm_GlobalTheory_FrameHeight_EntryBd_const_mul
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_06.hex_86.Thm_GlobalTheory_Mem_AutSpace_Rder_mem
import Theorems.hex_e3.hex_9a.Thm_GlobalTheory_Mem_AutSpace_linOnSm_RderC
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_Mem_Th_isCuspFun_closed
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_c5.hex_24.Thm_GlobalTheory_PointAtPlaceHom_comm_of_mem
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_1e.hex_9c.Thm_GlobalTheory_Size_RapidDecSm_rTr
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_74.hex_9d.Thm_GlobalTheory_Size_RderC_eq_sum_glDer
import Theorems.hex_df.hex_52.Thm_GlobalTheory_Size_Rder_rTr_fin
import Theorems.hex_f2.hex_d1.Thm_GlobalTheory_Size_Translate_growthSob_RderC_le
import Theorems.hex_7f.hex_90.Thm_GlobalTheory_Size_continuous_rWord
import Theorems.hex_e5.hex_22.Thm_GlobalTheory_Size_growthSob_add_le
import Theorems.hex_8c.hex_e5.Thm_GlobalTheory_Size_growthSob_smul
import Theorems.hex_c5.hex_86.Thm_GlobalTheory_Size_rTr_mem_smFun
import Theorems.hex_31.hex_a4.Thm_GlobalTheory_Size_rWord_left
import Theorems.hex_71.hex_fe.Thm_GlobalTheory_Size_unifModGrowth_iff_growthSob
import Theorems.hex_46.hex_08.Thm_GlobalTheory_Size_wordSum_letter_le
import Theorems.hex_69.hex_5c.Thm_GlobalTheory_SmoothAutCheck_RderC_eq
import Theorems.hex_7d.hex_0a.Thm_GlobalTheory_SmoothAutCheck_parts_mem
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_cf.hex_09.Thm_GlobalTheory_T_isCuspFun_of_tendsto_moderateGrowthSize
import Theorems.hex_2c.hex_18.Thm_GlobalTheory_T_moderateGrowthSobolevSize_rightTranslate_polyBound
import Theorems.hex_b1.hex_9d.Thm_GlobalTheory_T_tendsto_moderateGrowthSize_differenceQuotient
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix Filter
open GlobalTheory.Grow GlobalTheory.Size GlobalTheory.Mem.AutSpace GlobalTheory.Mem.RealTranslate GlobalTheory.PointAtPlaceHom
open scoped ENNReal NNReal Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CuspFrechet
variable {D : D7} {θ : InfFam D} {V : HSp D} {U : Subgroup (GA D V)} {N : ℕ}
theorem growthSob_RderC_le (hθ : IsInfFam θ) {φ : GA D V → ℂ} (hs : φ ∈ SmFun θ V) (τ : D.what₂.Tau)
    (Z : Matrix (Fin V.rank) (Fin V.rank) ℂ) (d : ℕ) : growthSob θ V d N (RderC θ V τ Z φ) ≤
      (∑ a : Fin V.rank × Fin V.rank, ‖Z a.1 a.2‖ₑ) * growthSob θ V (d + 1) N φ := by
  classical
  rw [RderC_eq_sum_glDer hθ hs, Finset.sum_mul]
  have hm : ∀ a : Fin V.rank × Fin V.rank, Z a.1 a.2 • glDer θ V (τ, a) φ ∈ SmFun θ V := fun a =>
    Submodule.smul_mem _ _ ((linOnSm_RderC τ _).mem _ hs)
  generalize (Finset.univ : Finset (Fin V.rank × Fin V.rank)) = s
  induction s using Finset.induction_on with
  | empty =>
    have := growthSob_smul (θ := θ) (φ := φ) 0 d N
    rw [zero_smul, enorm_zero, zero_mul] at this
    simp [this]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (growthSob_add_le (hm a) (sum_mem fun b _ => hm b) d N).trans (add_le_add ?_ ih)
    rw [growthSob_smul]
    exact mul_le_mul' le_rfl (wordSum_letter_le d _ φ)
variable (θ N) in

def cuspSub (hU : IsOpen (U : Set (GA D V))) : Submodule ℂ (GA D V → ℂ) where
  carrier := {φ | Continuous φ ∧ (∀ γ ∈ GQ V, ∀ g, φ (γ * g) = φ g) ∧ (∀ k ∈ U, k ∈ GfC V → ∀ g, φ (g * k) = φ g) ∧
    φ ∈ SmFun θ V ∧ IsCuspFun V φ ∧ ∀ d, growthSob θ V d N φ ≠ ⊤}
  add_mem' := fun {φ ψ} ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩ =>
    ⟨a1.add b1, fun γ h g => by simp only [Pi.add_apply, a2 γ h, b2 γ h],
      fun k h h' g => by simp only [Pi.add_apply, a3 k h h', b3 k h h'], add_mem a4 b4,
      (GlobalTheory.Mem.Th.isCuspFun_closed D V φ ψ ⟨a2, ⟨U, hU, a3⟩, a1⟩ ⟨b2, ⟨U, hU, b3⟩, b1⟩ a5 b5).1,
      fun d => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨a6 d, b6 d⟩) (growthSob_add_le a4 b4 d N)⟩
  zero_mem' := ⟨continuous_const, fun _ _ _ => rfl, fun _ _ _ _ => rfl, zero_mem _,
    fun _ _ _ _ _ _ _ _ => by simp, fun d => by
      have := growthSob_smul (θ := θ) (V := V) (φ := 0) 0 d N
      rw [zero_smul, enorm_zero, zero_mul] at this
      simp [this]⟩
  smul_mem' := fun c φ ⟨a1, a2, a3, a4, a5, a6⟩ =>
    ⟨a1.const_smul c, fun γ h g => by simp only [Pi.smul_apply, a2 γ h],
      fun k h h' g => by simp only [Pi.smul_apply, a3 k h h'], Submodule.smul_mem _ c a4,
      (GlobalTheory.Mem.Th.isCuspFun_closed D V φ φ ⟨a2, ⟨U, hU, a3⟩, a1⟩ ⟨a2, ⟨U, hU, a3⟩, a1⟩ a5 a5).2.1 c,
      fun d => (growthSob_smul c d N).trans_ne (ENNReal.mul_ne_top enorm_ne_top (a6 d))⟩
variable {hU : IsOpen (U : Set (GA D V))}
theorem rTr_mem_cuspSub (hθ : IsInfFam θ) {h : GA D V} (hh : h ∈ GinfC V) {φ : GA D V → ℂ} (hφ : φ ∈ cuspSub θ N hU) :
    rTr V h φ ∈ cuspSub θ N hU := by
  have : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hφ
  refine ⟨a1.comp (continuous_mul_const h), fun γ hγ g => ?_, fun k h1 h2 g => ?_, rTr_mem_smFun hθ h a4,
    (GlobalTheory.Mem.Th.isCuspFun_closed D V φ φ ⟨a2, ⟨U, hU, a3⟩, a1⟩ ⟨a2, ⟨U, hU, a3⟩, a1⟩ a5 a5).2.2.1 h, fun d => ?_⟩
  · simp only [rTr, mul_assoc, a2 γ hγ]
  · simp only [rTr]
    rw [mul_assoc, ← comm_of_mem V hh h2, ← mul_assoc, a3 k h1 h2]
  · obtain ⟨C, m, hC⟩ := GlobalTheory.T.moderateGrowthSobolevSize_rightTranslate_polyBound D θ hθ V d N
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (a6 d))
      (hC h hh φ a4)
theorem Rder_mem_cuspSub (hθ : IsInfFam θ) {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ)
    {φ : GA D V → ℂ} (hφ : φ ∈ cuspSub θ N hU) : Rder θ V τ X φ ∈ cuspSub θ N hU := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := id hφ
  have b1 : Continuous (Rder θ V τ X φ) := continuous_rWord hθ a4 a1 ((unifModGrowth_iff_growthSob hθ a4).2 ⟨N, a6⟩)
    (l := [(τ, X)]) fun p hp => by rw [List.mem_singleton.1 hp]; exact hX
  have b2 : ∀ γ ∈ GQ V, ∀ g, Rder θ V τ X φ (γ * g) = Rder θ V τ X φ g := fun γ hγ =>
    rWord_left (θ := θ) (a2 γ hγ) [(τ, X)]
  refine ⟨b1, b2, fun k h1 h2 g => ?_, Rder_mem a4 hX, ?_, fun d => ?_⟩
  · have e : rTr V k φ = φ := funext (a3 k h1 h2)
    exact (congrFun (Rder_rTr_fin h2 τ X φ) g).symm.trans (by rw [e])
  · have hm : ∀ t : ℝ, ((t : ℂ)⁻¹) • (rTr V (oneP θ V τ X t) φ - φ) ∈ cuspSub θ N hU := fun t =>
      Submodule.smul_mem _ _ (sub_mem (rTr_mem_cuspSub hθ (atTau_mem V τ _) hφ) hφ)
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n =>
        (Nat.one_div_pos_of_nat (α := ℝ)).ne'⟩
    exact GlobalTheory.T.isCuspFun_of_tendsto_moderateGrowthSize D V N _ _ (fun n => ⟨(hm _).1, (hm _).2.1, (hm _).2.2.2.2.1⟩) b1 b2
      ((GlobalTheory.T.tendsto_moderateGrowthSize_differenceQuotient D θ hθ V τ N X hX φ a4 (a6 2)).comp ht)
  · rw [← GlobalTheory.SmoothAutCheck.RderC_eq θ V τ hX]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun _ _ => enorm_ne_top) (a6 _))
      (growthSob_RderC_le hθ a4 τ X d)
variable (θ N hU) in

def Sp : Type := cuspSub θ N hU
instance : AddCommGroup (Sp θ N hU) := inferInstanceAs (AddCommGroup (cuspSub θ N hU))
instance : Module ℂ (Sp θ N hU) := inferInstanceAs (Module ℂ (cuspSub θ N hU))
variable (θ N hU) in

def incl : Sp θ N hU →ₗ[ℂ] (GA D V → ℂ) := (cuspSub θ N hU).subtype
theorem incl_mem (x : Sp θ N hU) : incl θ N hU x ∈ cuspSub θ N hU := x.2
theorem incl_sm (x : Sp θ N hU) : incl θ N hU x ∈ SmFun θ V := (incl_mem x).2.2.2.1
theorem incl_fin (x : Sp θ N hU) (d : ℕ) : growthSob θ V d N (incl θ N hU x) ≠ ⊤ := (incl_mem x).2.2.2.2.2 d
theorem incl_injective : Function.Injective (incl θ N hU) := Subtype.val_injective
variable (θ N hU) in

def sem (d : ℕ) : Seminorm ℂ (Sp θ N hU) :=
  Seminorm.of (fun x => (growthSob θ V d N (incl θ N hU x)).toReal)
    (fun x y => by
      rw [map_add, ← ENNReal.toReal_add (incl_fin x d) (incl_fin y d)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨incl_fin x d, incl_fin y d⟩)
        (growthSob_add_le (incl_sm x) (incl_sm y) d N))
    fun c x => by rw [map_smul, growthSob_smul, ENNReal.toReal_mul, toReal_enorm]
instance : UniformSpace (Sp θ N hU) := (SeminormFamily.addGroupFilterBasis (sem θ N hU)).uniformSpace
instance : IsUniformAddGroup (Sp θ N hU) := (SeminormFamily.addGroupFilterBasis (sem θ N hU)).isUniformAddGroup
theorem withSem : WithSeminorms (sem θ N hU) := ⟨rfl⟩
instance : ContinuousSMul ℂ (Sp θ N hU) := withSem.continuousSMul
theorem tendsto_iff {α : Type} {F : Filter α} {u : α → Sp θ N hU} {y : Sp θ N hU} : Tendsto u F (𝓝 y) ↔
    ∀ d, Tendsto (fun a => growthSob θ V d N (incl θ N hU (u a - y))) F (𝓝 0) := by
  rw [withSem.tendsto_nhds]
  refine forall_congr' fun d => ?_
  rw [← ENNReal.tendsto_toReal_iff (fun _ => incl_fin _ d) ENNReal.zero_ne_top, ENNReal.toReal_zero,
    Metric.tendsto_nhds]
  simp only [dist_zero_right, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  rfl
theorem tendsto_zero_iff {α : Type} {F : Filter α} {u : α → Sp θ N hU} : Tendsto u F (𝓝 0) ↔
    ∀ d, Tendsto (fun a => growthSob θ V d N (incl θ N hU (u a))) F (𝓝 0) := by
  simp only [tendsto_iff, sub_zero]
instance : T2Space (Sp θ N hU) := by
  have : T1Space (Sp θ N hU) := withSem.T1_of_separating fun x hx => ⟨0, fun h0 => hx (incl_injective (funext fun g => ?_))⟩
  · infer_instance
  have h1 : growthSob θ V 0 N (incl θ N hU x) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right (incl_fin x 0)
  rw [growthSob, wordSum_zero] at h1
  simpa using (growthSize_le_iff (C := 0) le_rfl).1 (h1.le.trans zero_le) g
theorem continuous_of_le (T : Sp θ N hU →ₗ[ℂ] Sp θ N hU) (h : ∀ d, ∃ (d' : ℕ) (c : ℝ≥0∞), c ≠ ⊤ ∧
    ∀ x, growthSob θ V d N (incl θ N hU (T x)) ≤ c * growthSob θ V d' N (incl θ N hU x)) : Continuous T := by
  refine continuous_of_continuousAt_zero T ?_
  rw [ContinuousAt, map_zero]
  refine tendsto_zero_iff.2 fun d => ?_
  obtain ⟨d', c, hc, h⟩ := h d
  have := ENNReal.Tendsto.const_mul (tendsto_zero_iff.1 (tendsto_id (x := 𝓝 (0 : Sp θ N hU))) d') (a := c) (Or.inr hc)
  rw [mul_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le) h
variable (N hU) in

def act (hθ : IsInfFam θ) (h : GinfC V) : Sp θ N hU →L[ℂ] Sp θ N hU where
  toLinearMap := (rTrLin h.1).restrict fun _ hx => rTr_mem_cuspSub hθ h.2 hx
  cont := continuous_of_le _ fun d => by
    obtain ⟨C, m, hC⟩ := GlobalTheory.T.moderateGrowthSobolevSize_rightTranslate_polyBound D θ hθ V d N
    exact ⟨d, _, ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, fun x => hC h.1 h.2 _ (incl_sm x)⟩
theorem RderC_mem_cuspSub (hθ : IsInfFam θ) (τ : D.what₂.Tau) (Z : Matrix (Fin V.rank) (Fin V.rank) ℂ)
    {φ : GA D V → ℂ} (hφ : φ ∈ cuspSub θ N hU) : RderC θ V τ Z φ ∈ cuspSub θ N hU :=
  add_mem (Rder_mem_cuspSub hθ (GlobalTheory.SmoothAutCheck.parts_mem V τ Z).1 hφ)
    (Submodule.smul_mem _ _ (Rder_mem_cuspSub hθ (GlobalTheory.SmoothAutCheck.parts_mem V τ Z).2 hφ))
variable (N hU) in

def derL (hθ : IsInfFam θ) (τ : D.what₂.Tau) :
    Matrix (Fin V.rank) (Fin V.rank) ℂ →ₗ[ℂ] Sp θ N hU →ₗ[ℂ] Sp θ N hU :=
  LinearMap.mk₂ ℂ (fun Z x => ⟨RderC θ V τ Z (incl θ N hU x), RderC_mem_cuspSub hθ τ Z (incl_mem x)⟩)
    (fun Z Z' x => incl_injective (RderC_add hθ (incl_sm x) τ Z Z'))
    (fun c Z x => incl_injective (RderC_smul hθ (incl_sm x) τ c Z))
    (fun Z x y => incl_injective ((linOnSm_RderC τ Z).add _ (incl_sm x) _ (incl_sm y)))
    fun c Z _ => incl_injective ((linOnSm_RderC τ Z).smul c _)
variable (N hU) in

def der (hθ : IsInfFam θ) (τ : D.what₂.Tau) (Z : Matrix (Fin V.rank) (Fin V.rank) ℂ) : Sp θ N hU →L[ℂ] Sp θ N hU where
  toLinearMap := derL N hU hθ τ Z
  cont := continuous_of_le _ fun d => ⟨d + 1, _, ENNReal.sum_ne_top.2 fun _ _ => enorm_ne_top, fun x =>
    growthSob_RderC_le hθ (incl_sm x) τ Z d⟩
variable (θ) in

def pt (τ : D.what₂.Tau) (u : Matrix (Fin V.rank) (Fin V.rank) ℂ) : GinfC V := ⟨atTau θ V τ u, atTau_mem V τ u⟩
end GlobalTheory.CuspFrechet
end


