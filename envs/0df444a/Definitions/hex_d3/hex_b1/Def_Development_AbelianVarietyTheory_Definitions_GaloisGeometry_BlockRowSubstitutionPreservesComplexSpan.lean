-- Prove2me | Definitions.hex_d3.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockRowSubstitutionPreservesComplexSpan
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockRowSubstitutionPreservesComplexSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:25:27.621079+00:00
-- url     : https://prove2.me/theorems/d3b15f44-6ce5-56c4-a313-46e282cc385f
-- title:
--   Block Row Substitution Preserves Complex Span
-- statement:
--   Definitions and structural lemmas for Block Row Substitution Preserves Complex Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/BlockRowSubstitutionPreservesComplexSpan.lean

import Mathlib
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_06.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Definitions.hex_5a.hex_18.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LBidetLemmas
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
import Definitions.hex_44.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LiMap
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Definitions.hex_b7.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVin
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Definitions.hex_49.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLat
import Definitions.hex_c0.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypChi
import Definitions.hex_56.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TiedCls
import Definitions.hex_e7.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocTiesOf
import Definitions.hex_3c.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_2c.hex_a1.Thm_Formalism_CountingSumsFrames_TO_projC
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_37.hex_3a.Thm_Formalism_GM_GammaExpansion_IsPD_mul
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_be.hex_78.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_mul
import Theorems.hex_ca.hex_8d.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_mul
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_18.hex_a4.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f5.hex_fa.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_mul
import Theorems.hex_4e.hex_6e.Thm_Formalism_L2_G_Cmp_yK_apply
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_15.hex_2b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_mul
import Theorems.hex_d7.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_mul
import Theorems.hex_00.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_mul
import Theorems.hex_64.hex_4b.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_mul
import Theorems.hex_6f.hex_81.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_mul
import Theorems.hex_71.hex_62.Thm_Formalism_MainNotions_ColumnSystems_Pf_cthL_apply
import Theorems.hex_bc.hex_9a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_mul
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_7c.hex_01.Thm_Formalism_MainNotions_G_CmpJ_scaleE_apply
import Theorems.hex_e8.hex_98.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_mul
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_bd.hex_de.Thm_Formalism_MainNotions_LemmaBAlt_HomD_mul
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_c9.hex_f6.Thm_Formalism_MainNotions_OrbitPlaces_KG_step
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_0f.hex_e3.Thm_Formalism_MainNotions_PlaneGram_Slope_mul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_6d.hex_73.Thm_Formalism_MainNotions_PlaneGram_divE_apply
import Theorems.hex_e5.hex_0a.Thm_Formalism_MainNotions_PlaneGram_letE_apply
import Theorems.hex_aa.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_aeval
import Theorems.hex_0f.hex_ef.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_mul
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_fd.hex_e3.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_mul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_06.hex_3c.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_mul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_24.hex_4d.Thm_P2M_Formalism_GM_leadingTermLemmas_map_smul__bc719bbdb6cf
import Theorems.hex_8d.hex_62.Thm_P2M_Formalism_L2_G_Model_map_smul__1ab45f49704e
import Theorems.hex_f3.hex_b9.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_map_smul__287dfc82e133
import Theorems.hex_93.hex_6e.Thm_PI_OddDualWeyl_Low_step
import Theorems.hex_f5.hex_2c.Thm_PI_OrbJet_AO_ptE_apply
import Theorems.hex_7d.hex_9b.Thm_PI_WADVR_Sm_mul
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
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.G.Cmp.yK_apply
attribute [local simp] Formalism.MainNotions.ColumnSystems.Pf.cthL_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
attribute [local simp] Formalism.MainNotions.G.CmpJ.scaleE_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
attribute [local simp] Formalism.MainNotions.PlaneGram.divE_apply
attribute [local simp] Formalism.MainNotions.PlaneGram.letE_apply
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
attribute [local simp] PI.OrbJet.AO.ptE_apply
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
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Module Formalism.MainNotions.G.CmpJ.PCard
open scoped TensorProduct
section Gen
variable {p : ℕ} (H : GAtP p)
def InvK (a : H.comp) (L : H.P.Tup) : Submodule H.Kf H.P.Xsp where
  carrier := {X | X ∈ Submodule.span H.Kf (H.P.HtupW L : Set H.P.Xsp) ∧
    ∀ γ : (H.lev a).Γ, (H.lev a).smul γ L = L → ((H.lev a).χ γ : H.O) • (H.lev a).actX γ X = X}
  zero_mem' := ⟨Submodule.zero_mem _, fun γ _ => by rw [map_zero, smul_zero]⟩
  add_mem' := fun {x y} hx hy => ⟨Submodule.add_mem _ hx.1 hy.1, fun γ hγ => by
    rw [map_add, smul_add, hx.2 γ hγ, hy.2 γ hγ]⟩
  smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, fun γ hγ => by
    rw [map_smul, ← algebraMap_smul H.Kf, smul_smul, mul_comm, ← smul_smul, algebraMap_smul, hx.2 γ hγ]⟩
def Eqv : Submodule H.Kf H.Fn where
  carrier := {F | ∀ a, (∀ L, H.P.IsLatTup L → F a L ∈ Submodule.span H.Kf (H.P.HtupW L : Set H.P.Xsp)) ∧
    (∀ L, ¬ H.P.IsLatTup L → F a L = 0) ∧
    ∀ (γ : (H.lev a).Γ) L, F a ((H.lev a).smul γ L) = ((H.lev a).χ γ : H.O) • (H.lev a).actX γ (F a L)}
  zero_mem' := fun a => ⟨fun L _ => Submodule.zero_mem _, fun _ _ => rfl, fun γ L => by
    simp only [Pi.zero_apply, map_zero, smul_zero]⟩
  add_mem' := fun {F F'} hF hF' a => ⟨fun L hL => Submodule.add_mem _ ((hF a).1 L hL) ((hF' a).1 L hL),
    fun L hL => by
      show F a L + F' a L = 0
      rw [(hF a).2.1 L hL, (hF' a).2.1 L hL, add_zero],
    fun γ L => by
      show F a _ + F' a _ = _
      rw [(hF a).2.2 γ L, (hF' a).2.2 γ L]
      show _ = ((H.lev a).χ γ : H.O) • (H.lev a).actX γ (F a L + F' a L)
      rw [map_add, smul_add]⟩
  smul_mem' := fun c F hF a => ⟨fun L hL => Submodule.smul_mem _ c ((hF a).1 L hL),
    fun L hL => by
      show c • F a L = 0
      rw [(hF a).2.1 L hL, smul_zero],
    fun γ L => by
      show c • F a _ = _
      rw [(hF a).2.2 γ L]
      show _ = ((H.lev a).χ γ : H.O) • (H.lev a).actX γ (c • F a L)
      rw [map_smul, ← algebraMap_smul H.Kf ((H.lev a).χ γ : H.O), ← algebraMap_smul H.Kf ((H.lev a).χ γ : H.O), smul_smul, smul_smul,
        mul_comm]⟩
theorem M_le_Eqv : (H.M : Set H.Fn) ⊆ Eqv H := by
  intro F hF a
  have h := (PCard.mem_M H).1 hF a
  simp only [Level.funMod, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun L hL => Submodule.subset_span (h1 L hL), fun L hL => h2 L hL, fun γ L => ?_⟩
  have := h3 γ L
  rw [LinearMap.sub_apply, sub_eq_zero] at this
  exact this
theorem span_le_Eqv : Submodule.span H.Kf (H.M : Set H.Fn) ≤ Eqv H :=
  Submodule.span_le.2 (M_le_Eqv H)
variable {Cl : Type} [Fintype Cl]
def Cover (rep : Cl → H.comp × H.P.Tup) : Prop :=
  ∀ a L, H.P.IsLatTup L → ∃ (c : Cl) (γ : (H.lev (rep c).1).Γ), (rep c).1 = a ∧ L = (H.lev (rep c).1).smul γ (rep c).2
theorem eqv_mem_InvK {F : H.Fn} (hF : F ∈ Eqv H) (a : H.comp) (L : H.P.Tup) : F a L ∈ InvK H a L := by
  by_cases hL : H.P.IsLatTup L
  · refine ⟨(hF a).1 L hL, fun γ hγ => ?_⟩
    have := (hF a).2.2 γ L
    rw [hγ] at this
    exact this.symm
  · rw [(hF a).2.1 L hL]
    exact Submodule.zero_mem _
def evR (rep : Cl → H.comp × H.P.Tup) :
    Submodule.span H.Kf (H.M : Set H.Fn) →ₗ[H.Kf] ((c : Cl) → InvK H (rep c).1 (rep c).2) where
  toFun F c := ⟨F.1 (rep c).1 (rep c).2, eqv_mem_InvK H (span_le_Eqv H F.2) _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Gen
section Forms
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
open Classical
abbrev Hc (S : StepIn M i hi G) (β : S.Ch) : GAtP p := gatCh G fun a : S.cmpt β => S.eC ⟨β, a⟩
def projC {Cl X : Type} [AddCommGroup X] [Module ℂ X] (V : Submodule ℂ (Cl → X)) (c : Cl) : Submodule ℂ X :=
  V.map (LinearMap.proj (R := ℂ) (φ := fun _ : Cl => X) c)
def IsPiSub {Cl X : Type} [AddCommGroup X] [Module ℂ X] (V : Submodule ℂ (Cl → X)) : Prop :=
  ∀ f : Cl → X, (∀ c, f c ∈ projC V c) → f ∈ V
abbrev FiBc (S : StepIn M i hi G) (β : S.Ch) (c : {c // S.chOf c = β}) := projC (FiB S β) c
def FiBPi (S : StepIn M i hi G) (β : S.Ch) : Prop := IsPiSub (FiB S β)
def RankTie (S : StepIn M i hi G) (β : S.Ch) : Prop :=
  KAat.CompInj (S.K β).lev (S.loc β) ∧ (∀ a, PStabEq.GamOnto (S.K β).lev (S.loc β) a) ∧ PStabEq.LocHypC (S.K β).lev (S.loc β)
def RepOk (S : StepIn M i hi G) (β : S.Ch) (rep : {c // S.chOf c = β} → S.cmpt β × (Hc S β).P.Tup) : Prop :=
  ∀ c, ∃ (g : ∀ v, GL (Fin ((Hc S β).P.m + 1)) ((Hc S β).P.Qq v)) (γ₀ : GL (Fin (D.R.N i)) D.host.E) (κ₀ : (S.K β).lev.U),
    γ₀ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) ∧
    (∀ v, (rep c).2 v = colSpan ((Hc S β).P.W v) (g v : Matrix (Fin ((Hc S β).P.m + 1)) (Fin ((Hc S β).P.m + 1)) ((Hc S β).P.Qq v))) ∧
    (S.loc β).IsPt (rep c).1 g (bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ₀ * ((S.K β).y c).1 * κ₀.1)
def InvLeOf (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) : Prop :=
  BlockRationalityField → (∀ β, S.Core e β) → KAat.ChX S → ∀ β rep, RepOk S β rep → ∀ c,
    FiniteDimensional G.Kf (InvK (Hc S β) (rep c).1 (rep c).2) ∧
      finrank G.Kf (InvK (Hc S β) (rep c).1 (rep c).2) ≤ finrank ℂ (FiBc S β c)
def FiBPiAll (S : StepIn M i hi G) : Prop := ∀ β, FiBPi S β
end Forms
section LocJ
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
  {hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w hg)} {Lv : Levels Fl} {i : ℕ}
  (hi : i + 1 ≤ D.R.m) {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P}
end LocJ
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
  GlobalTheory.HP
section Gen
variable {LL K C Y WK V : Type} [Field LL] [Field K] [Field C] (e : LL →+* K)
  [AddCommGroup Y] [Module LL Y] [AddCommGroup WK] [Module K WK] [AddCommGroup V] [Module C V]
end Gen
section RatPts
variable {LL Kf : Type} [Field LL] [Field Kf] (e : LL →+* Kf)
end RatPts
section Inv
variable {p : ℕ} (H : GAtP p) {LL : Type} [Field LL] (e : LL →+* H.Kf)
abbrev YR (H : GAtP p) (LL : Type) [Field LL] : Type :=
  MvPolynomial (Σ v : Fin H.P.nV, Fin (H.P.n' v) × (Fin (H.P.m + 1) × Fin (H.P.m + 1))) LL
theorem map_smul_e (r : LL) (Q : YR H LL) : MvPolynomial.map e (r • Q) = e r • MvPolynomial.map e Q := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
def YInv (a : H.comp) (L : H.P.Tup) : Submodule LL (YR H LL) where
  carrier := {Q | MvPolynomial.map e Q ∈ H.P.Vtup ∧ ∀ γ : (H.lev a).Γ, (H.lev a).smul γ L = L →
    ((H.lev a).χ γ : H.O) • (H.lev a).actX γ (MvPolynomial.map e Q) = MvPolynomial.map e Q}
  add_mem' := fun {Q Q'} h h' => by
    simp only [Set.mem_ofPred_eq, map_add] at h h' ⊢
    exact ⟨Submodule.add_mem _ h.1 h'.1, fun γ hγ => by rw [smul_add, h.2 γ hγ, h'.2 γ hγ]⟩
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact ⟨Submodule.zero_mem _, fun γ _ => by rw [smul_zero]⟩
  smul_mem' := fun r Q h => by
    simp only [Set.mem_ofPred_eq] at h ⊢
    rw [map_smul_e]
    refine ⟨Submodule.smul_mem _ _ h.1, fun γ hγ => ?_⟩
    rw [map_smul, ← algebraMap_smul H.Kf, smul_smul, mul_comm, ← smul_smul, algebraMap_smul, h.2 γ hγ]
def SpanRat : Prop :=
  H.P.Vtup ≤ Submodule.span H.Kf (MvPolynomial.map e '' {Q : YR H LL | MvPolynomial.map e Q ∈ H.P.Vtup})
def ActRat (a : H.comp) (L : H.P.Tup) : Prop :=
  ∀ γ : (H.lev a).Γ, (H.lev a).smul γ L = L → ∀ Q : YR H LL, MvPolynomial.map e Q ∈ H.P.Vtup →
    ∃ Q' : YR H LL, MvPolynomial.map e Q' ∈ H.P.Vtup ∧
      MvPolynomial.map e Q' = ((H.lev a).χ γ : H.O) • (H.lev a).actX γ (MvPolynomial.map e Q)
end Inv
section Rec
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
def ActRatOf (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) : Prop :=
  BlockRationalityField → (∀ β, S.Core e β) → KAat.ChX S → ∀ β rep, RepOk S β rep → ∀ c, ActRat (Hc S β) e (rep c).1 (rep c).2
def ValLiftOf (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) : Prop :=
  BlockRationalityField → (∀ β, S.Core e β) → KAat.ChX S → ∀ β rep, RepOk S β rep → ∀ c,
    ∃ Φ : YInv (Hc S β) e (rep c).1 (rep c).2 →+ FiBc S β c,
      ∀ (k : ℕ) (Q : Fin k → YInv (Hc S β) e (rep c).1 (rep c).2), LinearIndependent D.what₂.LL Q → LinearIndependent ℂ (Φ ∘ Q)
def InvVal (S : StepIn M i hi G) (β : S.Ch) (c : {c // S.chOf c = β}) : Set (Formalism.L2.Forms.Frames (gramC (gramN D i hi) (embT D)) → ℂ) :=
  {v | v ∈ ValC (gramC (gramN D i hi) (embT D)) (lamTG M i) ∧
    ∀ γ : GL (Fin (D.R.N i)) D.host.E, γ ∈ Formalism.UG.UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) → ∀ κ : (S.K β).lev.U,
      ((S.K β).y c).1 = Formalism.UG.bc (Formalism.UG.inclE (F := D.host.F) (IsDedekindDomain.FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ * ((S.K β).y c).1 * κ.1 →
      ∀ y y' : Formalism.L2.Forms.Frames (gramC (gramN D i hi) (embT D)), IsTr (atInf (embT D) γ) y' y → v y = ((S.K β).lev.chi κ : ℂ) * v y'}
def FormsOnClassOf (S : StepIn M i hi G) : Prop :=
  ∀ β (c : {c // S.chOf c = β}) v, v ∈ InvVal S β c → v ∈ FiBc S β c
def CmpLiftOf (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) : Prop :=
  BlockRationalityField → (∀ β, S.Core e β) → KAat.ChX S → ∀ β rep, RepOk S β rep → ∀ c,
    ∃ Φ : YInv (Hc S β) e (rep c).1 (rep c).2 →+ (Formalism.L2.Forms.Frames (gramC (gramN D i hi) (embT D)) → ℂ), (∀ Q, Φ Q ∈ InvVal S β c) ∧
      ∀ (k : ℕ) (Q : Fin k → YInv (Hc S β) e (rep c).1 (rep c).2), LinearIndependent D.what₂.LL Q → LinearIndependent ℂ (Φ ∘ Q)
end Rec
section Card
variable {D : D7} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
end Card
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]
def LawAt (S : StepLevel F E σ J T f bad) (emb : ι → E →+* ℂ) (y0 : UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (v : Formalism.L2.Forms.Frames (gramC J emb) → ℂ) : Prop :=
  ∀ γ : GL (Fin n) E, γ ∈ UJ (σ : E →+* E) J → ∀ κ : S.U,
    y0.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * y0.1 * κ.1 →
    ∀ y y' : Formalism.L2.Forms.Frames (gramC J emb), IsTr (atInf emb γ) y' y → v y = (S.chi κ : ℂ) * v y'
end Gen
open Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard GlobalTheory.HP GlobalTheory.HP
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms MvPolynomial NumberField IsDedekindDomain
section Tr
variable {ι : Type} [Fintype ι] {n : ℕ}
def foTr {Gm : ι → Matrix (Fin n) (Fin n) ℂ} (g : ι → Matrix (Fin n) (Fin n) ℂ) (hg : ∀ τ, IsUnit (g τ).det)
    (y : Formalism.L2.Forms.Frames Gm) : Formalism.L2.Forms.Frames Gm :=
  (⟨fun τ => g τ * y.1 τ, fun τ => by rw [Matrix.det_mul]; exact (hg τ).mul (y.2 τ)⟩ :
    {y : ι → Matrix (Fin n) (Fin n) ℂ // ∀ τ, IsUnit (y τ).det})
def blockRowSubstitutionAlgHom (g : ι → Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (ι × Fin n × Fin n) ℂ →ₐ[ℂ] MvPolynomial (ι × Fin n × Fin n) ℂ :=
  aeval fun x => ∑ c : Fin n, C (g x.1 x.2.1 c) * X (x.1, c, x.2.2)
end Tr
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T fT : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]
theorem foInf_unit (emb : ι → E →+* ℂ) (γ : GL (Fin n) E) (τ : ι) : IsUnit (atInf emb γ.1 τ).det := by
  have h := ((Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit).map (emb τ)
  rwa [RingHom.map_det] at h
def foTrR (emb : ι → E →+* ℂ) (γ : GL (Fin n) E) (y : Formalism.L2.Forms.Frames (gramC J emb)) : Formalism.L2.Forms.Frames (gramC J emb) :=
  foTr (atInf emb γ.1) (foInf_unit emb γ) y
def FoInv (S : StepLevel F E σ J T fT bad) (emb : ι → E →+* ℂ) (y0 : UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (v : Formalism.L2.Forms.Frames (gramC J emb) → ℂ) : Prop :=
  ∀ γ : GL (Fin n) E, γ ∈ UJ (σ : E →+* E) J → ∀ κ : S.U,
    y0.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * y0.1 * κ.1 →
    ∀ y y' : Formalism.L2.Forms.Frames (gramC J emb), IsTr (atInf emb γ) y' y → v y = (S.chi κ : ℂ) * v y'
variable (S : StepLevel F E σ J T fT bad) (emb : ι → E →+* ℂ)
open Classical in

def foForm (y0 : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (v : Formalism.L2.Forms.Frames (gramC J emb) → ℂ) :
    UPts σ J (FiniteAdeleRing (𝓞 F) F) → Formalism.L2.Forms.Frames (gramC J emb) → ℂ := fun x =>
  if h : ∃ γ : GL (Fin n) E, γ ∈ UJ (σ : E →+* E) J ∧ ∃ κ : S.U,
      x.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * y0.1 * κ.1 then
    fun y => (S.chi h.choose_spec.2.choose : ℂ) * v (foTrR emb h.choose⁻¹ y)
  else 0
variable {S emb}
end Adelic
section Rec
open Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard GlobalTheory.HP GlobalTheory.HP
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
end Rec
section Card
open Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard GlobalTheory.HP GlobalTheory.HP
variable {D : D7} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
end Card
end GlobalTheory.HP
end
section
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
namespace GlobalTheory.HP
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
section Gen
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
variable {Tau : Type} [Fintype Tau] (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau)
end Gen
section Main
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {n : ℕ}
end Main
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard GlobalTheory.HP GlobalTheory.HP GlobalTheory.HP
section Rec
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
def trN (D : D7) (i : ℕ) (hi : i ≤ D.R.m) (γ0 : GL (Fin (D.R.N i)) D.host.E) :
    (Formalism.L2.Forms.Frames (Formalism.L2.Forms.gramC (gramN D i hi) (embT D)) → ℂ) →ₗ[ℂ]
      (Formalism.L2.Forms.Frames (Formalism.L2.Forms.gramC (gramN D i hi) (embT D)) → ℂ) where
  toFun h := fun z => (detF (cTw D i) z)⁻¹ * h (foTrR (embT D) γ0 z)
  map_add' h h' := by funext z; simp only [Pi.add_apply]; ring
  map_smul' a h := by funext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
def phiC (S : StepIn M i hi G) (β : S.Ch) (γ0 : GL (Fin (D.R.N i)) D.host.E) :
    XR (Hc S β).P ℂ →ₗ[ℂ] (Formalism.L2.Forms.Frames (Formalism.L2.Forms.gramC (gramN D i hi) (embT D)) → ℂ) :=
  (trN D i hi γ0).comp
    (evC (Hc S β).P (S.loc β).rk S.pos (Formalism.L2.Forms.gramC (gramN D i hi) (embT D)) (crdB (embT D) (S.loc β).B))
def VtupDesc (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) : Prop :=
  ∀ β (Q : YR (Hc S β) D.what₂.LL), MvPolynomial.map e Q ∈ (Hc S β).P.Vtup → MvPolynomial.map D.what₂.embLL Q ∈ VtupR (Hc S β).P ℂ
def EvValLe (S : StepIn M i hi G) (β : S.Ch) : Prop :=
  ∀ Q ∈ VtupR (Hc S β).P ℂ,
    evC (Hc S β).P (S.loc β).rk S.pos (Formalism.L2.Forms.gramC (gramN D i hi) (embT D)) (crdB (embT D) (S.loc β).B) Q ∈
      Formalism.L2.Forms.ValC (Formalism.L2.Forms.gramC (gramN D i hi) (embT D)) (M.lam i)
def CmpInvOf (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) : Prop :=
  BlockRationalityField → (∀ β, S.Core e β) → KAat.ChX S → ∀ β rep, RepOk S β rep → ∀ c
    (g : ∀ v, GL (Fin ((Hc S β).P.m + 1)) ((Hc S β).P.Qq v)) (γ0 : GL (Fin (D.R.N i)) D.host.E) (κ0 : (S.K β).lev.U),
    γ0 ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) →
    (∀ v, (rep c).2 v = colSpan ((Hc S β).P.W v) (g v : Matrix (Fin ((Hc S β).P.m + 1)) (Fin ((Hc S β).P.m + 1)) ((Hc S β).P.Qq v))) →
    (S.loc β).IsPt (rep c).1 g (bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ0 * ((S.K β).y c).1 * κ0.1) →
    ∀ Q ∈ YInv (Hc S β) e (rep c).1 (rep c).2,
      FoInv (S.K β).lev (embT D) ((S.K β).y c) (phiC S β γ0 (MvPolynomial.map D.what₂.embLL Q))
end Rec
section Card
variable {D : D7} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
end Card
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard GlobalTheory.HP GlobalTheory.HP GlobalTheory.HP GlobalTheory.HP
section Desc
variable {LL K : Type} [Field LL] [Field K] (e : LL →+* K)
end Desc
section Rec
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
end Rec
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard GlobalTheory.HP GlobalTheory.HP GlobalTheory.HP GlobalTheory.HP
  GlobalTheory.HP
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T fT : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {S : StepLevel F E σ J T fT bad} {emb : Tau → E →+* ℂ} {c : ℤ}
end Gen
section Rec
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
def CmpInvRawOf (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) : Prop :=
  BlockRationalityField → (∀ β, S.Core e β) → KAat.ChX S → ∀ β rep, RepOk S β rep → ∀ c
    (g : ∀ v, GL (Fin ((Hc S β).P.m + 1)) ((Hc S β).P.Qq v)) (γ0 : GL (Fin (D.R.N i)) D.host.E) (κ0 : (S.K β).lev.U),
    γ0 ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) →
    (∀ v, (rep c).2 v = colSpan ((Hc S β).P.W v) (g v : Matrix (Fin ((Hc S β).P.m + 1)) (Fin ((Hc S β).P.m + 1)) ((Hc S β).P.Qq v))) →
    (S.loc β).IsPt (rep c).1 g (bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ0 * ((S.K β).y c).1 * κ0.1) →
    ∀ Q ∈ YInv (Hc S β) e (rep c).1 (rep c).2,
      FoInv (S.K β).lev (embT D) ((S.K β).y c) (fun z =>
        evC (Hc S β).P (S.loc β).rk S.pos (gramC (gramN D i hi) (embT D)) (crdB (embT D) (S.loc β).B)
          (MvPolynomial.map D.what₂.embLL Q) (foTrR (embT D) γ0 z))
end Rec
section Card
variable {D : D7} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
end Card
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard GlobalTheory.HP GlobalTheory.HP GlobalTheory.HP GlobalTheory.HP
  GlobalTheory.HP GlobalTheory.HP
section Rec
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
def EvValCAt (S : StepIn M i hi G) (β : S.Ch) : Prop :=
  EvValC (Hc S β).P (S.loc β).rk S.pos (gramC (gramN D i hi) (embT D)) (atInfGL (embT D) (S.loc β).B⁻¹) (M.lam i)
end Rec
section Card
variable {D : D7} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
end Card
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard GlobalTheory.HP GlobalTheory.HP GlobalTheory.HP GlobalTheory.HP
  GlobalTheory.HP GlobalTheory.HP GlobalTheory.HP
section Rec
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
end Rec
section Card
variable {D : D7} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
end Card
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PValIntN
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
  {hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w hg)} {Lv : Levels Fl} {j : ℕ}
  (hj : j + 1 ≤ D.R.m) {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P}
structure LatTies (w : D.what₂.places.Pl) (Fo : FormsIn M (j + 1) hj) (β : Fo.Ch)
    (Lb : Submodule (𝓞 D.host.E) (Fin (D.sp.X (j + 1)).rank → D.host.E)) : Prop where
  siteGood_prime_torsion : ¬ D.what₂.places.resChar w ∣ Fo.T
  Lb_eq : (Fo.K β).lev.Lb = reL (rankN D (j + 1) hj) Lb
  lat : ∀ cl : {c // Fo.chOf c = β}, Submodule.IsLattice D.host.E (Fo.lat cl.1)
  chi : ∀ κ : (Fo.K β).lev.U, ∃ r ∈ intW D.what₂.places w, r⁻¹ ∈ intW D.what₂.places w ∧
    D.what₂.embLL r = ((Fo.K β).lev.chi κ : ℂ)
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PValIntN
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {p : ℕ} {G : GAtP p}
end Gen
variable {D : D7}
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.KAat
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} {S : StepIn M i hi G} {e : D.what₂.LL →+* G.Kf}
end GlobalTheory.HP
end
section
namespace GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PStabEq Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ.PValIntN GlobalTheory.HP
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X0 : Formalism.L2.Herm.Herm0 D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
section Step
variable {j : ℕ} (hj : j + 1 ≤ D.R.m) {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P}
set_option maxHeartbeats 2000000 in

structure StepTies (Fo : FormsIn M (j + 1) hj) (Lc : LocIn X0 u w h Lv j Fo.Ch) (Gt : GatTies D) (c : LatCmp D) : Prop where

  frRat : ∀ β, FrRatJ (Lc.t β) Lc.B

  sameU : ∀ β, SameUlocJ hj (Fo.K β).lev (Lc.Uloc β)

  hypT : ∀ β, HypTJ (Lc.t β)

  bad_p : ∀ w' ∈ Fo.bad, ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∉ w'.asIdeal

  std : cT (sigD D : D.host.E →+* D.host.E) (reGL (rankN D (j + 1) hj) D.host.E Lc.B).1 * gramN D (j + 1) hj *
    (reGL (rankN D (j + 1) hj) D.host.E Lc.B).1 = 1

  psi : ∀ β, UnitCharacterChartCompatibility hj (Fo.K β).lev (c.embW u w h) (Lc.ψ β)

  chRat : ∀ β cl, ∃ r : D.what₂.LL, D.what₂.embLL r = ((Fo.tw β).ch ((Fo.K β).y cl) : ℂ)

  hypC : ∀ β, HypTJC (Lc.t β)

  ok : Fo.okW w

  siteGood_prime_torsion : ¬ D.what₂.places.resChar w ∣ Fo.T

  Lb_eq : ∀ β, (Fo.K β).lev.Lb = reL (rankN D (j + 1) hj) (Lc.Lb β)
variable {hj} {Gt : GatTies D} {c : LatCmp D} {T : ∀ u : D.what₂.Word, Forms0 D u}
  {Fo : FormsIn M (j + 1) hj} {Lc : LocIn X0 u w h Lv j Fo.Ch}
end Step
structure HypTiesI (X0 : Formalism.L2.Herm.Herm0 D) (I : CmpJIn Tw u μ w h Lv) (Gt : GatTies D) (c : LatCmp D) : Prop where

  fl_t : Fl.t = D.R.t

  fill : FillTie Gt u w h Fl

  step : ∀ j hj, ∃ (Fo : FormsIn (I.at' j hj).M (j + 1) hj) (Lc : LocIn X0 u w h Lv j Fo.Ch),
    (I.at' j hj).st = stepInOf hj Fo Lc (Gt.gat_pos u w h) ∧ StepTies hj Fo Lc Gt c
variable {Gt : GatTies D} {c : LatCmp D} {T : ∀ u : D.what₂.Word, Forms0 D u}
end GlobalTheory.HP
end
end


