-- Prove2me | Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:53:58.743827+00:00
-- url     : https://prove2.me/theorems/91ceb621-8626-5e64-b53f-f5c45eb910a1
-- title:
--   Sign At Base Place Eq Embedding
-- statement:
--   Definitions and structural lemmas for Sign At Base Place Eq Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/SignAtBasePlaceEqEmbedding.lean

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
import Definitions.hex_cd.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_fd.hex_13.Thm_Formalism_IndefR_NX_BC_bc_j_incl
import Theorems.hex_d1.hex_ef.Thm_Formalism_IndefR_NX_BC_bc_nrm_wkE
import Theorems.hex_b2.hex_d0.Thm_Formalism_IndefR_NX_BC_bc_rho_incl
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b1.hex_94.Thm_Formalism_L2_DIV_ChainTie_evidence
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_92.hex_99.Thm_Formalism_L2_Indef_LevelLink_Tw_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_SeriesTie_HeckeTie_eq
import Theorems.hex_41.hex_9a.Thm_GlobalTheory_SmoothDescent_incl_injective
import Theorems.hex_d9.hex_71.Thm_GlobalTheory_ThetaTrace_IsThetaTrace_smul
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_TwistChoice_ReadsAt_inW1
import Theorems.hex_e5.hex_65.Thm_GlobalTheory_TwistChoice_SameExport_refl
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_TwistChoice_SameField_refl
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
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
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.TwInputs.Move
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Tensor
variable {R R' K K' M M' : Type} [CommRing R] [CommRing R'] [AddCommGroup K] [AddCommGroup K'] [AddCommGroup M] [AddCommGroup M']
  [Module R K] [Module R M] [Module R' K'] [Module R' M']
def tensMap (r : R →+* R') (κ : K →+ K') (φ : M →+ M') (hκ : ∀ c a, κ (c • a) = r c • κ a) (hφ : ∀ c x, φ (c • x) = r c • φ x) :
    K ⊗[R] M →+ K' ⊗[R'] M' :=
  TensorProduct.liftAddHom
    { toFun := fun a => (TensorProduct.mk R' K' M' (κ a)).toAddMonoidHom.comp φ
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp [TensorProduct.add_tmul] }
    fun c a x => by
      change κ (c • a) ⊗ₜ[R'] φ x = κ a ⊗ₜ[R'] φ (c • x)
      rw [hκ, hφ, TensorProduct.smul_tmul]
theorem tens_ext {P : Type} [AddCommGroup P] {f g : K ⊗[R] M →+ P} (h : ∀ a x, f (a ⊗ₜ x) = g (a ⊗ₜ x)) : f = g :=
  AddMonoidHom.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a x => exact h a x
    | add x y hx hy => rw [map_add, map_add, hx, hy]
theorem symm_smul {r : R ≃+* R'} {φ : M ≃+ M'} (hφ : ∀ c x, φ (c • x) = r c • φ x) (c : R') (x : M') :
    φ.symm (c • x) = r.symm c • φ.symm x :=
  φ.injective (by rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply, r.apply_symm_apply])
def tensEquiv (r : R ≃+* R') (κ : K ≃+ K') (φ : M ≃+ M') (hκ : ∀ c a, κ (c • a) = r c • κ a)
    (hφ : ∀ c x, φ (c • x) = r c • φ x) : K ⊗[R] M ≃+ K' ⊗[R'] M' :=
  AddMonoidHom.toAddEquiv (tensMap r.toRingHom κ.toAddMonoidHom φ.toAddMonoidHom hκ hφ)
    (tensMap r.symm.toRingHom κ.symm.toAddMonoidHom φ.symm.toAddMonoidHom (symm_smul hκ) (symm_smul hφ))
    (tens_ext fun a x => congrArg₂ (· ⊗ₜ[R] ·) (κ.symm_apply_apply a) (φ.symm_apply_apply x))
    (tens_ext fun a x => congrArg₂ (· ⊗ₜ[R'] ·) (κ.apply_symm_apply a) (φ.apply_symm_apply x))
end Tensor
section Ks
variable {LL LL' LL'' Ks Ks' Ks'' WL WL' WL'' G G' G'' : Type} [Field LL] [Field LL'] [Field LL'']
  [Field Ks] [NumberField Ks] [Algebra Ks LL] [Field Ks'] [NumberField Ks'] [Algebra Ks' LL']
  [Field Ks''] [NumberField Ks''] [Algebra Ks'' LL'']
  [AddCommGroup WL] [Module LL WL] [Module Ks WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
  [AddCommGroup WL'] [Module LL' WL'] [Module Ks' WL'] [Module (𝓞 Ks') WL'] [IsScalarTower (𝓞 Ks') Ks' WL']
  [AddCommGroup WL''] [Module LL'' WL''] [Module Ks'' WL''] [Module (𝓞 Ks'') WL''] [IsScalarTower (𝓞 Ks'') Ks'' WL'']
  {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
  {W' : (LL' →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W' σ)] [∀ σ, InnerProductSpace ℂ (W' σ)]
  {W'' : (LL'' →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W'' σ)] [∀ σ, InnerProductSpace ℂ (W'' σ)]
  [Group G] [Group G'] [Group G'']
structure KsIso (ι : LL →+* LL') (eK : Ks ≃+* Ks') (γ : G ≃* G') (A : Arith.FormsL LL Ks WL W G)
    (A' : Arith.FormsL LL' Ks' WL' W' G') where

  φ : A.WK ≃+ A'.WK

  alg : ∀ c, algebraMap Ks' LL' (eK c) = ι (algebraMap Ks LL c)

  smul : ∀ (c : Ks) (x : A.WK), φ (c • x) = eK c • φ x

  mk_iff : ∀ x : A.WK, (x : WL) ∈ A.MK ↔ (φ x : WL') ∈ A'.MK

  rho : ∀ g (x y : A.WK), A.ρ g x = y ↔ A'.ρ (γ g) (φ x) = φ y

  chi : ∀ g, (A'.chi (γ g) : LL') = ι (A.chi g : LL)
namespace KsIso
def refl (A : Arith.FormsL LL Ks WL W G) : KsIso (RingHom.id LL) (RingEquiv.refl Ks) (MulEquiv.refl G) A A where
  φ := AddEquiv.refl _
  alg _ := rfl
  smul _ _ := rfl
  mk_iff _ := Iff.rfl
  rho _ _ _ := Iff.rfl
  chi _ := rfl
variable {ι : LL →+* LL'} {eK : Ks ≃+* Ks'} {γ : G ≃* G'} {A : Arith.FormsL LL Ks WL W G} {A' : Arith.FormsL LL' Ks' WL' W' G'}
def trans {ι' : LL' →+* LL''} {eK' : Ks' ≃+* Ks''} {γ' : G' ≃* G''} {A'' : Arith.FormsL LL'' Ks'' WL'' W'' G''}
    (q : KsIso ι eK γ A A') (q' : KsIso ι' eK' γ' A' A'') : KsIso (ι'.comp ι) (eK.trans eK') (γ.trans γ') A A'' where
  φ := q.φ.trans q'.φ
  alg c := (q'.alg _).trans (congrArg ι' (q.alg c))
  smul c x := (congrArg q'.φ (q.smul c x)).trans (q'.smul _ _)
  mk_iff x := (q.mk_iff x).trans (q'.mk_iff _)
  rho g x y := (q.rho g x y).trans (q'.rho _ _ _)
  chi g := (q'.chi _).trans (congrArg ι' (q.chi g))
def copy (q : KsIso ι eK γ A A') {ι₁ : LL →+* LL'} {eK₁ : Ks ≃+* Ks'} {γ₁ : G ≃* G'} (hι : ∀ x, ι₁ x = ι x)
    (hK : ∀ x, eK₁ x = eK x) (hγ : ∀ x, γ₁ x = γ x) : KsIso ι₁ eK₁ γ₁ A A' where
  φ := q.φ
  alg c := by rw [hK, hι, q.alg]
  smul c x := by rw [hK, q.smul]
  mk_iff := q.mk_iff
  rho g x y := by rw [hγ, q.rho]
  chi g := by rw [hγ, hι, q.chi]
end KsIso
end Ks
section OfIso
variable {LL Ks Ks' WL WL' G G' : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
  [Field Ks'] [NumberField Ks'] [Algebra Ks' LL]
  [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
  [AddCommGroup WL'] [Module LL WL'] [Module Ks' WL'] [IsScalarTower Ks' LL WL'] [Module (𝓞 Ks') WL']
  [IsScalarTower (𝓞 Ks') Ks' WL']
  {W W' : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
  [∀ σ, NormedAddCommGroup (W' σ)] [∀ σ, InnerProductSpace ℂ (W' σ)] [Group G] [Group G']
def KsIso.ofFormsIso {A : Arith.FormsL LL Ks WL W G} {A' : Arith.FormsL LL Ks' WL' W' G'} (f : NX.FormsIso A A') :
    KsIso (RingHom.id LL) f.eK f.eG A A' where
  φ :=
    { toFun := fun x => ⟨f.e x, (f.wk _).1 x.2⟩
      invFun := fun y => ⟨f.e.symm y, (f.wk _).2 (by rw [f.e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (f.e.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (f.e.apply_symm_apply _)
      map_add' := fun x y => Subtype.ext (map_add f.e x.1 y.1) }
  alg := f.eK_LL
  smul c x := Subtype.ext (by
    change f.e (c • (x : WL)) = f.eK c • f.e x
    rw [← algebraMap_smul LL c, map_smul, ← algebraMap_smul LL (f.eK c), f.eK_LL])
  mk_iff x := f.mkK x
  rho g x y := by
    change _ ↔ A'.ρ (f.eG g) (f.e x) = f.e y
    rw [← f.rho, f.e.injective.eq_iff]
  chi g := congrArg Units.val (f.chi g)
end OfIso
section BC
variable {Ks L0 : Type} [Field L0] [NumberField L0] [Field Ks] [NumberField Ks] [Algebra Ks L0]
  (L : Type) [Field L] [NumberField L] [Algebra L0 L] [Algebra Ks L] [IsScalarTower Ks L0 L]
  {WL : Type} [AddCommGroup WL] [Module L0 WL] [Module Ks WL] [IsScalarTower Ks L0 WL] [Module (𝓞 Ks) WL]
  [IsScalarTower (𝓞 Ks) Ks WL]
  {W : (L0 →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)] {G : Type} [Group G]
def KsIso.bc (A : Arith.FormsL L0 Ks WL W G) :
    KsIso (algebraMap L0 L) (RingEquiv.refl Ks) (MulEquiv.refl G) A (NX.BC.bc L A) where
  φ := (NX.BC.wkE L A).toAddEquiv
  alg c := IsScalarTower.algebraMap_apply Ks L0 L c
  smul c x := (NX.BC.wkE L A).map_smul c x
  mk_iff x :=
    ⟨fun ⟨_, h⟩ => ⟨(NX.BC.wkE L A x).2, fun lp y => (NX.BC.bc_nrm_wkE L A lp y x).trans_le (h lp y)⟩,
      fun ⟨_, h⟩ => ⟨x.2, fun lp y => (NX.BC.bc_nrm_wkE L A lp y x).symm.trans_le (h lp y)⟩⟩
  rho g x y := by
    change _ ↔ (NX.BC.bc L A).ρ g (NX.BC.incl Ks L0 L WL x) = NX.BC.incl Ks L0 L WL y
    rw [NX.BC.bc_rho_incl, (NX.BC.incl_injective Ks L0 L WL).eq_iff]
  chi _ := rfl
theorem KsIso.bc_j (A : Arith.FormsL L0 Ks WL W G) (σ : L →+* ℂ) (x : A.WK) :
    (NX.BC.bc L A).j σ ((KsIso.bc L A).φ x : NX.BC.BCW Ks L0 L WL) = A.j (σ.comp (algebraMap L0 L)) x :=
  NX.BC.bc_j_incl L A σ x
end BC
section Fm
variable {R R' : Ranks} {H : Host R} {H' : Host R'} {what₂ : Rows.Data R} {rows' : Rows.Data R'}
  [NumberField what₂.LL] [StarRing what₂.LL] [NumberField rows'.LL] [StarRing rows'.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {LL0' : IntermediateField ℚ rows'.LL} {N : NData R H what₂} {N' : NData R' H' rows'}
  {tw : NTw R H what₂ LL0 N} {tw' : NTw R' H' rows' LL0' N'}
abbrev fracEquiv {O O' : Type} [CommRing O] [CommRing O'] (κ : O ≃+* O') : FractionRing O ≃+* FractionRing O' :=
  IsFractionRing.ringEquivOfRingEquiv κ
structure Scal (ι : what₂.LL →+* rows'.LL) (e : ↥LL0' ≃+* ↥LL0) (i : tw.Tw) (i' : tw'.Tw) (b : Bool) (κ : tw.O i ≃+* tw'.O i') :
    Prop where

  above : ∀ x : ↥LL0', ι (e x : what₂.LL) = (x : rows'.LL)

  read : ∀ x : ↥LL0', fracEquiv κ (NX.BC.rdTw tw i b (e x)) = NX.BC.rdTw tw' i' b x
variable {S : NX.RatDat tw} {S' : NX.RatDat tw'} {ι : what₂.LL →+* rows'.LL} {e : ↥LL0' ≃+* ↥LL0} {i : tw.Tw} {i' : tw'.Tw}
  {b : Bool} {κ : tw.O i ≃+* tw'.O i'} {eK : S.Ks ≃+* S'.Ks} {γ : S.G ≃* S'.G} {j j' : ℕ}
theorem Scal.read' (s : Scal ι e i i' b κ) {x : ↥LL0} {x' : ↥LL0'} (h : (x' : rows'.LL) = ι (x : what₂.LL)) :
    fracEquiv κ (NX.BC.rdTw tw i b x) = NX.BC.rdTw tw' i' b x' := by
  rw [← s.read, show e x' = x from Subtype.ext (ι.injective ((s.above x').trans h))]
theorem Scal.place (s : Scal ι e i i' b κ) (q : KsIso ι eK γ (S.A j) (S'.A j')) (c : S.Ks) :
    fracEquiv κ (NX.ιK S i b c) = NX.ιK S' i' b (eK c) :=
  s.read' (x := S.kKs c) (x' := S'.kKs (eK c)) (by rw [S.kKs_spec, S'.kKs_spec, q.alg])
def fmOf (s : Scal ι e i i' b κ) (q : KsIso ι eK γ (S.A j) (S'.A j')) : NX.Fm S i j b ≃+ NX.Fm S' i' j' b :=
  tensEquiv (K := NX.KB S i b) (K' := NX.KB S' i' b) (M := NX.FmK S j) (M' := NX.FmK S' j') eK (fracEquiv κ).toAddEquiv q.φ
    (fun c a => (map_mul (fracEquiv κ) (NX.ιK S i b c) a).trans (congrArg (· * _) (s.place q c))) q.smul
variable (s : Scal ι e i i' b κ) (q : KsIso ι eK γ (S.A j) (S'.A j'))
theorem fmOf_smul (c : FractionRing (tw.O i)) (x : NX.Fm S i j b) : fmOf s q (c • x) = fracEquiv κ c • fmOf s q x :=
  DFunLike.congr_fun (tens_ext (R := S.Ks) (K := NX.KB S i b) (M := NX.FmK S j)
    (f := (fmOf s q).toAddMonoidHom.comp (DistribSMul.toAddMonoidHom (NX.Fm S i j b) c))
    (g := (DistribSMul.toAddMonoidHom (NX.Fm S' i' j' b) (fracEquiv κ c)).comp (fmOf s q).toAddMonoidHom)
    fun a x => congrArg (fun z : NX.KB S' i' b => (z ⊗ₜ[S'.Ks] (show NX.FmK S' j' from q.φ x) :
      NX.KB S' i' b ⊗[S'.Ks] NX.FmK S' j')) (map_mul (fracEquiv κ) c a)) x
variable (tw' S ι e)
abbrev algKsBC : Algebra S.Ks rows'.LL := (ι.comp (algebraMap S.Ks what₂.LL)).toAlgebra
theorem towKsBC : letI := ι.toAlgebra
    letI := algKsBC S ι
    IsScalarTower S.Ks what₂.LL rows'.LL :=
  letI := ι.toAlgebra
  letI := algKsBC S ι
  IsScalarTower.of_algebraMap_eq fun _ => rfl
def ratDatBC (he : ∀ x : ↥LL0', ι (e x : what₂.LL) = (x : rows'.LL)) (c : G0g N ≃* G0g N') :
    NX.RatDat tw' :=
  letI := ι.toAlgebra
  letI := algKsBC S ι
  haveI := towKsBC S ι
  { Ks := S.Ks
    WL := fun j => NX.BC.BCW S.Ks what₂.LL rows'.LL (S.WL j)
    modWL := fun j => NX.BC.modL S.Ks what₂.LL rows'.LL (S.WL j)
    modKsWL := fun j => NX.BC.modKs S.Ks what₂.LL rows'.LL (S.WL j)
    towWL := fun j => NX.BC.towKsL S.Ks what₂.LL rows'.LL (S.WL j)
    modOLLWL := fun _ => NX.BC.modOL rows'.LL
    towOLLWL := fun _ => NX.BC.towOL rows'.LL
    modOKsWL := fun _ => NX.BC.modOKs rows'.LL
    towOKsWL := fun _ => NX.BC.towOKs rows'.LL
    W := fun j => NX.BC.Wbc what₂.LL rows'.LL (S.W j)
    G := S.G
    eG := S.eG.trans c
    A := fun j => NX.BC.bc rows'.LL (S.A j)
    kKs := e.symm.toRingHom.comp S.kKs
    kKs_spec := fun x => by
      have h := he (e.symm (S.kKs x))
      rw [e.apply_symm_apply, S.kKs_spec] at h
      exact h.symm }
variable (he : ∀ x : ↥LL0', ι (e x : what₂.LL) = (x : rows'.LL)) (c : G0g N ≃* G0g N')
def kBC : S.Ks ≃+* (ratDatBC tw' S ι e he c).Ks := RingEquiv.refl S.Ks
def gBC : S.G ≃* (ratDatBC tw' S ι e he c).G := MulEquiv.refl S.G
def ksBC (j : ℕ) : KsIso ι (kBC tw' S ι e he c) (gBC tw' S ι e he c) (S.A j) ((ratDatBC tw' S ι e he c).A j) :=
  letI := ι.toAlgebra
  letI := algKsBC S ι
  haveI := towKsBC S ι
  KsIso.bc rows'.LL (S.A j)
end Fm
section Cast
def ringCast {A B : Type} [iA : CommRing A] [iB : CommRing B] (h : A = B) (hi : HEq iA iB) : A ≃+* B where
  toEquiv := Equiv.cast h
  map_mul' x y := by subst h; cases hi; rfl
  map_add' x y := by subst h; cases hi; rfl
theorem fracEquiv_ringCast_heq {A B : Type} [iA : CommRing A] [iB : CommRing B] (h : A = B) (hi : HEq iA iB)
    (x : FractionRing A) : HEq (fracEquiv (ringCast h hi) x) x := by
  subst h; cases hi
  exact heq_of_eq (DFunLike.congr_fun (IsFractionRing.ringEquivOfRingEquiv_refl (A := A) (K := FractionRing A)) x)
def mulCast {A B : Type} [iA : Mul A] [iB : Mul B] (h : A = B) (hi : HEq iA iB) : A ≃* B where
  toEquiv := Equiv.cast h
  map_mul' x y := by subst h; cases hi; rfl
def addCast {A B : Type} [iA : AddCommGroup A] [iB : AddCommGroup B] (h : A = B) (hi : HEq iA iB) : A ≃+ B where
  toEquiv := Equiv.cast h
  map_add' x y := by subst h; cases hi; rfl
theorem heq_ring {T T' : Type} {O : T → Type} {O' : T' → Type} {c : ∀ i, CommRing (O i)} {c' : ∀ i, CommRing (O' i)}
    (hT : T = T') (hO : HEq O O') (hc : HEq c c') {i : T} {i' : T'} (hi : HEq i i') : O i = O' i' ∧ HEq (c i) (c' i') := by
  subst hT; cases hO; cases hc; cases hi
  exact ⟨rfl, HEq.rfl⟩
theorem heq_fracMap {T T' : Type} {A O : T → Type} {A' O' : T' → Type} [a : ∀ i, CommRing (A i)] [a' : ∀ i, CommRing (A' i)]
    [c : ∀ i, CommRing (O i)] [c' : ∀ i, CommRing (O' i)] [∀ i, IsDomain (A i)] [∀ i, IsDomain (A' i)]
    [∀ i, IsDomain (O i)] [∀ i, IsDomain (O' i)] [g : ∀ i, Algebra (A i) (O i)] [g' : ∀ i, Algebra (A' i) (O' i)]
    (hT : T = T') (hA : HEq A A') (ha : HEq a a') (hO : HEq O O') (hc : HEq c c') (hg : HEq g g') {i : T} {i' : T'} (hi : HEq i i')
    (n : Function.Injective (algebraMap (A i) (O i))) (n' : Function.Injective (algebraMap (A' i') (O' i')))
    {x : FractionRing (A i)} {x' : FractionRing (A' i')} (hx : HEq x x') :
    HEq (IsFractionRing.map (K := FractionRing (A i)) (L := FractionRing (O i)) n x)
      (IsFractionRing.map (K := FractionRing (A' i')) (L := FractionRing (O' i')) n' x') := by
  subst hT; cases hA; cases ha; cases hO; cases hc; cases hg; cases hi; cases hx
  rfl
theorem heq_fam {T T' : Type} {K : T → Type} {K' : T' → Type} {k : ∀ i, CommRing (K i)} {k' : ∀ i, CommRing (K' i)}
    {M : T → ℕ → Bool → Type} {M' : T' → ℕ → Bool → Type} {a : ∀ i j b, AddCommGroup (M i j b)}
    {a' : ∀ i j b, AddCommGroup (M' i j b)} {m : ∀ i j b, Module (FractionRing (K i)) (M i j b)}
    {m' : ∀ i j b, Module (FractionRing (K' i)) (M' i j b)}
    (hT : T = T') (hK : HEq K K') (hk : HEq k k') (hM : HEq M M') (ha : HEq a a') (hm : HEq m m') {i : T} {i' : T'} (hi : HEq i i')
    (j : ℕ) (b : Bool) : M i j b = M' i' j b ∧ HEq (a i j b) (a' i' j b) ∧
      ∀ (c : FractionRing (K i)) (c' : FractionRing (K' i')) (x : M i j b) (x' : M' i' j b), HEq c c' → HEq x x' →
        HEq (c • x) (c' • x') := by
  subst hT; cases hK; cases hk; cases hM; cases ha; cases hm; cases hi
  exact ⟨rfl, HEq.rfl, fun _ _ _ _ h h' => by cases h; cases h'; rfl⟩
theorem heq_grp {R R' : Ranks} {H : Host R} {H' : Host R'} {P P' : Fin 2 → Type} (hR : R = R') (hH : HEq H H') (hP : P = P') :
    (∀ kv : (Σ k : Fin 2, P k), GL (Fin R.r) (ZMod (H.g kv.1))) = (∀ kv : (Σ k : Fin 2, P' k), GL (Fin R'.r) (ZMod (H'.g kv.1))) ∧
    HEq (inferInstance : Mul (∀ kv : (Σ k : Fin 2, P k), GL (Fin R.r) (ZMod (H.g kv.1))))
      (inferInstance : Mul (∀ kv : (Σ k : Fin 2, P' k), GL (Fin R'.r) (ZMod (H'.g kv.1)))) := by
  subst hR; cases hH; subst hP
  exact ⟨rfl, HEq.rfl⟩
end Cast
structure CopyTw (D D' : D7) (ι : D.what₂.LL →+* D'.what₂.LL) (e : ↥D'.LL0 ≃+* ↥D.LL0) : Prop
    extends GlobalTheory.TwistChoice.SameExport D D' where

  sp : HEq D.sp D'.sp

  Tau : D.what₂.Tau = D'.what₂.Tau

  eTau : HEq D.eTau D'.eTau

  hc : HEq D.hc D'.hc

  embLL : ∀ x, D'.what₂.embLL (ι x) = D.what₂.embLL x

  LL0 : ∀ x : ↥D'.LL0, ι (e x : D.what₂.LL) = (x : D'.what₂.LL)

  emb0 : ∀ i i', HEq i i' → ∀ x, HEq (D.ntw.emb0 i (e x)) (D'.ntw.emb0 i' x)

  emb0b : ∀ i i', HEq i i' → ∀ x, HEq (D.ntw.emb0b i (e x)) (D'.ntw.emb0b i' x)

  inW1 : ∀ i i', HEq i i' → (D.ntw.NonzeroIndexPlace i ↔ D'.ntw.NonzeroIndexPlace i')

  delta : HEq D.ntw.delta D'.ntw.delta

  B : HEq D.ntw.B D'.ntw.B
  acgB : HEq D.ntw.acgB D'.ntw.acgB
  modB : HEq D.ntw.modB D'.ntw.modB

  Theta : HEq D.ntw.Theta D'.ntw.Theta

  hk : HEq D.ntw.hk D'.ntw.hk

  Bsup : HEq D.nexp.Bsup D'.nexp.Bsup

  embB : HEq D.nexp.embB D'.nexp.embB

  thU : HEq D.nexp.thU D'.nexp.thU

  delU : HEq D.nexp.delU D'.nexp.delU
namespace CopyTw
theorem refl (D : D7) : CopyTw D D (RingHom.id _) (RingEquiv.refl _) where
  toSameExport := .refl D
  sp := HEq.rfl
  Tau := rfl
  eTau := HEq.rfl
  hc := HEq.rfl
  embLL _ := rfl
  LL0 _ := rfl
  emb0 _ _ h _ := by cases h; rfl
  emb0b _ _ h _ := by cases h; rfl
  inW1 _ _ h := by cases h; rfl
  delta := HEq.rfl
  B := HEq.rfl
  acgB := HEq.rfl
  modB := HEq.rfl
  Theta := HEq.rfl
  hk := HEq.rfl
  Bsup := HEq.rfl
  embB := HEq.rfl
  thU := HEq.rfl
  delU := HEq.rfl
variable {D D' : D7} {ι : D.what₂.LL →+* D'.what₂.LL} {e : ↥D'.LL0 ≃+* ↥D.LL0} (h : CopyTw D D' ι e)
include h
theorem Tw_eq : D.ntw.Tw = D'.ntw.Tw := eq_of_heq h.set.Tw
def grpEquiv : G0g D.nd ≃* G0g D'.nd :=
  mulCast (heq_grp h.gal.R h.gal.host (eq_of_heq h.gal.PlG)).1 (heq_grp h.gal.R h.gal.host (eq_of_heq h.gal.PlG)).2
variable {i : D.ntw.Tw} {i' : D'.ntw.Tw} (hi : HEq i i')
def oEquiv : D.ntw.O i ≃+* D'.ntw.O i' :=
  ringCast (heq_ring h.Tw_eq h.set.O h.set.crO hi).1 (heq_ring h.Tw_eq h.set.O h.set.crO hi).2
theorem frac_heq (x : FractionRing (D.ntw.O i)) : HEq (fracEquiv (h.oEquiv hi) x) x := fracEquiv_ringCast_heq _ _ x
include hi in

theorem sideEmb_heq (b : Bool) (x : ↥D'.LL0) : HEq (sideEmb D.ntw i b (e x)) (sideEmb D'.ntw i' b x) :=
  heq_fracMap h.Tw_eq h.set.O0 h.set.crO0 h.set.O h.set.crO h.set.algO hi (D.ntw.O_inj i) (D'.ntw.O_inj i')
    (by cases b; exacts [h.emb0b i i' hi x, h.emb0 i i' hi x])
theorem scal (b : Bool) : Scal ι e i i' b (h.oEquiv hi) :=
  ⟨h.LL0, fun x => eq_of_heq ((h.frac_heq hi _).trans (h.sideEmb_heq hi b x))⟩
def fmCast (j : ℕ) (b : Bool) : D.nexp.Fm i j b ≃+ D'.nexp.Fm i' j b :=
  addCast (heq_fam h.Tw_eq h.set.O h.set.crO h.frm.Fm h.frm.acgFm h.frm.modFmK hi j b).1
    (heq_fam h.Tw_eq h.set.O h.set.crO h.frm.Fm h.frm.acgFm h.frm.modFmK hi j b).2.1
theorem fmCast_heq (j : ℕ) (b : Bool) (x : D.nexp.Fm i j b) : HEq (h.fmCast hi j b x) x := cast_heq _ x
theorem fmCast_smul (j : ℕ) (b : Bool) (c : FractionRing (D.ntw.O i)) (x : D.nexp.Fm i j b) :
    h.fmCast hi j b (c • x) = fracEquiv (h.oEquiv hi) c • h.fmCast hi j b x :=
  eq_of_heq ((h.fmCast_heq hi j b _).trans ((heq_fam h.Tw_eq h.set.O h.set.crO h.frm.Fm h.frm.acgFm h.frm.modFmK hi j b).2.2
    _ _ _ _ (h.frac_heq hi c).symm (h.fmCast_heq hi j b x).symm))
def eFMove {S : NX.RatDat D.ntw} {S' : NX.RatDat D'.ntw} {eK : S.Ks ≃+* S'.Ks} {γ : S.G ≃* S'.G} {j : ℕ} {b : Bool}
    (q : KsIso ι eK γ (S.A j) (S'.A j)) (eF : D.nexp.Fm i j b ≃ₗ[FractionRing (D.ntw.O i)] NX.Fm S i j b) :
    D'.nexp.Fm i' j b ≃ₗ[FractionRing (D'.ntw.O i')] NX.Fm S' i' j b :=
  { (h.fmCast hi j b).symm.trans (eF.toAddEquiv.trans (fmOf (h.scal hi b) q)) with
    map_smul' := fun c x => by
      change fmOf (h.scal hi b) q (eF ((h.fmCast hi j b).symm (c • x))) =
        c • fmOf (h.scal hi b) q (eF ((h.fmCast hi j b).symm x))
      rw [symm_smul (h.fmCast_smul hi j b), map_smul, fmOf_smul, RingEquiv.apply_symm_apply] }
abbrev ratDat (S : NX.RatDat D.ntw) : NX.RatDat D'.ntw := ratDatBC D'.ntw S ι e h.LL0 h.grpEquiv
end CopyTw
section Move
variable {D D' : D7} {ι : D.what₂.LL →+* D'.what₂.LL} {e : ↥D'.LL0 ≃+* ↥D.LL0} (h : CopyTw D D' ι e) (S : NX.RatDat D.ntw)
  {i : D.ntw.Tw} {i' : D'.ntw.Tw} (hi : HEq i i') (j : ℕ) (b : Bool)
def fmMove : NX.Fm S i j b ≃+ NX.Fm (h.ratDat S) i' j b :=
  fmOf (h.scal hi b) (ksBC D'.ntw S ι e h.LL0 h.grpEquiv j)
end Move
section Models
variable {D D' : D7} {V : HSp D} {V' : HSp D'} {P : D.what₂.Tau → SPar} {P' : D'.what₂.Tau → SPar}
structure SameModel (M : Mult.DSModel V P) (M' : Mult.DSModel V' P') : Prop where
  H : HEq M.H M'.H
  nacg : HEq M.nacg M'.nacg
  ips : HEq M.ips M'.ips
  σ : HEq M.σ M'.σ
  lam : HEq M.lam M'.lam
  ε : HEq M.ε M'.ε
  fr : HEq M.fr M'.fr
theorem SameModel.refl (M : Mult.DSModel V P) : SameModel M M := ⟨.rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩
def SameVec {M : Mult.DSModel V P} {M' : Mult.DSModel V' P'} (v : M.Vec) (v' : M'.Vec) : Prop :=
  ∀ τ τ', HEq τ τ' → HEq (v τ : M.H τ) (v' τ' : M'.H τ')
theorem SameVec.refl {M : Mult.DSModel V P} (v : M.Vec) : SameVec v v := fun _ _ h => by cases h; rfl
theorem SameVec.eq {M : Mult.DSModel V P} {v v' : M.Vec} (h : SameVec v v') : v = v' :=
  funext fun τ => Subtype.ext (eq_of_heq (h τ τ HEq.rfl))
def SameMap {M : Mult.DSModel V P} {M' : Mult.DSModel V' P'} (T : Mult.MMap M) (T' : Mult.MMap M') : Prop :=
  ∀ v v', SameVec v v' → ∀ g g', HEq g g' → T v g = T' v' g'
theorem SameMap.refl {M : Mult.DSModel V P} (T : Mult.MMap M) : SameMap T T := fun _ _ h _ _ h' => by
  cases h'; rw [h.eq]
theorem SameMap.eq {M : Mult.DSModel V P} {T T' : Mult.MMap M} (h : SameMap T T') : T = T' :=
  MultilinearMap.ext fun v => funext fun g => h v v (.refl v) g g HEq.rfl
end Models
variable {D D' : D7}
abbrev model (X : RealSide D) (j : Fin D.R.m) := X.R.MW j (sg0 D X.A3.A)
def evidence (X : RealSide D) (j : Fin D.R.m) (x : Fin (X.R.nW j) → D.what₂.LL) : Mult.MMap (model X j) :=
  (X.R.HW j (sg0 D X.A3.A)).e ((X.R.FW j).j (sg0 D X.A3.A) x)
def IsCoef (X : RealSide D)
    (c0L : ∀ j : Fin D.R.m, VV D.what₂.LL (FWT.lamV D j) →ₛₗ[D.what₂.embLL] (X.R.cV j).W) : Prop :=
  ∃ gramR c0R, Bridge.FamTie X.R.B X.R.pl (X.R.Sb : Set (Pl D.host.E)) X.R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ)
    (fun j τ => Bridge.lamLdef (Vc D j).rank ((j : ℕ) + 1) τ) gramR c0R c0L
theorem exists_isCoef (X : RealSide D) : ∃ c0L, IsCoef X c0L :=
  let ⟨g, c, c0L, h⟩ := X.char.fam.tie
  ⟨c0L, g, c, h⟩
structure RealMove (X : RealSide D) (X' : RealSide D') (ι : D.what₂.LL →+* D'.what₂.LL) : Type where

  eK : X.core.Q.c.F ≃+* X'.core.Q.c.F

  γ : X.Γ ≃* X'.Γ

  forms : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → KsIso ι eK γ (X.R.FW j) (X'.R.FW j')

  Pg : HEq X.R.Pg X'.R.Pg

  eG : ∀ g, HEq (X.R.eG g) (X'.R.eG (γ g))

  cG : HEq X.cG X'.cG

  P0 : ∀ g, g ∈ X.F.P0 ↔ γ g ∈ X'.F.P0

  ψ0 : ∀ (g : X.F.P0) (g' : X'.F.P0), γ g = g' → (X'.F.ψ0 g' : D'.what₂.LL) = ι (X.F.ψ0 g : D.what₂.LL)

  ψ : HEq X.R.ψ X'.R.ψ

  θ : HEq X.R.θ X'.R.θ

  eta : HEq X.R.eta X'.R.eta

  mu0 : ∀ (j : Fin D.R.m), HEq (X.R.mu0 ((j : ℕ) + 1)) (X'.R.mu0 ((j : ℕ) + 1))

  Cmu0 : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.C.mu0 j) (X'.R.C.mu0 j')

  delAt : ∀ l, HEq (X.R.C.delAt l) (X'.R.C.delAt l)

  Q : ∀ i' t' P', P' ∈ X'.R.Q t' → P' ∈ D'.ntw.pD i' → ∃ t, ∃ P ∈ X.R.Q t, HEq P P'

  ΛV : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.ΛV j) (X'.R.ΛV j')
  ΛW : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.ΛW j) (X'.R.ΛW j')
  βV : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.βV j) (X'.R.βV j')
  βW : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.βW j) (X'.R.βW j')

  BV : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.BV j) (X'.R.BV j')

  vacP : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → HEq (X.R.vacP j) (X'.R.vacP j')

  MW : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' → SameModel (model X j) (model X' j')

  v₀ : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' →
    SameVec (X.geo.v₀ j (sg0 D X.A3.A)) (X'.geo.v₀ j' (sg0 D' X'.A3.A))

  read : ∀ (j : Fin D.R.m) (j' : Fin D'.R.m) (h : (j : ℕ) = j') (x : (X.R.FW j).WK),
    SameMap (evidence X j x) (evidence X' j' ((forms j j' h).φ x))

  io : ∃ c0L c0L', IsCoef X c0L ∧ IsCoef X' c0L' ∧ ∀ (j : Fin D.R.m) (j' : Fin D'.R.m), (j : ℕ) = j' →
    ∀ (u : ∀ τ, lowT (model X j) τ) (u' : ∀ τ, lowT (model X' j') τ), SameVec (M := model X j) (M' := model X' j') (fun τ => u τ) (fun τ => u' τ) →
    ∀ (F : VV D.what₂.LL (FWT.lamV D j)) (F' : VV D'.what₂.LL (FWT.lamV D' j')),
      HEq (MvPolynomial.map ι (F : Formalism.L2.DIV.Pol D.what₂.LL D.what₂.Tau (Vc D j).rank))
        (F' : Formalism.L2.DIV.Pol D'.what₂.LL D'.what₂.Tau (Vc D' j').rank) →
      HEq (X.R.ioP j (PiTensorProduct.tprod ℂ u) (c0L j F)) (X'.R.ioP j' (PiTensorProduct.tprod ℂ u') (c0L' j' F'))
def TupExt (X : RealSide D) (X' : RealSide D') : Prop :=
  ∀ t : X.T, ∃ t' : X'.T, HEq (X.R.xi t) (X'.R.xi t') ∧ HEq (X.R.Q t) (X'.R.Q t')
theorem TupExt.refl (X : RealSide D) : TupExt X X := fun t => ⟨t, HEq.rfl, HEq.rfl⟩
namespace RealMove
def refl (X : RealSide D) : RealMove X X (RingHom.id _) where
  eK := RingEquiv.refl _
  γ := MulEquiv.refl _
  forms j j' h := Fin.ext h ▸ KsIso.refl (X.R.FW j)
  Pg := HEq.rfl
  eG _ := HEq.rfl
  cG := HEq.rfl
  P0 _ := Iff.rfl
  ψ0 g g' h := by cases Subtype.ext (a1 := g) (a2 := g') h; rfl
  ψ := HEq.rfl
  θ := HEq.rfl
  eta := HEq.rfl
  mu0 _ := HEq.rfl
  Cmu0 _ _ h := by cases Fin.ext h; rfl
  delAt _ := HEq.rfl
  Q _ t P h _ := ⟨t, P, h, HEq.rfl⟩
  ΛV _ _ h := by cases Fin.ext h; rfl
  ΛW _ _ h := by cases Fin.ext h; rfl
  βV _ _ h := by cases Fin.ext h; rfl
  βW _ _ h := by cases Fin.ext h; rfl
  BV _ _ h := by cases Fin.ext h; rfl
  vacP _ _ h := by cases Fin.ext h; rfl
  MW _ _ h := by cases Fin.ext h; exact .refl _
  v₀ _ _ h := by cases Fin.ext h; exact .refl _
  read _ _ h _ := by cases Fin.ext h; exact .refl _
  io := by
    obtain ⟨c, hc⟩ := exists_isCoef X
    refine ⟨c, c, hc, hc, fun j j' h u u' hu F F' hF => ?_⟩
    cases Fin.ext h
    obtain rfl : u = u' := funext fun τ => Subtype.ext (congrFun hu.eq τ)
    obtain rfl : F = F' := Subtype.ext ((MvPolynomial.map_id _).symm.trans (eq_of_heq hF))
    rfl
variable {X : RealSide D} {X' : RealSide D'} {ι : D.what₂.LL →+* D'.what₂.LL} (m : RealMove X X' ι)
include m
variable {e : ↥D'.LL0 ≃+* ↥D.LL0} (h : CopyTw D D' ι e)
include h
def ksOf {S : NX.RatDat D.ntw} (YS : NX.NExpRealS X.R X.cG S) (j : Fin D.R.m) :
    KsIso ι ((YS.fi j).eK.trans m.eK) ((YS.fi j).eG.trans m.γ) (S.A ((j : ℕ) + 1)) (X'.R.FW (NX.idxOf D' ((j : ℕ) + 1))) :=
  ((KsIso.ofFormsIso (YS.fi j)).trans (m.forms j (NX.idxOf D' ((j : ℕ) + 1)) (by
    have h1 := j.2
    have h2 : D.R.m = D'.R.m := by rw [h.gal.R]
    change (j : ℕ) = min ((j : ℕ) + 1 - 1) (D'.R.m - 1)
    omega))).copy (fun _ => rfl) (fun _ => rfl) fun _ => rfl
def eFOf {S : NX.RatDat D.ntw} (YS : NX.NExpRealS X.R X.cG S) (kKs' : X'.core.Q.c.F →+* ↥D'.LL0) (hk') {i : D.ntw.Tw}
    {i' : D'.ntw.Tw} (hi : HEq i i') (j : Fin D.R.m) (b : Bool) :
    D'.nexp.Fm i' ((j : ℕ) + 1) b ≃ₗ[FractionRing (D'.ntw.O i')] NX.Fm (NX.ratDatR X'.R X'.cG kKs' hk') i' ((j : ℕ) + 1) b :=
  h.eFMove hi (S' := NX.ratDatR X'.R X'.cG kKs' hk') (m.ksOf h YS j) (YS.eF i _ b (Nat.le_add_left _ _) j.2)
def kKsOf {S : NX.RatDat D.ntw} (YS : NX.NExpRealS X.R X.cG S) (j : Fin D.R.m) : X'.core.Q.c.F →+* ↥D'.LL0 :=
  e.symm.toRingHom.comp (S.kKs.comp ((YS.fi j).eK.trans m.eK).symm.toRingHom)
end RealMove
example (σ : CyclotomicField 4 ℚ →+* ℂ) :
    (show ℂ from (NX.BC.bc (CyclotomicField 4 ℚ) NX.BC.testA).j σ
      ((KsIso.bc (CyclotomicField 4 ℚ) NX.BC.testA).φ ⟨1, trivial⟩ : NX.BC.BCW ℚ ℚ (CyclotomicField 4 ℚ) ℚ)) = 1 :=
  (KsIso.bc_j (CyclotomicField 4 ℚ) NX.BC.testA σ ⟨1, trivial⟩).trans (map_one (σ.comp (algebraMap ℚ _)))
example (D : D7) (g : G0g D.nd) (i : D.ntw.Tw) (x : D.ntw.O i) :
    (CopyTw.refl D).grpEquiv g = g ∧ (CopyTw.refl D).oEquiv (i' := i) HEq.rfl x = x := ⟨rfl, rfl⟩
example (D : D7) (ι : D.what₂.LL →+* D.what₂.LL) (e : ↥D.LL0 ≃+* ↥D.LL0) (h : CopyTw D D ι e) : ι = RingHom.id _ :=
  RingHom.ext fun x => D.what₂.embLL.injective (h.embLL x)
example (X : RealSide D) (j : Fin D.R.m) (x : (X.R.FW j).WK) : ((RealMove.refl X).forms j j rfl).φ x = x := rfl
end GlobalTheory.TwInputs.Move
end


