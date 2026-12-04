-- Prove2me | Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
-- name    : Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:33:41.984192+00:00
-- url     : https://prove2.me/theorems/7c9c6ded-f480-54d5-bc60-9f99449daa6e
-- title:
--   Arch At Empty Of Rho Zero
-- statement:
--   Definitions and structural lemmas for Arch At Empty Of Rho Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ArchAtEmptyOfRhoZero.lean

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_3f.hex_bb.Thm_Formalism_L2_Pj_evalAt_one
import Theorems.hex_e8.hex_c4.Thm_Formalism_L2_Pj_incG_apply
import Theorems.hex_ca.hex_18.Thm_Formalism_L2_Pj_rdU_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_a0.hex_8b.Thm_GlobalTheory_ReadingIndependence_jInjRd_of_laws
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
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
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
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
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_db.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_rdU_apply_dom
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
namespace GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
section Record
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j)
def rdRing : T.R j →+* (DomPt T j → ℂ) where
  toFun f y := rdU (T.U j T.σ₀) f y.1 y.2.1
  map_zero' := by funext y; rw [map_zero]; rfl
  map_add' f g := by funext y; rw [map_add]; rfl
  map_mul' f g := by funext y; rw [rdU_mul]; rfl
  map_one' := by
    funext y
    rw [ReciprocityTheory.ChartRestriction.G.PullbackSections.rdU_apply_dom]
    exact congrArg (toC (σ := T.σ₀)) (evalAt_one _ _ ((T.U j T.σ₀).un y.1 y.2) (h.unTest j hj T.σ₀ T.good_σ₀ y.1 y.2))
def evG : AddMonoidAlgebra (T.R j) (Deg D j) →+* (DomPt T j → ℂ) :=
  AddMonoidAlgebra.liftNCRingHom (rdRing h j hj) 1 (fun _ _ => Commute.all _ _)
theorem evG_single (m : Deg D j) (f : T.R j) : evG h j hj (AddMonoidAlgebra.single m f) = rdRing h j hj f := by
  simp [evG, AddMonoidAlgebra.liftNCRingHom]
theorem evG_smul (a : T.Q.c.F) (F : AddMonoidAlgebra (T.R j) (Deg D j)) :
    evG h j hj (a • F) = T.σ₀ a • evG h j hj F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F G hF hG => rw [smul_add, map_add, map_add, hF, hG, smul_add]
  | single m f =>
    rw [AddMonoidAlgebra.smul_single, evG_single, evG_single]
    funext y
    change rdU (T.U j T.σ₀) (a • f) y.1 y.2.1 = _
    rw [map_smulₛₗ]; rfl
set_option synthInstance.maxHeartbeats 200000 in
theorem evG_indep (u : WeightFamilies.Wt D j) (m : ℕ) (F : Fin m → (recB h.toLawsCore).Cusp j u) (hF : LinearIndependent (recB h.toLawsCore).KO F) :
    LinearIndependent ℂ fun i => evG h j hj (incG deg (cutR T.C j) u (F i)) := by
  have hJ := GlobalTheory.ReadingIndependence.jInjRd_of_laws T h.toLawsCore.toLawsM hj (wtA u) u.n m
    (fun i => Submodule.inclusion (cutR_le T.C j u) (F i))
    (hF.map' (Submodule.inclusion (cutR_le T.C j u)) (Submodule.ker_inclusion _ _ _))
  rw [Fintype.linearIndependent_iff] at hJ ⊢
  intro g hg
  refine hJ g ?_
  funext k x
  by_cases hx : x ∈ ((T.U j T.σ₀).X k).dom
  · have := congrFun hg ⟨k, x, hx⟩
    simp only [incG_apply, evG_single, Finset.sum_apply, Pi.smul_apply] at this ⊢
    exact this
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : rdC (T.U j) T.σ₀ (wtA u) u.n (Submodule.inclusion (cutR_le T.C j u) (F i)) k x = 0 := dif_neg hx
    rw [this, smul_zero]
def rdgU (n : SecNorm (recB h.toLawsCore)) : Rdg (recPlusN h j hj n) where
  Y := DomPt T j
  σ := T.σ₀
  ev := evG h j hj
  ev_smul := evG_smul h j hj
  indep := evG_indep h j hj
end Record
theorem li_congr {ι M : Type} [AddCommGroup M] [Module ℂ M] {v v' : ι → M} (h : LinearIndependent ℂ v)
    (e : ∀ i, v i = v' i) : LinearIndependent ℂ v' := by
  rw [← show v = v' from funext e]; exact h
section Poly
open MvPolynomial
variable {n : ℕ}
def ex (a : ℕ) (α : Fin n → ℕ) : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.cons a α)
@[simp] theorem ex_zero (a : ℕ) (α : Fin n → ℕ) : ex a α 0 = a := rfl
@[simp] theorem ex_succ (a : ℕ) (α : Fin n → ℕ) (i : Fin n) : ex a α i.succ = α i := rfl
def tl (β : Fin (n + 1) →₀ ℕ) : ℕ := ∑ i : Fin n, β i.succ
def supp (q : (Fin (n + 1) →₀ ℕ) → Prop) : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) where
  carrier := {p | ∀ β, ¬ q β → coeff β p = 0}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun hp hq β hβ => by simp [hp β hβ, hq β hβ]
  smul_mem' := fun c p hp β hβ => by simp [hp β hβ]
end Poly
section Proj
open MvPolynomial
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} (R : Rdg X)
  (φ : MvPolynomial (Fin (WeightFamilies.dimY D j + 1)) ℂ →ₐ[ℂ] (R.Y → ℂ))
  (hsp : ∀ u : WeightFamilies.Wt D j, R.sp u Set.univ = (homogeneousSubmodule _ ℂ (u.n / 2)).map φ.toLinearMap)
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (t : Idx D j N → ℂ)
  (hs : ∀ i, R.s w t i = φ (MvPolynomial.X i))
end Proj
section Examples₂
open MvPolynomial
variable {D : D7} (B₀ : WeightFamilies.Prov D)
def hC (j : ℕ) (w : WeightFamilies.Wt D j) : Submodule B₀.KO (MvPolynomial (Fin (WeightFamilies.dimY D j + 1)) B₀.KO) :=
  homogeneousSubmodule _ _ (w.n / 2)
def hN (j : ℕ) (w : WeightFamilies.Wt D j) (σ : B₀.KO →+* ℂ) (f : MvPolynomial (Fin (WeightFamilies.dimY D j + 1)) B₀.KO) : ℝ :=
  ∑ m ∈ Finset.finsuppAntidiag Finset.univ (w.n / 2), ‖σ (coeff m f)‖
theorem hN_norm (j : ℕ) (_ : InR D j) (w : WeightFamilies.Wt D j) (σ : B₀.KO →+* ℂ) : IsNormOn (hC B₀ j w) σ (hN B₀ j w σ) where
  nonneg f _ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  defin f hf h0 := by
    ext m
    by_cases hm : m.degree = w.n / 2
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).1 h0 m
        (by rw [Finset.mem_finsuppAntidiag]; exact ⟨by rw [← hm, Finsupp.degree_eq_sum], Finset.subset_univ _⟩)
      simpa using this
    · exact IsHomogeneous.coeff_eq_zero hf hm
  smul a f _ := by simp [hN, Finset.mul_sum]
  add f _ g _ := by
    rw [hN, hN, hN, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ => by rw [coeff_add, map_add]; exact norm_add_le _ _
theorem hC_fd (j : ℕ) (_ : InR D j) (w : WeightFamilies.Wt D j) : FiniteDimensional B₀.KO (hC B₀ j w) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ _)
abbrev exampleB : WeightFamilies.Prov D :=
  mkB B₀.eO (hC B₀) (hC_fd B₀) (fun _ _ => ∅) (fun _ _ _ h => h.elim) (hN B₀) (hN B₀) (hN_norm B₀) (hN_norm B₀)
    (fun _ _ _ _ _ _ => le_rfl) (fun _ => Empty) (fun _ c => c.elim) (fun _ c => c.elim) (fun _ _ _ _ => PUnit)
    (fun _ _ _ _ => 0)
variable {B₀} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X₀ : PJ D B₀ P j) (hj : InR D j)
def toyX : PJ D (exampleB B₀) P j :=
  mkX B₀.eO (hC B₀) (hC_fd B₀) (fun _ _ => ∅) (fun _ _ _ h => h.elim) (hN B₀) (hN B₀) (hN_norm B₀) (hN_norm B₀)
    (fun _ _ _ _ _ _ => le_rfl) (fun _ => Empty) (fun _ c => c.elim) (fun _ c => c.elim) (fun _ _ _ _ => PUnit)
    (fun _ _ _ _ => 0) P j hj
    (fun w w' f hf g hg => by
      have h : (wadd w w').n / 2 = w.n / 2 + w'.n / 2 := by
        obtain ⟨a, ha⟩ := w.n_even
        obtain ⟨b, hb⟩ := w'.n_even
        change (w.n + w'.n) / 2 = _
        omega
      rw [hC, h]; exact IsHomogeneous.mul hf hg)
    X₀.dat X₀.dat_rk X₀.dat_jj (fun _ => Empty) (fun _ y => y.elim) (fun _ y => y.elim) (fun _ y => y.elim)
    (fun _ _ _ => ⟨fun _ _ y => y.elim, fun _ _ _ h => h.elim⟩) (fun _ => ∅) (fun _ => ∅)
def fn (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ((Fin n → ℂ) → ℂ) := aeval fun i y => y i
theorem fn_apply {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) : fn n p y = eval y p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [fn]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, Pi.mul_apply, hp]; simp [fn]
theorem fn_inj (n : ℕ) : Function.Injective (fn n) := fun p q h =>
  MvPolynomial.funext fun y => by rw [← fn_apply, ← fn_apply, h]
variable {K : Type} [Field K] (σ : K →+* ℂ)
def evP (n : ℕ) (M : Type) [AddCommMonoid M] : AddMonoidAlgebra (MvPolynomial (Fin n) K) M →+* ((Fin n → ℂ) → ℂ) :=
  AddMonoidAlgebra.liftNCRingHom ((fn n).toRingHom.comp (MvPolynomial.map σ)) 1 (fun _ _ => Commute.all _ _)
theorem evalEmbedding_single {n : ℕ} {M : Type} [AddCommMonoid M] (m : M) (f : MvPolynomial (Fin n) K) :
    evP σ n M (AddMonoidAlgebra.single m f) = fn n (MvPolynomial.map σ f) := by
  simp [evP, AddMonoidAlgebra.liftNCRingHom]
theorem evalEmbedding_smul {n : ℕ} {M : Type} [AddCommMonoid M] (a : K) (F : AddMonoidAlgebra (MvPolynomial (Fin n) K) M) :
    evP σ n M (a • F) = σ a • evP σ n M F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F G hF hG => rw [smul_add, map_add, map_add, hF, hG, smul_add]
  | single m f =>
    rw [AddMonoidAlgebra.smul_single, evalEmbedding_single, evalEmbedding_single, ← map_smul, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
theorem map_indep {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) K) (hF : LinearIndependent K F) :
    LinearIndependent ℂ fun i => MvPolynomial.map σ (F i) := by
  letI : Algebra K ℂ := σ.toAlgebra
  have h1 := (Module.Flat.linearIndependent_one_tmul (S := ℂ) hF).map'
    (algebraTensorAlgEquiv K ℂ (σ := Fin n)).toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  refine li_congr h1 fun i => ?_
  simp
  rfl
def exampleEvaluation (σ : B₀.KO →+* ℂ) : Rdg (toyX X₀ hj) where
  Y := Fin (WeightFamilies.dimY D j + 1) → ℂ
  σ := σ
  ev := evP σ _ (Deg D j)
  ev_smul := evalEmbedding_smul σ
  indep u m F hF := by
    have h1 := (map_indep σ _ (hF.map' (cutR (hC B₀) j u).subtype (Submodule.ker_subtype _))).map'
      (fn _).toLinearMap (LinearMap.ker_eq_bot.2 (fn_inj _))
    exact li_congr h1 fun i => (evalEmbedding_single σ (deg u) (F i).1).symm
def toyW (k : Fin (WeightFamilies.dimY D j + 1)) : (exampleB B₀).Cusp j (wscalar D j 2 even_two) :=
  ⟨MvPolynomial.X k, by rw [cutR_eq _ hj]; rw [hC, show (wscalar D j 2 even_two).n / 2 = 1 from Nat.div_self two_pos]; exact isHomogeneous_X B₀.KO k⟩
end Examples₂
section Lines
open ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up MvPolynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {K : Type} [Field K]
end Lines
end GlobalTheory.Shares.Model


