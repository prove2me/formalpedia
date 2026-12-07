-- Prove2me | solution 1 for GlobalTheory.SymChart.exists_isBundleIso_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:41:18.732109+00:00
-- url     : https://prove2.me/submissions/f3899fc3-08b7-48e9-bfdc-fe7ea7fd7e6d

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineBundlePeriodFraming
import Theorems.hex_ae.hex_35.Thm_GlobalTheory_SymChart_ex_neg
import Theorems.hex_5b.hex_2b.Thm_GlobalTheory_SymChart_liftPt_fac
import Theorems.hex_62.hex_18.Thm_GlobalTheory_SymChart_ev_gen_rel
import Theorems.hex_aa.hex_17.Thm_GlobalTheory_SymChart_ev_gen_ne_zero
import Theorems.hex_64.hex_59.Thm_GlobalTheory_SymChart_mem_linComb_of_mem
import Theorems.hex_6d.hex_42.Thm_GlobalTheory_SymChart_evLift_of_mem
import Theorems.hex_4d.hex_e7.Thm_GlobalTheory_SymChart_differentiableAt_evLift
import Theorems.hex_76.hex_31.Thm_GlobalTheory_SymChart_mulN_neg_one
import Theorems.hex_a0.hex_0b.Thm_GlobalTheory_SymChart_per_neg
import Theorems.hex_0d.hex_33.Thm_GlobalTheory_SymChart_mem_O
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_49.hex_81.Thm_GlobalTheory_FlagBundle_Par_mul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_f8.hex_50.Thm_GlobalTheory_ProjVar_CxExt_lift_of
import Theorems.hex_a9.hex_97.Thm_GlobalTheory_ProjVar_CxExt_map_of
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_0a.hex_a3.Thm_GlobalTheory_TorsionForm_IsPeriodChart_isUnifChart
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_00.hex_09.Thm_GlobalTheory_Vert_VertDiv_cls_add
import Theorems.hex_ce.hex_95.Thm_GlobalTheory_Vert_VertDiv_cls_const
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_Vert_VertDiv_cls_neg
import Theorems.hex_61.hex_8c.Thm_GlobalTheory_Vert_VertDiv_cls_ofEff
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_Vert_VertDiv_cls_pull
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_Vert_VertDiv_cls_zero
import Theorems.hex_fd.hex_73.Thm_GlobalTheory_Vert_VertDiv_vCls_cls
import Theorems.hex_1d.hex_60.Thm_GlobalTheory_Vert_firstChernPic_class
import Theorems.hex_b6.hex_22.Thm_GlobalTheory_Vert_smallPicEquiv_smallCls
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_4f.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n4
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.ProjVar.CxExt.lift_of
attribute [local simp] GlobalTheory.ProjVar.CxExt.map_of
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_add
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_const
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_neg
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_ofEff
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_pull
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_zero
attribute [local simp] GlobalTheory.Vert.VertDiv.vCls_cls
attribute [local simp] GlobalTheory.Vert.firstChernPic_class
attribute [local simp] GlobalTheory.Vert.smallPicEquiv_smallCls
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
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
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SymChart
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (transl per IsBundleIso mulPullFactor)
open MonObj
variable {k : Type} [CommRing k] {S : Scheme.{0}} {p : S ⟶ Sp k} {σ : k →+* ℂ} {A : Over S}
  [GrpObj A] {g : ℕ} {h : VMetric p (omega A) g} {c : AlgChart p σ 1}
  {τ : V 1 → Matrix (Fin g) (Fin g) ℂ} {ex : Pt (V 1) g → CxPts (A.hom ≫ p) σ}
namespace GlobalTheory.SymChart
theorem _root_.solution (H : IsPeriodChart h c τ ex) (L : HermLB (A.hom ≫ p))
    {j : Fl g → Pt (V 1) g → ℂ} {m : Pt (V 1) g → ℝ} (hF : IsFramed L c.e.target τ ex j m)
    (U : S.Opens)
    (t : LB.Gen (symLB A U L.B)) (ht : t.IsGen) :
    ∃ φ, IsBundleIso (c.e.target ∩ c.e.symm ⁻¹' ptsIn p σ U) τ (stdLat g)
      (mulPullFactor (-1) j) j φ := by
  obtain ⟨fr, hfr⟩ := hF
  set B' := c.e.target ∩ c.e.symm ⁻¹' ptsIn p σ U with hB'
  have hLB := L.isLB
  let tv (jj : Fin 2 → L.B.ι) (y : CxPts (A.hom ≫ p) σ) : ℂ := evLift (A.hom ⁻¹ᵁ U) ((symLB A U L.B).U jj) (t.s jj).val y
  let a0 (P : Pt (V 1) g) : L.B.ι := pick hLB (ex P)
  let b0 (P : Pt (V 1) g) : L.B.ι := pick hLB (ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P))
  let F (P : Pt (V 1) g) : ℂ :=
    fr (b0 P) (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) / (tv ![b0 P, a0 P] (ex P) * fr (a0 P) P)
  have hcov : ∀ P ∈ cov B' g, P ∈ cov c.e.target g := fun P hP => ⟨hP.1.1, trivial⟩
  have hcovN : ∀ P ∈ cov B' g, IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P ∈ cov B' g := fun P hP => ⟨hP.1, trivial⟩
  have hinv : ∀ P ∈ cov B' g, (ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P)).1 = (ex P).1 ≫ (ι[A]).left := by
    intro P hP
    rw [mulN_neg_one]
    exact ex_neg H hP.1.1 P.2

  have hmem : ∀ P (hP : P ∈ cov B' g) (a b : L.B.ι), ex P ∈ ptsIn _ σ (L.B.U a) →
      ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) ∈ ptsIn _ σ (L.B.U b) →
      liftPt (A.hom ⁻¹ᵁ U) (ex P) (mem_O H hP) ∈ ptsIn ((A.hom ⁻¹ᵁ U).ι ≫ A.hom ≫ p) σ ((symLB A U L.B).U ![b, a]) := by
    intro P hP a b ha hb
    refine mem_linComb_of_mem (m := ![ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P), ex P]) ?_ _ ?_
    · intro i
      fin_cases i
      · change (ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P)).1 = _ ≫ (A.hom ⁻¹ᵁ U).ι ≫ _
        rw [← Category.assoc, liftPt_fac, hinv P hP]
      · change (ex P).1 = _ ≫ (A.hom ⁻¹ᵁ U).ι
        rw [liftPt_fac]
    · intro i
      fin_cases i
      · exact hb
      · exact ha

  have hm : ∀ P (hP : P ∈ cov B' g) (i : Fin 2),
      (![ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P), ex P] i).1 = (liftPt (A.hom ⁻¹ᵁ U) (ex P) (mem_O H hP)).1 ≫ ![(A.hom ⁻¹ᵁ U).ι ≫ (ι[A]).left, (A.hom ⁻¹ᵁ U).ι] i := by
    intro P hP i
    fin_cases i
    · change (ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P)).1 = _ ≫ (A.hom ⁻¹ᵁ U).ι ≫ _
      rw [← Category.assoc, liftPt_fac, hinv P hP]
    · change (ex P).1 = _ ≫ (A.hom ⁻¹ᵁ U).ι
      rw [liftPt_fac]
  have hgv : ∀ P (hP : P ∈ cov B' g) (a b a' b' : L.B.ι), ex P ∈ ptsIn _ σ (L.B.U a) →
      ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) ∈ ptsIn _ σ (L.B.U b) → ex P ∈ ptsIn _ σ (L.B.U a') →
      ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) ∈ ptsIn _ σ (L.B.U b') →
      tv ![b', a'] (ex P) = gv _ σ L.B b' b (ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P)) *
        (gv _ σ L.B a' a (ex P))⁻¹ * tv ![b, a] (ex P) := by
    intro P hP a b a' b' ha hb ha' hb'
    simp only [tv]
    rw [evLift_of_mem _ _ _ (mem_O H hP), evLift_of_mem _ _ _ (mem_O H hP),
      ev_gen_rel ht (hmem P hP a' b' ha' hb') (hmem P hP a b ha hb),
      gv_linComb (hm P hP) (hmem P hP a' b' ha' hb') (hmem P hP a b ha hb)]
    simp [Fin.prod_univ_two]
  have htv0 : ∀ P (hP : P ∈ cov B' g) (a b : L.B.ι), ex P ∈ ptsIn _ σ (L.B.U a) →
      ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) ∈ ptsIn _ σ (L.B.U b) → tv ![b, a] (ex P) ≠ 0 := by
    intro P hP a b ha hb
    simp only [tv]
    rw [evLift_of_mem _ _ _ (mem_O H hP)]
    exact ev_gen_ne_zero t (hmem P hP a b ha hb)
  have LF : ∀ P (hP : P ∈ cov B' g) (a b : L.B.ι), ex P ∈ ptsIn _ σ (L.B.U a) →
      ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) ∈ ptsIn _ σ (L.B.U b) →
      F P = fr b (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) / (tv ![b, a] (ex P) * fr a P) := by
    intro P hP a b ha hb
    have ha0 := mem_pick hLB (ex P)
    have hb0 := mem_pick hLB (ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P))
    have e1 : fr (a0 P) P = gv _ σ L.B (a0 P) a (ex P) * fr a P :=
      ((hfr (a0 P)).2 P (hcov P hP) ha0).2.1 a ha
    have e2 : fr (b0 P) (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) = gv _ σ L.B (b0 P) b (ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P)) * fr b (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) :=
      ((hfr (b0 P)).2 _ (hcov _ (hcovN P hP)) hb0).2.1 b hb
    have e3 := hgv P hP a b (a0 P) (b0 P) ha hb ha0 hb0
    have n1 := gv_ne_zero ha0 ha
    have n2 := gv_ne_zero hb0 hb
    have n3 := htv0 P hP a b ha hb
    have n4 := ((hfr a).2 P (hcov P hP) ha).1
    simp only [F]
    rw [e1, e2, e3]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero n2 (inv_ne_zero n1)) n3) (mul_ne_zero n1 n4)) (mul_ne_zero n3 n4)]
    field_simp
    ring

  have hmeq : (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) : Pt (V 1) g → Pt (V 1) g) = fun Q => (Q.1, -Q.2) := funext mulN_neg_one
  have hmd : Differentiable ℂ (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) : Pt (V 1) g → Pt (V 1) g) := by
    rw [hmeq]; exact differentiable_fst.prodMk differentiable_snd.neg
  have hopen : ∀ i, IsOpen (cov c.e.target g ∩ ex ⁻¹' ptsIn _ σ (L.B.U i)) := fun i =>
    (H.2.1 (L.B.U i) 0).1
  have hN : IsOpen (cov B' g) := (c.e.isOpen_inter_preimage_symm (isOpen_ptsIn U)).prod isOpen_univ
  refine ⟨F, ?_, ?_, ?_⟩
  · intro P hP
    refine DifferentiableAt.differentiableWithinAt ?_
    have ha : ex P ∈ ptsIn _ σ (L.B.U (a0 P)) := mem_pick hLB _
    have hb : ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) ∈ ptsIn _ σ (L.B.U (b0 P)) := mem_pick hLB _
    have hNb : IsOpen (cov B' g ∩ (cov c.e.target g ∩ ex ⁻¹' ptsIn _ σ (L.B.U (a0 P))) ∩
        IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) ⁻¹' (cov c.e.target g ∩ ex ⁻¹' ptsIn _ σ (L.B.U (b0 P)))) :=
      (hN.inter (hopen _)).inter ((hopen _).preimage hmd.continuous)
    have hPN : P ∈ cov B' g ∩ (cov c.e.target g ∩ ex ⁻¹' ptsIn _ σ (L.B.U (a0 P))) ∩
        IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) ⁻¹' (cov c.e.target g ∩ ex ⁻¹' ptsIn _ σ (L.B.U (b0 P))) :=
      ⟨⟨hP, hcov P hP, ha⟩, hcov _ (hcovN P hP), hb⟩
    have heq : F =ᶠ[𝓝 P] fun Q => fr (b0 P) (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) Q) /
        (tv ![b0 P, a0 P] (ex Q) * fr (a0 P) Q) := by
      filter_upwards [hNb.mem_nhds hPN] with Q hQ
      exact LF Q hQ.1.1 _ _ hQ.1.2.2 hQ.2.2
    have d1 : DifferentiableAt ℂ (fun Q => fr (b0 P) (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) Q)) P :=
      ((hfr (b0 P)).1.differentiableAt
        ((hopen _).mem_nhds ⟨hcov _ (hcovN P hP), hb⟩)).comp P (hmd P)
    have d2 : DifferentiableAt ℂ (fun Q => tv ![b0 P, a0 P] (ex Q)) P :=
      differentiableAt_evLift H.2.1 (A.hom ⁻¹ᵁ U) _ _ (hcov P hP) (mem_O H hP)
        (hmem P hP _ _ ha hb)
    have d3 : DifferentiableAt ℂ (fr (a0 P)) P :=
      (hfr _).1.differentiableAt ((hopen _).mem_nhds ⟨hcov P hP, ha⟩)
    have d4 : DifferentiableAt ℂ (fun Q => tv ![b0 P, a0 P] (ex Q) * fr (a0 P) Q) P := d2.mul d3
    have d5 : DifferentiableAt ℂ (fun Q => fr (b0 P) (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) Q) *
        (tv ![b0 P, a0 P] (ex Q) * fr (a0 P) Q)⁻¹) P :=
      d1.mul (d4.inv (mul_ne_zero (htv0 P hP _ _ ha hb) ((hfr _).2 P (hcov P hP) ha).1))
    exact d5.congr_of_eventuallyEq (heq.trans (Eventually.of_forall fun Q => div_eq_mul_inv _ _))
  · intro P hP
    have ha : ex P ∈ ptsIn _ σ (L.B.U (a0 P)) := mem_pick hLB _
    have hb : ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) ∈ ptsIn _ σ (L.B.U (b0 P)) := mem_pick hLB _
    exact div_ne_zero ((hfr _).2 _ (hcov _ (hcovN P hP)) hb).1
      (mul_ne_zero (htv0 P hP _ _ ha hb) ((hfr _).2 P (hcov P hP) ha).1)
  · intro l hl P hP
    have ha : ex P ∈ ptsIn _ σ (L.B.U (a0 P)) := mem_pick hLB _
    have hb : ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) ∈ ptsIn _ σ (L.B.U (b0 P)) := mem_pick hLB _
    have hl' : (-1 : ℤ) • l = -l := by simp
    have hP' : transl τ l P ∈ cov B' g := ⟨hP.1, trivial⟩
    have hexP' : ex (transl τ l P) = ex P :=
      ((H.isUnifChart.2.2 P.1 hP.1.1).2.2 _ _).2 ⟨l, hl, rfl⟩
    have hmP' : IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) (transl τ l P) = transl τ (-l) (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) := by
      rw [mulN_neg_one, mulN_neg_one]
      simp only [transl, per_neg, neg_add]
    have hexmP' : ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) (transl τ l P)) = ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) := by
      rw [hmP']
      exact ((H.isUnifChart.2.2 P.1 hP.1.1).2.2 _ _).2 ⟨-l, neg_mem hl, rfl⟩
    have ha' : ex (transl τ l P) ∈ ptsIn _ σ (L.B.U (a0 P)) := hexP' ▸ ha
    have hb' : ex (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) (transl τ l P)) ∈ ptsIn _ σ (L.B.U (b0 P)) := hexmP' ▸ hb
    have e1 := LF _ hP' _ _ ha' hb'
    have f1 : fr (a0 P) P = j l P * fr (a0 P) (transl τ l P) :=
      ((hfr _).2 P (hcov P hP) ha).2.2.2 l hl
    have f2 : fr (b0 P) (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) =
        j (-l) (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) * fr (b0 P) (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) (transl τ l P)) := by
      rw [hmP']
      exact ((hfr _).2 _ (hcov _ (hcovN P hP)) hb).2.2.2 (-l) (neg_mem hl)
    have n0 := ((hfr _).2 P (hcov P hP) ha).1
    have n0' := ((hfr _).2 _ (hcov _ (hcovN P hP)) hb).1
    have n1 : fr (a0 P) (transl τ l P) ≠ 0 := ((hfr _).2 _ (hcov _ hP') ha').1
    have n2 := htv0 P hP _ _ ha hb
    have n3 : j l P ≠ 0 := left_ne_zero_of_mul (f1 ▸ n0)
    have n4 : j (-l) (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) ≠ 0 := left_ne_zero_of_mul (f2 ▸ n0')
    simp only [mulPullFactor]
    rw [hl', e1, hexP']
    show _ = j l P * (fr (b0 P) (IndefiniteRowSideFullHecke.SiegelReframe.mulN (-1) P) / (tv ![b0 P, a0 P] (ex P) * fr (a0 P) P))
    rw [f1, f2]
    field_simp
end GlobalTheory.SymChart
