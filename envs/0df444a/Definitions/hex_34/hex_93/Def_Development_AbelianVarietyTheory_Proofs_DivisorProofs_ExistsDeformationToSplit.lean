-- Prove2me | Definitions.hex_34.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationToSplit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationToSplit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T19:24:56.483023+00:00
-- url     : https://prove2.me/theorems/3493b578-b09e-5aa8-b866-feb576e5fb87
-- title:
--   Exists Deformation To Split
-- statement:
--   Definitions and structural lemmas for Exists Deformation To Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeformationToSplit.lean

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_d0.hex_71.Thm_GlobalTheory_FlagBundle_Par_mono
import Theorems.hex_49.hex_81.Thm_GlobalTheory_FlagBundle_Par_mul
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_f4.hex_a8.Thm_GlobalTheory_HermFrame_posDef_fromBlocks_diag
import Theorems.hex_74.hex_0c.Thm_GlobalTheory_HermFrame_posDef_subGram
import Theorems.hex_3a.hex_79.Thm_GlobalTheory_HermFrame_posSemidef_fromBlocks_diag
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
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
import Theorems.hex_94.hex_d0.Thm_GlobalTheory_PPAS_RiemannData_posDef
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_f8.hex_50.Thm_GlobalTheory_ProjVar_CxExt_lift_of
import Theorems.hex_a9.hex_97.Thm_GlobalTheory_ProjVar_CxExt_map_of
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_39.hex_b7.Thm_GlobalTheory_ProjVar_Var_HasVal_smul
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_sub
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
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
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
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
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_26.hex_13.Thm_GlobalTheory_Vert_VertDiv_Extends_smul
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
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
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
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
set_option autoImplicit false
noncomputable section
open Set Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.AnForm.M (crd0 crd1 projectiveLineChartAtZero projectiveLineChartAtInfinity)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open scoped ContDiff ComplexOrder ComplexConjugate
namespace GlobalTheory.BcUnique.Deform
section Algebra
variable {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
def dTr (u c : ℂ) (g : Matrix (m ⊕ l) (m ⊕ l) ℂ) : Matrix (m ⊕ l) (m ⊕ l) ℂ :=
  fromBlocks g.toBlocks₁₁ (u • g.toBlocks₁₂) 0 (c • g.toBlocks₂₂)
def dGram (u v : ℂ) (H : Matrix (m ⊕ l) (m ⊕ l) ℂ) (Q : Matrix l l ℂ) : Matrix (m ⊕ l) (m ⊕ l) ℂ :=
  fromBlocks H.toBlocks₁₁ (conj u • H.toBlocks₁₂) (u • H.toBlocks₂₁) ((u * conj u) • H.toBlocks₂₂ + (v * conj v) • Q)
omit [DecidableEq m] [DecidableEq l] in

theorem dTr_mul {g g' : Matrix (m ⊕ l) (m ⊕ l) ℂ} (h : g.toBlocks₂₁ = 0) (h' : g'.toBlocks₂₁ = 0)
    {u u' c c' : ℂ} (e : u * c' = u') : dTr u c g * dTr u' c' g' = dTr u' (c * c') (g * g') := by
  conv_rhs => rw [← fromBlocks_toBlocks g, ← fromBlocks_toBlocks g', h, h']
  subst e
  simp [dTr, fromBlocks_multiply, smul_smul, mul_comm]
omit [Fintype m] [Fintype l] in

theorem dTr_one (u : ℂ) : dTr u 1 (1 : Matrix (m ⊕ l) (m ⊕ l) ℂ) = 1 := by
  ext (i | i) (j | j) <;> simp [dTr, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂, one_apply]
omit [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l] in

theorem dGram_zero_one (H : Matrix (m ⊕ l) (m ⊕ l) ℂ) (Q : Matrix l l ℂ) :
    dGram 0 1 H Q = fromBlocks (subGram H) 0 0 Q := by
  simp [dGram, subGram]
theorem dGram_eq (u v : ℂ) (H : Matrix (m ⊕ l) (m ⊕ l) ℂ) (Q : Matrix l l ℂ) :
    dGram u v H Q = chg (fromBlocks 1 0 0 (u • 1)) H + fromBlocks 0 0 0 ((v * conj v) • Q) := by
  rw [chg_fromBlocks]
  simp [dGram, fromBlocks_add, smul_smul, conjTranspose_smul, mul_comm]
theorem dGram_chg {g : Matrix (m ⊕ l) (m ⊕ l) ℂ} (h : g.toBlocks₂₁ = 0) {u v u' v' c : ℂ} (e : u * c = u')
    (e' : v * c = v') (H : Matrix (m ⊕ l) (m ⊕ l) ℂ) (Q : Matrix l l ℂ) :
    dGram u' v' (chg g H) (chg g.toBlocks₂₂ Q) = chg (dTr u' c g) (dGram u v H Q) := by
  have e₁ : g * fromBlocks 1 0 0 (u' • 1) = fromBlocks 1 0 0 (u • 1) * dTr u' c g := by
    conv_lhs => rw [← fromBlocks_toBlocks g, h]
    simp [dTr, fromBlocks_multiply, smul_smul, ← e, mul_comm]
  have e₂ (A X Y : Matrix (m ⊕ l) (m ⊕ l) ℂ) : chg A (X + Y) = chg A X + chg A Y := by
    simp [chg, Matrix.mul_add, Matrix.add_mul]
  rw [dGram_eq, dGram_eq, e₂, chg_chg, chg_chg, e₁, dTr, chg_fromBlocks _ _ _ (fromBlocks _ _ _ _)]
  subst e'
  simp [chg, smul_smul, conjTranspose_smul, Matrix.mul_assoc, mul_comm, mul_left_comm, mul_assoc]
theorem posDef_dGram {H : Matrix (m ⊕ l) (m ⊕ l) ℂ} {Q : Matrix l l ℂ} (hH : H.PosDef) (hQ : Q.PosDef) {u v : ℂ}
    (h : u = 1 ∨ v = 1) : (dGram u v H Q).PosDef := by
  by_cases hu : u = 0
  · obtain rfl : v = 1 := h.resolve_left (by simp [hu])
    rw [hu, dGram_zero_one]
    exact posDef_fromBlocks_diag (posDef_subGram hH) hQ
  · rw [dGram_eq]
    refine (posDef_chg ((isUnit_iff_isUnit_det _).2 ?_) hH).add_posSemidef
      (posSemidef_fromBlocks_diag PosSemidef.zero (hQ.posSemidef.smul (mul_star_self_nonneg v)))
    simp [hu]
end Algebra
def dom : Bool → Set (OnePoint ℂ)
  | false => range ((↑) : ℂ → OnePoint ℂ)
  | true => {x | x ≠ ((0 : ℂ) : OnePoint ℂ)}
def hu : Bool → OnePoint ℂ → ℂ
  | false => crd0
  | true => fun _ => 1
def hv : Bool → OnePoint ℂ → ℂ
  | false => fun _ => 1
  | true => crd1
def lam : Bool → Bool → OnePoint ℂ → ℂ
  | false, true => crd1
  | true, false => crd0
  | _, _ => fun _ => 1
theorem crd_mul {x : OnePoint ℂ} (h : x ∈ dom false) (h' : x ∈ dom true) : crd0 x * crd1 x = 1 := by
  obtain ⟨z, rfl⟩ := h
  exact mul_inv_cancel₀ fun e => h' (congrArg _ e)
theorem lam_rules {i j : Bool} {x : OnePoint ℂ} (h : x ∈ dom i) (h' : x ∈ dom j) :
    hu i x * lam i j x = hu j x ∧ hv i x * lam i j x = hv j x ∧
      ∀ k, x ∈ dom k → lam i j x * lam j k x = lam i k x := by
  refine ⟨?_, ?_, fun k h'' => ?_⟩
  · cases i <;> cases j <;> simp [hu, lam]
    exact crd_mul h h'
  · cases i <;> cases j <;> simp [hv, lam]
    rw [mul_comm, crd_mul h' h]
  · cases i <;> cases j <;> cases k <;> simp [lam]
    · exact (mul_comm _ _).trans (crd_mul h h')
    · exact crd_mul h' h
def SphOn (U : Set (OnePoint ℂ)) (f : OnePoint ℂ → ℂ) : Prop :=
  ∀ i, ContDiffOn ℂ ∞ (f ∘ (sphere.e i).symm) ((sphere.e i).target ∩ (sphere.e i).symm ⁻¹' U)
theorem sphOn_one (U : Set (OnePoint ℂ)) : SphOn U fun _ => 1 := fun _ => contDiffOn_const
theorem SphOn.mono {U U' : Set (OnePoint ℂ)} {f : OnePoint ℂ → ℂ} (h : SphOn U f) (e : U' ⊆ U) : SphOn U' f :=
  fun i => (h i).mono fun _ hv => ⟨hv.1, e hv.2⟩
theorem sphOn_crd : SphOn (dom false) crd0 ∧ SphOn (dom true) crd1 := by
  have p : ContDiff ℂ ∞ fun v : V 1 => v 0 := (EuclideanSpace.proj (0 : Fin 1) : V 1 →L[ℂ] ℂ).contDiff
  refine ⟨fun i : Fin 2 => ?_, fun i : Fin 2 => ?_⟩
  · fin_cases i
    · exact p.contDiffOn
    · refine (p.contDiffOn.inv fun v hv => ReciprocityTheory.AnForm.M.projLineChart1_symm_mem_range.1 hv.2).congr fun v _ => ?_
      exact ReciprocityTheory.AnForm.M.finiteCoord_projLineChart1_symm _
  · fin_cases i
    · exact p.contDiffOn.inv fun v hv => ReciprocityTheory.AnForm.M.projLineChart0_symm_ne_zero.1 hv.2
    · exact p.contDiffOn.congr fun v _ => ReciprocityTheory.AnForm.M.infiniteCoord_projLineChart1_symm _
theorem sphOn_all (i j : Bool) : SphOn (dom i) (hu i) ∧ SphOn (dom i) (hv i) ∧ SphOn (dom i ∩ dom j) (lam i j) := by
  refine ⟨?_, ?_, ?_⟩
  · cases i
    exacts [sphOn_crd.1, sphOn_one _]
  · cases i
    exacts [sphOn_one _, sphOn_crd.2]
  · cases i <;> cases j
    exacts [sphOn_one _, sphOn_crd.2.mono inter_subset_right, sphOn_crd.1.mono inter_subset_right, sphOn_one _]
variable {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}
theorem contDiff_proj : ContDiff ℂ ∞ (fun z => ((appendV n 1).symm z).1) ∧
    ContDiff ℂ ∞ (fun z => ((appendV n 1).symm z).2) :=
  ⟨(appendV n 1).symm.contDiff.fst, (appendV n 1).symm.contDiff.snd⟩
theorem holOn_fst {U : Set M} {f : M → ℂ} (h : A.HolOn U f) {W : Set (M × OnePoint ℂ)} (e : ∀ y ∈ W, y.1 ∈ U) :
    (famAtlas A).HolOn W fun y => f y.1 := fun i =>
  (h i.1).comp (contDiff_proj.1.differentiable (by simp)).differentiableOn fun _ hz => ⟨hz.1.1, e _ hz.2⟩
theorem smoothOn_fst {U : Set M} {f : M → ℂ} (h : A.SmoothOn U f) {W : Set (M × OnePoint ℂ)} (e : ∀ y ∈ W, y.1 ∈ U) :
    (famAtlas A).SmoothOn W fun y => f y.1 := fun i =>
  (h i.1).comp (contDiff_proj.1.restrict_scalars ℝ).contDiffOn fun _ hz => ⟨hz.1.1, e _ hz.2⟩
theorem SphOn.snd {U : Set (OnePoint ℂ)} {f : OnePoint ℂ → ℂ} (h : SphOn U f) {W : Set (M × OnePoint ℂ)}
    (e : ∀ y ∈ W, y.2 ∈ U) : ((famAtlas A).HolOn W fun y => f y.2) ∧ ((famAtlas A).SmoothOn W fun y => f y.2) ∧
      (famAtlas A).SmoothOn W fun y => conj (f y.2) := by
  have k (i : (famAtlas A).ι) : ContDiffOn ℂ ∞ ((fun y : M × OnePoint ℂ => f y.2) ∘ ((famAtlas A).e i).symm)
      (((famAtlas A).e i).target ∩ ((famAtlas A).e i).symm ⁻¹' W) :=
    (h i.2).comp contDiff_proj.2.contDiffOn fun _ hz => ⟨hz.1.2, e _ hz.2⟩
  exact ⟨fun i => (k i).differentiableOn (by simp), fun i => (k i).restrict_scalars ℝ,
    fun i => Complex.conjCLE.contDiff.comp_contDiffOn ((k i).restrict_scalars ℝ)⟩
theorem g_blocks (T : HermSeq A r s) {a b c : T.κ} {y : M} (ha : y ∈ T.U a) (hb : y ∈ T.U b) (hc : y ∈ T.U c)
    {u u' k k' : ℂ} (e : u * k' = u') : dTr u k (T.g a b y) * dTr u' k' (T.g b c y) = dTr u' (k * k') (T.g a c y) := by
  rw [dTr_mul (T.tri a b y ⟨ha, hb⟩) (T.tri b c y ⟨hb, hc⟩) e, T.g_mul a b c y ⟨⟨ha, hb⟩, hc⟩]
theorem holOn_diag (T : HermSeq A r s) (a b : T.κ) (i j : Fin r ⊕ Fin s) :
    A.HolOn (T.U a ∩ T.U b) fun y => dTr 0 1 (T.g a b y) i j := by
  rcases i with i | i <;> rcases j with j | j
  · exact T.holo a b (.inl i) (.inl j)
  · exact fun c => (differentiableOn_const 0).congr fun v _ => zero_mul _
  · exact fun c => differentiableOn_const 0
  · exact fun c => (T.holo a b (.inr i) (.inr j) c).congr fun v _ => one_mul _
theorem diag_trans (T : HermSeq A r s) {a b : T.κ} {y : M} (h : y ∈ T.U a ∩ T.U b) :
    fromBlocks (T.sub b y) 0 0 (T.quot b y) =
      chg (dTr 0 1 (T.g a b y)) (fromBlocks (T.sub a y) 0 0 (T.quot a y)) := by
  rw [dTr, chg_fromBlocks, (T.trans a b y h).1, (T.trans a b y h).2.2]
  simp [chg, Matrix.mul_assoc]
def graded (T : HermSeq A r s) : HermSeq A r s where
  κ := T.κ
  U := T.U
  isOpen := T.isOpen
  cover := T.cover
  g a b y := dTr 0 1 (T.g a b y)
  holo := holOn_diag T
  tri _ _ _ _ := toBlocks_fromBlocks₂₁ _ _ _ _
  g_self a y hy := by rw [T.g_self a y hy, dTr_one]
  g_mul a b c y hy := by rw [g_blocks T hy.1.1 hy.1.2 hy.2 (zero_mul 1), one_mul]
  sub := T.sub
  mid a y := fromBlocks (T.sub a y) 0 0 (T.quot a y)
  quot := T.quot
  smooth a := by
    refine ⟨(T.smooth a).1, ?_, (T.smooth a).2.2⟩
    rintro (i | i) (j | j)
    exacts [(T.smooth a).1 i j, fun _ => contDiffOn_const (c := 0), fun _ => contDiffOn_const (c := 0),
      (T.smooth a).2.2 i j]
  posDef a y hy := ⟨(T.posDef a y hy).1, posDef_fromBlocks_diag (T.posDef a y hy).1 (T.posDef a y hy).2.2,
    (T.posDef a y hy).2.2⟩
  trans a b y hy := ⟨(T.trans a b y hy).1, diag_trans T hy, by simpa [dTr] using (T.trans a b y hy).2.2⟩
def family (T : HermSeq A r s) : HermSeq (famAtlas A) r s where
  κ := T.κ × Bool
  U a := T.U a.1 ×ˢ dom a.2
  isOpen a := (T.isOpen a.1).prod (by
    rcases a with ⟨_, _ | _⟩
    exacts [OnePoint.isOpen_range_coe, isOpen_compl_singleton])
  cover y := by
    obtain ⟨a, ha⟩ := T.cover y.1
    by_cases h : y.2 = ((0 : ℂ) : OnePoint ℂ)
    exacts [⟨(a, false), ha, 0, h.symm⟩, ⟨(a, true), ha, h⟩]
  g a b y := dTr (hu b.2 y.2) (lam a.2 b.2 y.2) (T.g a.1 b.1 y.1)
  holo a b := by
    have h (i j) : (famAtlas A).HolOn (T.U a.1 ×ˢ dom a.2 ∩ T.U b.1 ×ˢ dom b.2) fun y => T.g a.1 b.1 y.1 i j :=
      holOn_fst (T.holo a.1 b.1 i j) fun y hy => ⟨hy.1.1, hy.2.1⟩
    have h₁ := ((sphOn_all b.2 b.2).1.snd (A := A) (W := T.U a.1 ×ˢ dom a.2 ∩ T.U b.1 ×ˢ dom b.2)
      fun y hy => hy.2.2).1
    have h₂ := ((sphOn_all a.2 b.2).2.2.snd (A := A) (W := T.U a.1 ×ˢ dom a.2 ∩ T.U b.1 ×ˢ dom b.2)
      fun y hy => ⟨hy.1.2, hy.2.2⟩).1
    rintro (i | i) (j | j)
    exacts [h (.inl i) (.inl j), fun c => (h₁ c).mul (h (.inl i) (.inr j) c), fun c => differentiableOn_const 0,
      fun c => (h₂ c).mul (h (.inr i) (.inr j) c)]
  tri _ _ _ _ := toBlocks_fromBlocks₂₁ _ _ _ _
  g_self a y hy := by
    have : lam a.2 a.2 y.2 = 1 := by cases a.2 <;> rfl
    rw [T.g_self a.1 y.1 hy.1, this, dTr_one]
  g_mul a b c y hy := by
    rw [g_blocks T hy.1.1.1 hy.1.2.1 hy.2.1 (lam_rules hy.1.2.2 hy.2.2).1, (lam_rules hy.1.1.2 hy.1.2.2).2.2 _ hy.2.2]
  sub a y := T.sub a.1 y.1
  mid a y := dGram (hu a.2 y.2) (hv a.2 y.2) (T.mid a.1 y.1) (T.quot a.1 y.1)
  quot a y := (hu a.2 y.2 * conj (hu a.2 y.2) + hv a.2 y.2 * conj (hv a.2 y.2)) • T.quot a.1 y.1
  smooth a := by
    have e : ∀ y ∈ T.U a.1 ×ˢ dom a.2, y.1 ∈ T.U a.1 := fun y hy => hy.1
    have h (i j) := smoothOn_fst ((T.smooth a.1).2.1 i j) e
    have hq (i j) := smoothOn_fst ((T.smooth a.1).2.2 i j) e
    have h₁ := ((sphOn_all a.2 a.2).1.snd (A := A) (W := T.U a.1 ×ˢ dom a.2) fun y hy => hy.2).2
    have h₂ := ((sphOn_all a.2 a.2).2.1.snd (A := A) (W := T.U a.1 ×ˢ dom a.2) fun y hy => hy.2).2
    refine ⟨fun i j => smoothOn_fst ((T.smooth a.1).1 i j) e, ?_,
      fun i j c => (((h₁.1 c).mul (h₁.2 c)).add ((h₂.1 c).mul (h₂.2 c))).mul (hq i j c)⟩
    rintro (i | i) (j | j)
    exacts [h (.inl i) (.inl j), fun c => (h₁.2 c).mul (h (.inl i) (.inr j) c),
      fun c => (h₁.1 c).mul (h (.inr i) (.inl j) c),
      fun c => (((h₁.1 c).mul (h₁.2 c)).mul (h (.inr i) (.inr j) c)).add (((h₂.1 c).mul (h₂.2 c)).mul (hq i j c))]
  posDef a y hy := by
    obtain ⟨p₁, p₂, p₃⟩ := T.posDef a.1 y.1 hy.1
    have h : hu a.2 y.2 = 1 ∨ hv a.2 y.2 = 1 := by
      cases a.2
      exacts [.inr rfl, .inl rfl]
    refine ⟨p₁, posDef_dGram p₂ p₃ h, p₃.smul ?_⟩
    rcases h with h | h <;> rw [h, map_one, mul_one]
    exacts [add_pos_of_pos_of_nonneg one_pos (mul_star_self_nonneg _),
      add_pos_of_nonneg_of_pos (mul_star_self_nonneg _) one_pos]
  trans a b y hy := by
    obtain ⟨p₁, p₂, p₃⟩ := T.trans a.1 b.1 y.1 ⟨hy.1.1, hy.2.1⟩
    obtain ⟨q₁, q₂, -⟩ := lam_rules hy.1.2 hy.2.2
    refine ⟨p₁, ?_, ?_⟩
    · rw [p₂, p₃, dGram_chg (T.tri a.1 b.1 y.1 ⟨hy.1.1, hy.2.1⟩) q₁ q₂]
    · rw [p₃, dTr, toBlocks_fromBlocks₂₂, ← q₁, ← q₂]
      simp only [chg, transpose_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul,
        RCLike.star_def]
      congr 1
      ring
end GlobalTheory.BcUnique.Deform
namespace GlobalTheory.BcUnique
end GlobalTheory.BcUnique


