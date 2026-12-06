-- Prove2me | Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:00:33.607616+00:00
-- url     : https://prove2.me/theorems/098419fa-0bf8-5386-8c39-456391f15ef1
-- title:
--   Tautological Inner Product Lift
-- statement:
--   Definitions and structural lemmas for Tautological Inner Product Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalInnerProductLift.lean

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_29.hex_92.Thm_GlobalTheory_AbLaw_SecBC_sec_ext
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_2d.hex_ce.Thm_GlobalTheory_AbLaw_Seesaw_sec_ext
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_48.hex_2a.Thm_GlobalTheory_LB_chartEquiv_symm_apply
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_f5.hex_3b.Thm_GlobalTheory_QCoh_spanStalks_of_forall_exists_affine
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_VB_IsFrame_map_iso
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_bd.hex_21.Thm_GlobalTheory_VB_isFrame_chartSec
import Theorems.hex_be.hex_dc.Thm_GlobalTheory_VB_isFrame_freeFrame
import Theorems.hex_05.hex_5b.Thm_GlobalTheory_VB_isSubbundle_of_isIso
import Theorems.hex_7e.hex_8f.Thm_GlobalTheory_VB_isSubbundle_of_shortExact
import Theorems.hex_c0.hex_9e.Thm_GlobalTheory_VB_isVB_freeModule_fin
import Theorems.hex_49.hex_30.Thm_GlobalTheory_VB_isVB_toMod
import Theorems.hex_9b.hex_21.Thm_GlobalTheory_VB_isVB_zero_iff
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso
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
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_1e.hex_1e.Thm_P2M_GlobalTheory_VB_isVB_X__of_shortExact_437e02946332
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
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
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self toMod coord ofSec mkSec sec_ext)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.VB GlobalTheory.ProjSpace GlobalTheory.QCoh
open GlobalTheory.CxPts GlobalTheory.HermFrame
open scoped ZeroObject ComplexOrder
namespace GlobalTheory.TautFlag
def flagOfShortExact {X : Scheme.{0}} (S : ShortComplex X.Modules) (hS : S.ShortExact) (h₁ : IsVB S.X₁ 1)
    (h₂ : IsVB S.X₂ 2) (h₃ : IsVB S.X₃ 1) : Vert.Flag S.X₂ 2 :=
  have := hS.mono_f
  { F := ![0, S.X₁, S.X₂]
    ι := Fin.cons 0 (Fin.cons S.f (Fin.cons (𝟙 _) finZeroElim))
    isSubbundle := Fin.cons ⟨(isZero_zero _).mono _, 2, h₂.of_iso cokernelZeroIsoTarget.symm⟩
      (Fin.cons (isSubbundle_of_shortExact hS h₃) (Fin.cons (isSubbundle_of_isIso (𝟙 _)) finZeroElim))
    isVB := Fin.cons (isVB_zero_iff.2 (isZero_zero _)) (Fin.cons h₁ (Fin.cons h₂ finZeroElim))
    step := Fin.cons 0 (Fin.cons S.f finZeroElim)
    step_ι := Fin.cons zero_comp (Fin.cons (Category.comp_id _) finZeroElim)
    isIso_last := IsIso.id _ }
abbrev Q : (PSpace ℤ 1).Modules := toMod (O1 ℤ 1)
abbrev E : (PSpace ℤ 1).Modules := freeModule (PSpace ℤ 1) (Fin 2)
def X' (j : Fin 2) : Γ(Q, ⊤) := ofSec (ProjSpace.coord ℤ 1 j) ⊤
def sec : Fin 2 → Γ(Q, ⊤) := ![-X' 1, X' 0]
def quotMap : E ⟶ Q := sectionsHom sec
theorem resM_X' (j : Fin 2) : resM Q (le_top : chart ℤ 1 j ≤ ⊤) (X' j) = LB.chartSec (O1_isLB ℤ 1) j :=
  sec_ext fun i => by
    rfl
theorem chartSec_mem_span (j : Fin 2) : resM Q (le_refl (chart ℤ 1 j)) (LB.chartSec (O1_isLB ℤ 1) j) ∈
    Submodule.span Γ(PSpace ℤ 1, chart ℤ 1 j)
      (Set.range fun i => resM Q (le_top : chart ℤ 1 j ≤ ⊤) (sec i)) := by
  have e : resM Q (le_refl (chart ℤ 1 j)) (LB.chartSec (O1_isLB ℤ 1) j) =
      resM Q (le_top : chart ℤ 1 j ≤ ⊤) (X' j) := (resM_self _ _).trans (resM_X' j).symm
  rw [e]
  fin_cases j
  · exact Submodule.subset_span ⟨1, rfl⟩
  · have h : resM Q (le_top : chart ℤ 1 1 ≤ ⊤) (sec 0) ∈ Submodule.span Γ(PSpace ℤ 1, chart ℤ 1 1)
      (Set.range fun i => resM Q (le_top : chart ℤ 1 1 ≤ ⊤) (sec i)) := Submodule.subset_span ⟨0, rfl⟩
    have e : resM Q (le_top : chart ℤ 1 1 ≤ ⊤) (X' 1) = -resM Q (le_top : chart ℤ 1 1 ≤ ⊤) (sec 0) := by
      rw [← map_neg]
      exact congrArg _ (neg_neg _).symm
    change resM Q (le_top : chart ℤ 1 1 ≤ ⊤) (X' 1) ∈ Submodule.span Γ(PSpace ℤ 1, chart ℤ 1 1)
      (Set.range fun i => resM Q (le_top : chart ℤ 1 1 ≤ ⊤) (sec i))
    rw [e]
    exact Submodule.neg_mem _ h
instance epi_quotMap : Epi quotMap := by
  have := LB.isQuasicoherent_toMod (O1_isLB ℤ 1)
  refine (epi_sectionsHom_iff sec).2 (spanStalks_of_forall_exists_affine sec fun x => ?_)
  obtain ⟨j, hj⟩ := exists_mem_chart ℤ 1 x
  refine ⟨_, isAffineOpen_chart ℤ 1 j, hj, top_le_iff.1 fun q _ => ?_⟩
  have e := (LB.chartEquiv (O1_isLB ℤ 1) j (le_refl (chart ℤ 1 j))).symm_apply_apply q
  have e₂ : q = _ • resM Q (le_refl (chart ℤ 1 j)) (LB.chartSec (O1_isLB ℤ 1) j) :=
    e.symm.trans (LB.chartEquiv_symm_apply (O1_isLB ℤ 1) j (le_refl (chart ℤ 1 j)) _)
  refine e₂ ▸ Submodule.smul_mem _ _ ?_
  exact chartSec_mem_span j
abbrev K : (PSpace ℤ 1).Modules := kernel quotMap
abbrev seq : ShortComplex (PSpace ℤ 1).Modules := .mk (kernel.ι quotMap) quotMap (kernel.condition _)
theorem seq_shortExact : seq.ShortExact :=
  have : Mono seq.f := equalizer.ι_mono
  have : Epi seq.g := inferInstanceAs (Epi quotMap)
  { exact := ShortComplex.exact_kernel _ }
theorem isVB_seq₁ : IsVB seq.X₁ 1 :=
  isVB_X₁_of_shortExact _ seq 1 1 seq_shortExact (isVB_freeModule_fin _ 2) (isVB_toMod (O1_isLB ℤ 1))
def flag : Vert.Flag (HermVB.std (PSpace.str ℤ 1) 2).E 2 :=
  flagOfShortExact seq seq_shortExact isVB_seq₁ (isVB_freeModule_fin _ 2) (isVB_toMod (O1_isLB ℤ 1))
abbrev e (a : Fin 2) : Γ(E, ⊤) := freeFrame _ (Fin 2) a
abbrev eV (V : (PSpace ℤ 1).Opens) (a : Fin 2) : Γ(E, V) := resM E le_top (e a)
theorem quotMap_eV (V : (PSpace ℤ 1).Opens) (a : Fin 2) :
    quotMap.app V (eV V a) = resM Q le_top (sec a) := by
  rw [app_resM]
  exact congrArg _ (sectionsHom_app_freeBasis sec a)
theorem resM_X'_eq (j a : Fin 2) {V : (PSpace ℤ 1).Opens} (h : V ≤ chart ℤ 1 j) :
    resM Q le_top (X' a) = ratioOn V j h a • resM Q h (LB.chartSec (O1_isLB ℤ 1) j) :=
  ((LB.chartEquiv (O1_isLB ℤ 1) j h).symm_apply_apply _).symm
theorem eq_zero_of_smul_chartSec (j : Fin 2) {V : (PSpace ℤ 1).Opens} (h : V ≤ chart ℤ 1 j) (c : Γ(PSpace ℤ 1, V))
    (hc : c • resM Q h (LB.chartSec (O1_isLB ℤ 1) j) = 0) : c = 0 := by
  have := (LB.chartEquiv (O1_isLB ℤ 1) j h).symm.injective (a₁ := c) (a₂ := 0) (hc.trans (map_zero _).symm)
  exact this
def v (j : Fin 2) : Γ(E, chart ℤ 1 j) := ratio ℤ 1 j 0 • eV _ 0 + ratio ℤ 1 j 1 • eV _ 1
theorem exists_comb {V : (PSpace ℤ 1).Opens} (t : Γ(E, V)) : ∃ c₀ c₁ : Γ(PSpace ℤ 1, V), t = c₀ • eV V 0 + c₁ • eV V 1 := by
  have h := ((isFrame_freeFrame (PSpace ℤ 1) (Fin 2)).basis (le_top : V ≤ ⊤)).sum_repr t
  rw [Fin.sum_univ_two, IsFrame.basis_apply, IsFrame.basis_apply] at h
  exact ⟨_, _, h.symm⟩
theorem comb_injective {V : (PSpace ℤ 1).Opens} {c₀ c₁ d₀ d₁ : Γ(PSpace ℤ 1, V)}
    (h : c₀ • eV V 0 + c₁ • eV V 1 = d₀ • eV V 0 + d₁ • eV V 1) : c₀ = d₀ ∧ c₁ = d₁ := by
  have hi := ((isFrame_freeFrame (PSpace ℤ 1) (Fin 2)) V le_top).1
  have := @hi ![c₀, c₁] ![d₀, d₁] (by
    simpa [Fintype.linearCombination_apply, Fin.sum_univ_two] using h)
  exact ⟨congrFun this 0, congrFun this 1⟩
theorem quotMap_comb (j : Fin 2) {V : (PSpace ℤ 1).Opens} (h : V ≤ chart ℤ 1 j) (c₀ c₁ : Γ(PSpace ℤ 1, V)) :
    quotMap.app V (c₀ • eV V 0 + c₁ • eV V 1) =
      (c₁ * ratioOn V j h 0 - c₀ * ratioOn V j h 1) • resM Q h (LB.chartSec (O1_isLB ℤ 1) j) := by
  have e₀ : quotMap.app V (eV V 0) = -(ratioOn V j h 1 • resM Q h (LB.chartSec (O1_isLB ℤ 1) j)) := by
    rw [quotMap_eV, ← resM_X'_eq j 1 h, ← map_neg]
    rfl
  have e₁ : quotMap.app V (eV V 1) = ratioOn V j h 0 • resM Q h (LB.chartSec (O1_isLB ℤ 1) j) := by
    rw [quotMap_eV, ← resM_X'_eq j 0 h]
    rfl
  rw [map_add, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, e₀, e₁, sub_smul, mul_smul, mul_smul,
    smul_neg, sub_eq_add_neg, add_comm]
theorem quotMap_v (j : Fin 2) : quotMap.app _ (v j) = 0 := by
  rw [v, quotMap_comb j le_rfl]
  rw [mul_comm, sub_self, zero_smul]
def s (j : Fin 2) : Γ(K, chart ℤ 1 j) := ((exact_kernel_ι_app quotMap _ (v j)).1 (quotMap_v j)).choose
theorem map_s (j : Fin 2) : (kernel.ι quotMap).app _ (s j) = v j :=
  ((exact_kernel_ι_app quotMap _ (v j)).1 (quotMap_v j)).choose_spec
theorem resM_v (j : Fin 2) {V : (PSpace ℤ 1).Opens} (h : V ≤ chart ℤ 1 j) :
    resM E h (v j) = ratioOn V j h 0 • eV V 0 + ratioOn V j h 1 • eV V 1 := by
  rw [v, map_add, resM_smul, resM_smul, resM_resM, resM_resM]
  rfl
theorem kernel_ι_app_smul_resM_s (j : Fin 2) {V : (PSpace ℤ 1).Opens} (h : V ≤ chart ℤ 1 j) (c : Γ(PSpace ℤ 1, V)) :
    (kernel.ι quotMap).app V (c • resM K h (s j)) = (c * ratioOn V j h 0) • eV V 0 + (c * ratioOn V j h 1) • eV V 1 := by
  refine (Scheme.Modules.Hom.app_smul _ _ _).trans ((congrArg (c • ·) ((app_resM _ _ _).trans
    ((congrArg (resM E h) (map_s j)).trans (resM_v j h)))).trans ?_)
  rw [smul_add, mul_smul, mul_smul]
theorem isFrame_const_s (j : Fin 2) : IsFrame fun _ : Fin 1 => s j := fun V h => by
  have hm : Mono (kernel.ι quotMap) := equalizer.ι_mono
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun t => ?_⟩
  · have h₁ : c 0 • resM K h (s j) = 0 := by
      simpa [Fintype.linearCombination_apply] using hc
    have h₂ := kernel_ι_app_smul_resM_s j h (c 0)
    rw [h₁, map_zero] at h₂
    have h₃ := comb_injective (V := V) (c₀ := 0) (c₁ := 0) (by simpa using h₂)
    have h₄ : c 0 = 0 := by
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simpa using h₃.1.symm
      · simpa using h₃.2.symm
    exact funext fun i => Subsingleton.elim i 0 ▸ h₄
  · obtain ⟨c₀, c₁, e⟩ := exists_comb ((kernel.ι quotMap).app V t)
    have h₀ := (exact_kernel_ι_app quotMap V ((kernel.ι quotMap).app V t)).2 ⟨t, rfl⟩
    rw [e, quotMap_comb j h] at h₀
    have h₁ := sub_eq_zero.1 (eq_zero_of_smul_chartSec j h _ h₀)
    refine ⟨fun _ => ![c₀, c₁] j, injective_app_of_mono (kernel.ι quotMap) V ?_⟩
    have e₁ : Fintype.linearCombination Γ(PSpace ℤ 1, V) (fun _ : Fin 1 => resM K h (s j)) (fun _ => ![c₀, c₁] j) =
        ![c₀, c₁] j • resM K h (s j) := by
      simp [Fintype.linearCombination_apply]
    rw [e₁, kernel_ι_app_smul_resM_s, e]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · have r₀ : ratioOn V 0 h 0 = 1 := ratioOn_self
      rw [r₀, mul_one] at h₁ ⊢
      simp [h₁]
    · have r₁ : ratioOn V 1 h 1 = 1 := ratioOn_self
      rw [r₁, mul_one] at h₁ ⊢
      simp [h₁]
def t : ∀ j : Fin 2, Γ(E, chart ℤ 1 j) := Fin.cons (eV _ 1) (Fin.cons (-eV _ 0) finZeroElim)
theorem quotMap_app_t_eq_chartSec (j : Fin 2) : quotMap.app _ (t j) = LB.chartSec (O1_isLB ℤ 1) j := by
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · exact (quotMap_eV _ 1).trans (resM_X' 0)
  · refine (map_neg _ _).trans ((congrArg (- ·) (quotMap_eV _ 0)).trans ?_)
    refine Eq.trans ?_ (resM_X' 1)
    rw [← map_neg]
    exact congrArg _ (neg_neg _)
def grIso₀ {X : Scheme.{0}} (S : ShortComplex X.Modules) (hS : S.ShortExact) (h₁ : IsVB S.X₁ 1)
    (h₂ : IsVB S.X₂ 2) (h₃ : IsVB S.X₃ 1) : (flagOfShortExact S hS h₁ h₂ h₃).gr 0 ≅ S.X₁ :=
  cokernelZeroIsoTarget
def grIso₁ {X : Scheme.{0}} (S : ShortComplex X.Modules) (hS : S.ShortExact) (h₁ : IsVB S.X₁ 1)
    (h₂ : IsVB S.X₂ 2) (h₃ : IsVB S.X₃ 1) : (flagOfShortExact S hS h₁ h₂ h₃).gr 1 ≅ S.X₃ :=
  (colimit.isColimit _).coconePointUniqueUpToIso hS.gIsCokernel
theorem π_grIso₁ : flag.π 1 ≫ (grIso₁ seq seq_shortExact isVB_seq₁ (isVB_freeModule_fin _ 2)
    (isVB_toMod (O1_isLB ℤ 1))).hom = quotMap :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom seq_shortExact.gIsCokernel WalkingParallelPair.one
theorem π_grIso₀ : flag.π 0 ≫ (grIso₀ seq seq_shortExact isVB_seq₁ (isVB_freeModule_fin _ 2)
    (isVB_toMod (O1_isLB ℤ 1))).hom = 𝟙 K :=
  by
  change cokernel.π (0 : (0 : (PSpace ℤ 1).Modules) ⟶ K) ≫ cokernelZeroIsoTarget.hom = 𝟙 K
  simp [cokernelZeroIsoTarget]
def adapt₁ (j : Fin 2) : VBExt.AdaptedChart (VMetric.stepSeq flag 1) 1 1 where
  U := chart ℤ 1 j
  e := fun _ => s j
  t := fun _ => t j
  he := isFrame_const_s j
  ht := by
    have := (isFrame_chartSec (O1_isLB ℤ 1) j).map_iso (grIso₁ seq seq_shortExact isVB_seq₁ (isVB_freeModule_fin _ 2)
      (isVB_toMod (O1_isLB ℤ 1))).inv
    have e : (VMetric.stepSeq flag 1).g = quotMap ≫ (grIso₁ seq seq_shortExact isVB_seq₁ (isVB_freeModule_fin _ 2)
      (isVB_toMod (O1_isLB ℤ 1))).inv := (Iso.eq_comp_inv _).2 π_grIso₁
    have e₂ : (VMetric.stepSeq flag 1).g.app (chart ℤ 1 j) (t j) = (grIso₁ seq seq_shortExact isVB_seq₁
        (isVB_freeModule_fin _ 2) (isVB_toMod (O1_isLB ℤ 1))).inv.app _ (LB.chartSec (O1_isLB ℤ 1) j) :=
      (congrArg (fun φ => φ.app _ (t j)) e).trans ((app_app _ _ _ _).symm.trans (congrArg _ (quotMap_app_t_eq_chartSec j)))
    simp only [e₂]
    exact this
theorem isFrame_zero {X : Scheme.{0}} {F : X.Modules} (hF : IsZero F) {U : X.Opens} (e : Fin 0 → Γ(F, U)) : IsFrame e := fun V _ => by
  have : Subsingleton Γ(F, V) := ⟨fun a b => by
    have : Mono (0 : F ⟶ F) := hF.mono _
    refine injective_app_of_mono (0 : F ⟶ F) V ?_
    simp⟩
  exact ⟨Function.injective_of_subsingleton _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
def adapt₀ (j : Fin 2) : VBExt.AdaptedChart (VMetric.stepSeq flag 0) 0 1 where
  U := chart ℤ 1 j
  e := Fin.elim0
  t := fun _ => s j
  he := isFrame_zero (isZero_zero _) _
  ht := by
    have := (isFrame_const_s j).map_iso (grIso₀ seq seq_shortExact isVB_seq₁ (isVB_freeModule_fin _ 2)
      (isVB_toMod (O1_isLB ℤ 1))).inv
    have e : (VMetric.stepSeq flag 0).g = 𝟙 K ≫ (grIso₀ seq seq_shortExact isVB_seq₁ (isVB_freeModule_fin _ 2)
      (isVB_toMod (O1_isLB ℤ 1))).inv := (Iso.eq_comp_inv _).2 π_grIso₀
    have e₂ : (VMetric.stepSeq flag 0).g.app (chart ℤ 1 j) (s j) = (grIso₀ seq seq_shortExact isVB_seq₁
        (isVB_freeModule_fin _ 2) (isVB_toMod (O1_isLB ℤ 1))).inv.app _ (s j) :=
      (congrArg (fun φ => φ.app _ (s j)) e).trans ((app_app _ _ _ _).symm.trans rfl)
    simp only [e₂]
    exact this
abbrev stdH : HermVB (PSpace.str ℤ 1) 2 := HermVB.std (PSpace.str ℤ 1) 2
variable {σ : ℤ →+* ℂ}
abbrev metE (σ : ℤ →+* ℂ) : Met (PSpace.str ℤ 1) σ E 2 := stdH.h.met σ
abbrev cE : Chart E 2 := ⟨⊤, _, isFrame_freeFrame (PSpace ℤ 1) (Fin 2)⟩
def nsqV (j : Fin 2) (y : CxPts (PSpace.str ℤ 1) σ) : ℂ :=
  ev _ σ _ (ratio ℤ 1 j 0) y * starRingEnd ℂ (ev _ σ _ (ratio ℤ 1 j 0) y) +
    ev _ σ _ (ratio ℤ 1 j 1) y * starRingEnd ℂ (ev _ σ _ (ratio ℤ 1 j 1) y)
def ipVT (j : Fin 2) (y : CxPts (PSpace.str ℤ 1) σ) : ℂ :=
  (![ev _ σ _ (ratio ℤ 1 0 1) y, -ev _ σ _ (ratio ℤ 1 1 0) y] : Fin 2 → ℂ) j
end GlobalTheory.TautFlag


