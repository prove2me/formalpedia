-- Prove2me | Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsEffAddNsmulDiv
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsEffAddNsmulDiv
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:15:18.537959+00:00
-- url     : https://prove2.me/theorems/64f02dc8-f199-5fd3-b818-46ab78a61c71
-- title:
--   Exists Is Eff Add Nsmul Div
-- statement:
--   Definitions and structural lemmas for Exists Is Eff Add Nsmul Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsEffAddNsmulDiv.lean

import Mathlib
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsRetractTensorTriple
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_e9.hex_34.Thm_GlobalTheory_Cartier_IsRegularFn_app_of_flat
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_b6.hex_65.Thm_GlobalTheory_Cartier_SecMaps_isRegularSec
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_Cartier_ext_germK
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_12.hex_73.Thm_GlobalTheory_Cartier_isRegularFn_iff_germ
import Theorems.hex_25.hex_89.Thm_GlobalTheory_Cartier_isRegularSec_of_ne_zero
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c8.hex_53.Thm_GlobalTheory_EffCartierData_associated_of_idealSheaf_eq
import Theorems.hex_2e.hex_1c.Thm_GlobalTheory_EffCartierData_effCartier_idealSheaf
import Theorems.hex_d0.hex_07.Thm_GlobalTheory_EffCartierData_eq_idealSheaf
import Theorems.hex_b1.hex_10.Thm_GlobalTheory_EffCartierData_exists_idealSheaf_eq
import Theorems.hex_d8.hex_18.Thm_GlobalTheory_EffCartierData_idealSheaf_add
import Theorems.hex_24.hex_c9.Thm_GlobalTheory_EffCartierData_idealSheaf_zero
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_EffCartierData_keepsRegular_iff_effCartier
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_EffCartierData_keepsRegular_of_notMem_support
import Theorems.hex_7d.hex_06.Thm_GlobalTheory_EffCartierData_lbIso_add
import Theorems.hex_eb.hex_6d.Thm_GlobalTheory_EffCartierData_lbIso_of_idealSheaf_eq
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_EffCartierData_lb_principal
import Theorems.hex_7e.hex_79.Thm_GlobalTheory_EffCartierData_pull_add
import Theorems.hex_d6.hex_9c.Thm_GlobalTheory_EffCartierData_resG_add_f
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
import Theorems.hex_ba.hex_fa.Thm_GlobalTheory_IsArithVar_isNoetherian
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_88.hex_55.Thm_GlobalTheory_IsMulBy_exists_cokernel_iso
import Theorems.hex_1a.hex_cd.Thm_GlobalTheory_IsMulBy_injective_app_iff
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_54.hex_59.Thm_GlobalTheory_Models_flat_projSpace
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_ProjSpace_IsCoordFamily_exists_mem
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_c8.hex_b9.Thm_GlobalTheory_QCoh_Qcqs_exists_pow_smul_eq_res_of_qcqs
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_QCoh_mem_support_iff
import Theorems.hex_1d.hex_ad.Thm_GlobalTheory_QCoh_mono_of_locally_app_injective
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_c5.hex_4c.Thm_GlobalTheory_QCoh_support_eq_of_iso
import Theorems.hex_ea.hex_ee.Thm_GlobalTheory_QCoh_topologicalKrullDim_eq_bot_iff
import Theorems.hex_75.hex_16.Thm_GlobalTheory_QCoh_topologicalKrullDim_mono
import Theorems.hex_d6.hex_41.Thm_GlobalTheory_Retract_exists_affine_le
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_d6.hex_fc.Thm_GlobalTheory_Retract_isProper
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_Twist_isQuasicoherent_twist
import Theorems.hex_09.hex_66.Thm_GlobalTheory_Twist_preservesFiniteColimits_twistFunctor
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_e6.hex_9c.Thm_GlobalTheory_Vert_chiLenPic_congr
import Theorems.hex_d5.hex_9c.Thm_GlobalTheory_Vert_chiLenPic_shortExact
import Theorems.hex_7c.hex_02.Thm_GlobalTheory_Vert_chiLenPic_twist
import Theorems.hex_ce.hex_a1.Thm_GlobalTheory_Vert_diffVanish_chiLenPic
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_Vert_finiteLenTwists_of_support
import Theorems.hex_1d.hex_60.Thm_GlobalTheory_Vert_firstChernPic_class
import Theorems.hex_9a.hex_0a.Thm_GlobalTheory_Vert_picForm_eq_add
import Theorems.hex_b6.hex_22.Thm_GlobalTheory_Vert_smallPicEquiv_smallCls
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_85.hex_eb.Thm_GlobalTheory_cutHom_app
import Theorems.hex_dd.hex_7c.Thm_GlobalTheory_ideal_secIdeal
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_10.hex_ad.Thm_GlobalTheory_isMulBy_cutHom
import Theorems.hex_59.hex_fc.Thm_GlobalTheory_isNoetherian_of_isProjOver
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_3d.hex_db.Thm_GlobalTheory_support_cut_eq_inter
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_2c.hex_cb.Thm_GlobalTheory_topologicalKrullDim_add_one_le
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_bc.hex_46.Thm_GlobalTheory_topologicalKrullDim_le_of_forall_exists_isOpen
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_02.hex_c7.Thm_P2M_GlobalTheory_surjective_and_ker_unitToPush_subscheme__72f50cff12e4
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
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
attribute [local simp] GlobalTheory.Vert.firstChernPic_class
attribute [local simp] GlobalTheory.Vert.smallPicEquiv_smallCls
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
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
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory.Cartier (IsRegularFn IsRegularSec SecMaps germ_resG ext_germK)
namespace GlobalTheory.Vert
theorem shortExact_cokernel_comp {C : Type*} [Category C] [Abelian C] {A B E : C} (f : A ⟶ B)
    (g : B ⟶ E) [Mono g] : (kernelCokernelCompSequence.snakeInput f g).L₃.ShortExact where
  exact := (kernelCokernelCompSequence.snakeInput f g).L₃_exact
  mono_f := (kernelCokernelCompSequence.snakeInput f g).L₂'_exact.mono_g
    ((isZero_kernel_of_mono g).eq_of_src _ _)
  epi_g :=
    have : Epi (kernelCokernelCompSequence.snakeInput f g).L₂.g :=
      inferInstanceAs (Epi (biprod.snd : B ⊞ E ⟶ E))
    (kernelCokernelCompSequence.snakeInput f g).epi_L₃_g
section Divisor
variable {X : Scheme.{0}}
def divMod (I : X.IdealSheafData) : X.Modules :=
  (Scheme.Modules.pushforward I.subschemeι).obj (structureModule I.subscheme)
variable (D D' : EffCartierData X)
theorem secIdeal_canonical :
    ThickeningDetermines.secIdeal D.isLB_lb D.canonical = D.idealSheaf :=
  D.eq_idealSheaf fun x =>
    have ⟨i, hi⟩ := D.exists_mem x
    have ⟨W, hx, hW⟩ := EffCartierData.exists_affine_le hi
    ⟨W, i, hW, hx, ideal_secIdeal D.isLB_lb D.canonical W i hW⟩
theorem nonempty_cokernel_iso {G : X.Modules} [G.IsQuasicoherent] {φ : G ⟶ structureModule X}
    (h : IsMulBy φ D.canonical) : Nonempty (cokernel φ ≅ divMod D.idealSheaf) := by
  rw [← secIdeal_canonical]
  exact ⟨(h.exists_cokernel_iso D.isLB_lb _ (surjective_and_ker_unitToPush_subschemeι _)).choose⟩
theorem nonempty_cut_iso :
    Nonempty (cut (structureModule X) D.isLB_lb D.canonical ≅ divMod D.idealSheaf) :=
  have := Twist.isQuasicoherent_twist (F := structureModule X) (Twist.isLB_lbZPow D.isLB_lb (-1))
  nonempty_cokernel_iso D (isMulBy_cutHom _ _ _)
instance mono_cutHom_canonical : Mono (cutHom (structureModule X) D.isLB_lb D.canonical) :=
  mono_of_locally_app_injective _ fun W x hx =>
    have ⟨i, hi⟩ := D.exists_mem x
    ⟨W ⊓ D.U i, ⟨hx, hi⟩, inf_le_left,
      ((isMulBy_cutHom _ D.isLB_lb D.canonical).injective_app_iff i inf_le_right).2
        fun _ _ h => (mul_cancel_left_mem_nonZeroDivisors (D.regular i _ inf_le_right)).1 h⟩
instance isFiniteQC_divMod : IsFiniteQC (divMod D.idealSheaf) :=
  (nonempty_cut_iso D).elim fun e => .of_iso e
theorem support_divMod : support (divMod D.idealSheaf) = D.idealSheaf.support := by
  obtain ⟨e⟩ := nonempty_cut_iso D
  rw [← support_eq_of_iso e, support_cut_eq_inter, support_structureModule, Set.univ_inter,
    secIdeal_canonical]
theorem exists_shortExact_add : ∃ S : ShortComplex X.Modules, S.ShortExact ∧
    Nonempty (S.X₁ ≅ twistZ (divMod D.idealSheaf) D'.lb (-1)) ∧
    Nonempty (S.X₂ ≅ divMod (D.idealSheaf * D'.idealSheaf)) ∧
    Nonempty (S.X₃ ≅ divMod D'.idealSheaf) := by
  have hM := Twist.isLB_lbZPow D'.isLB_lb (-1)
  let a := Twist.map (lbZPow D'.lb (-1)) (cutHom (structureModule X) D.isLB_lb D.canonical)
  let b := cutHom (structureModule X) D'.isLB_lb D'.canonical
  have := Twist.preservesFiniteColimits_twistFunctor hM
  refine ⟨_, shortExact_cokernel_comp a b, (nonempty_cut_iso D).map fun e =>
    (PreservesCokernel.iso (twistFunctor _) _).symm ≪≫ (twistFunctor _).mapIso e, ?_,
    nonempty_cut_iso D'⟩
  rw [← D.idealSheaf_add]
  have := Twist.isQuasicoherent_twist (F := structureModule X) (Twist.isLB_lbZPow D.isLB_lb (-1))
  have := Twist.isQuasicoherent_twist (F := twistZ (structureModule X) D.lb (-1)) hM
  refine nonempty_cokernel_iso (D.add D') fun p V h => ⟨(Twist.zchartEquiv D'.isLB_lb (-1) p.2
    (h.trans inf_le_right)).trans (Twist.zchartEquiv D.isLB_lb (-1) p.1 (h.trans inf_le_left)),
    fun t => ?_⟩
  have e : Twist.zchartEquiv D'.isLB_lb (-1) p.2 (h.trans inf_le_right) (a.app V t) =
      (cutHom (structureModule X) D.isLB_lb D.canonical).app V
        (Twist.zchartEquiv D'.isLB_lb (-1) p.2 (h.trans inf_le_right) t) :=
    Twist.chartEquiv_map_app hM _ _ _ t
  change b.app V (a.app V t) = resG X h ((D.add D').f (p.1, p.2)) • _
  rw [cutHom_app _ _ _ p.2 (h.trans inf_le_right), e, cutHom_app _ _ _ p.1 (h.trans inf_le_left),
    smul_smul, mul_comm]
  exact congrArg (· • _) (D.resG_add_f D' p.1 p.2 h).symm
theorem idealSheaf_eq_of_germ
    (h : ∀ (x : X) (i : D.ι) (j : D'.ι) (hi : x ∈ D.U i) (hj : x ∈ D'.U j),
      Associated ((X.presheaf.germ _ x hi).hom (D.f i)) ((X.presheaf.germ _ x hj).hom (D'.f j))) :
    D.idealSheaf = D'.idealSheaf := by
  ext W a
  rw [EffCartierData.idealSheaf, EffCartierData.idealSheaf, EffCartierData.mem_locIdeal_iff,
    EffCartierData.mem_locIdeal_iff]
  refine ⟨fun H j x hx hj => ?_, fun H i x hx hi => ?_⟩
  · obtain ⟨i, hi⟩ := D.exists_mem x
    exact (h x i j hi hj).symm.dvd.trans (H i x hx hi)
  · obtain ⟨j, hj⟩ := D'.exists_mem x
    exact (h x i j hi hj).dvd.trans (H j x hx hj)
theorem germ_add_f (x : X) (p : (D.add D').ι) (h : x ∈ (D.add D').U p) :
    (X.presheaf.germ _ x h).hom ((D.add D').f p) =
      (X.presheaf.germ _ x h.1).hom (D.f p.1) * (X.presheaf.germ _ x h.2).hom (D'.f p.2) :=
  (map_mul _ _ _).trans (congrArg₂ (· * ·) (germ_resG _ _ _ _) (germ_resG _ _ _ _))
theorem idealSheaf_mul_left_cancel {E D D' : EffCartierData X}
    (h : E.idealSheaf * D.idealSheaf = E.idealSheaf * D'.idealSheaf) :
    D.idealSheaf = D'.idealSheaf := by
  rw [← E.idealSheaf_add, ← E.idealSheaf_add] at h
  refine idealSheaf_eq_of_germ D D' fun x i j hi hj => ?_
  obtain ⟨k, hk⟩ := E.exists_mem x
  obtain ⟨u, hu⟩ := (EffCartierData.associated_of_idealSheaf_eq _ _ h (k, j) (k, i)).map
    (X.presheaf.germ _ x (show x ∈ E.U k ⊓ D'.U j ⊓ (E.U k ⊓ D.U i) from ⟨⟨hk, hj⟩, hk, hi⟩)).hom
  refine ⟨u, (mul_cancel_left_mem_nonZeroDivisors
    (Cartier.isRegularFn_iff_germ.1 (E.regular k) x hk)).1 ?_⟩
  rw [← mul_assoc]
  exact (congrArg (· * _) ((germ_resG _ _ _ _).trans (germ_add_f E D x (k, i) ⟨hk, hi⟩))).symm.trans
    (hu.trans ((germ_resG _ _ _ _).trans (germ_add_f E D' x (k, j) ⟨hk, hj⟩)))
theorem le_basicOpen_of_isUnit {U V : X.Opens} (h : V ≤ U) {a : Γ(X, U)}
    (ha : IsUnit (resG X h a)) : V ≤ X.basicOpen a := by
  rw [← X.basicOpen_of_isUnit ha]
  exact (X.basicOpen_res a (homOfLE h).op).le.trans inf_le_right
end Divisor
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
structure Model (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] where

  X : Scheme.{0}

  str : X ⟶ Sp O

  [isIntegral : IsIntegral X]

  isProjOver : IsProjOver str

  [flat : Flat str]
attribute [instance] Model.isIntegral Model.flat
theorem topologicalKrullDim_pspace (N : ℕ) :
    topologicalKrullDim (PSpace O N) = (N + 1 : ℕ) := by
  have hc : ∀ i, topologicalKrullDim (ProjSpace.chart O N i : Set (PSpace O N)) = (N + 1 : ℕ) :=
    fun i => by
      rw [topologicalKrullDim_eq_of_isEmbedding (ProjSpace.chartι O N i).isOpenEmbedding.isEmbedding
        (congrArg SetLike.coe (ProjSpace.opensRange_chartι O N i))]
      refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim
        (R := MvPolynomial {j // j ≠ i} O)).trans ?_
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, IsDiscreteValuationRing.ringKrullDim_eq_one]
      simp [add_comm]
  refine le_antisymm (topologicalKrullDim_le_of_forall_exists_isOpen fun x => ?_)
    ((hc 0).ge.trans (topologicalKrullDim_subspace_le _ _))
  obtain ⟨i, hi⟩ := ProjSpace.exists_mem_chart O N x
  exact ⟨_, (ProjSpace.chart O N i).isOpen, hi, (hc i).le⟩
namespace Model
variable {O} (Z Z₁ Z₂ : Model O)
instance algebraTop : Algebra O Γ(Z.X, ⊤) := algebraΓOfHom Z.str
abbrev const (g : O) : Γ(Z.X, ⊤) := algebraMap O Γ(Z.X, ⊤) g
theorem const_eq (g : O) : algebraMap O Γ(Z.X, ⊤) g =
    Z.str.appTop ((Scheme.ΓSpecIso (.of O)).inv g) := rfl
instance isNoetherian : AlgebraicGeometry.IsNoetherian Z.X :=
  isNoetherian_of_isProjOver Z.isProjOver
instance isProper : IsProper Z.str := (isProper_and_exists_isAmpleLB_of_isProjOver Z.isProjOver).1
theorem exists_isAmpleLB : ∃ A : LB Z.X, IsAmpleLB A :=
  (isProper_and_exists_isAmpleLB_of_isProjOver Z.isProjOver).2
def gen : Z.X.Opens :=
  Z.str ⁻¹ᵁ ⟨{closedPoint O}ᶜ, (IsLocalRing.isClosed_singleton_closedPoint O).isOpen_compl⟩
variable {Z} in

theorem mem_gen_iff_eq_bot {x : Z.X} : x ∈ Z.gen ↔ (Z.str x).asIdeal = ⊥ := by
  refine ⟨fun h => by_contra fun h' => h (PrimeSpectrum.ext
    (eq_maximalIdeal ((Z.str x).isPrime.isMaximal h'))), fun h h' => ?_⟩
  exact IsDiscreteValuationRing.not_a_field O ((congrArg PrimeSpectrum.asIdeal h').symm.trans h)
variable {Z} in

theorem mem_basicOpen_const {x : Z.X} {g : O} :
    x ∈ Z.X.basicOpen (Z.const g) ↔ g ∉ (Z.str x).asIdeal := by
  rw [const, const_eq, ← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  rfl
theorem gen_le_basicOpen {g : O} (hg : g ≠ 0) : Z.gen ≤ Z.X.basicOpen (Z.const g) :=
  fun _ hx => mem_basicOpen_const.2 (by rwa [mem_gen_iff_eq_bot.1 hx])
theorem gen_eq_basicOpen {g : O} (hg : g ≠ 0) (hm : g ∈ maximalIdeal O) :
    Z.gen = Z.X.basicOpen (Z.const g) :=
  (Z.gen_le_basicOpen hg).antisymm fun _ hx h => mem_basicOpen_const.1 hx (h ▸ hm)
theorem isUnit_const {g : O} (hg : g ≠ 0) {V : Z.X.Opens} (h : V ≤ Z.gen) :
    IsUnit (resG Z.X (le_top : V ≤ ⊤) (Z.const g)) := by
  rw [← resG_resG (Z.X.basicOpen_le (Z.const g)) (h.trans (Z.gen_le_basicOpen hg))]
  exact (Z.X.toRingedSpace.isUnit_res_basicOpen _).map _
theorem isRegularFn_const {g : O} (hg : g ≠ 0) : IsRegularFn (Z.const g) :=
  (EffCartierData.isRegularFn_spec (mem_nonZeroDivisors_of_ne_zero hg)).app_of_flat Z.str
theorem genericPoint_mem_gen : genericPoint Z.X ∈ Z.gen := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [Z.gen_eq_basicOpen hϖ.ne_zero hϖ.not_isUnit]
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 (mt (basicOpen_eq_bot_iff _).1
    (Z.isRegularFn_const hϖ.ne_zero).ne_zero)
  exact VB.genericPoint_mem hx
theorem exists_notMem_gen : ∃ x : Z.X, x ∉ Z.gen := by
  obtain ⟨x, hx⟩ := (specializes_closedPoint (Z.str (genericPoint Z.X))).mem_closed
    Z.str.isClosedMap.isClosed_range ⟨_, rfl⟩
  exact ⟨x, fun h => h hx⟩
theorem dim_special_add_one_le :
    topologicalKrullDim ((Z.gen : Set Z.X)ᶜ : Set Z.X) + 1 ≤ topologicalKrullDim Z.X := by
  have := topologicalKrullDim_add_one_le Z.gen.isOpen.isClosed_compl isClosed_univ
    fun x _ => ⟨genericPoint Z.X, trivial, not_not.2 Z.genericPoint_mem_gen,
      genericPoint_specializes x⟩
  rwa [topologicalKrullDim_eq_of_isEmbedding Topology.IsEmbedding.id Set.range_id] at this
theorem exists_dim_eq : ∃ d : ℕ, topologicalKrullDim Z.X = (d + 1 : ℕ) := by
  obtain ⟨N, i, _, -⟩ := Z.isProjOver
  have h₁ := i.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans_eq
    (topologicalKrullDim_pspace O N)
  have h₂ := Z.dim_special_add_one_le
  have h₃ : topologicalKrullDim ((Z.gen : Set Z.X)ᶜ : Set Z.X) ≠ ⊥ :=
    mt topologicalKrullDim_eq_bot_iff.1 (not_isEmpty_iff.2 (nonempty_subtype.2 Z.exists_notMem_gen))
  generalize topologicalKrullDim Z.X = a at *
  generalize topologicalKrullDim ((Z.gen : Set Z.X)ᶜ : Set Z.X) = b at *
  lift b to ℕ∞ using h₃
  have h₄ : (1 : WithBot ℕ∞) ≤ a := le_trans (by exact_mod_cast le_add_self) h₂
  lift a to ℕ∞ using by rintro rfl; simp at h₄
  lift a to ℕ using by rintro rfl; exact absurd h₁ (by exact_mod_cast (ENat.natCast_lt_top _).not_ge)
  have : 1 ≤ a := by exact_mod_cast h₄
  exact ⟨a - 1, by rw [Nat.sub_add_cancel this]; rfl⟩
def relDim : ℕ := Z.exists_dim_eq.choose
theorem dim_eq : topologicalKrullDim Z.X = (Z.relDim + 1 : ℕ) := Z.exists_dim_eq.choose_spec
variable {Z} in

theorem relDim_eq_iff {d : ℕ} : Z.relDim = d ↔ topologicalKrullDim Z.X = (d + 1 : ℕ) := by
  rw [dim_eq]
  exact ⟨fun h => h ▸ rfl, fun h => Nat.succ_injective (by exact_mod_cast h)⟩
theorem dim_special_le : topologicalKrullDim ((Z.gen : Set Z.X)ᶜ : Set Z.X) ≤ Z.relDim :=
  ENat.WithBot.add_le_add_one_right_iff.1 (Z.dim_special_add_one_le.trans_eq Z.dim_eq)
variable (O) in

def projSpace (N : ℕ) : Model O where
  X := PSpace O N
  str := PSpace.str O N
  isIntegral := ProjSpace.isIntegral_of_isDomain O N
  isProjOver := ⟨N, 𝟙 _, inferInstance, Category.id_comp _⟩
  flat := Models.flat_projSpace O N
@[simp] theorem relDim_projSpace (N : ℕ) : (projSpace O N).relDim = N :=
  relDim_eq_iff.2 (topologicalKrullDim_pspace O N)
structure Hom (Z₁ Z : Model O) where

  f : Z₁.X ⟶ Z.X

  comp_str : f ≫ Z.str = Z₁.str

  [surjective : Surjective f]
attribute [instance] Hom.surjective
def Hom.id : Hom Z Z := ⟨𝟙 _, Category.id_comp _⟩
def Hom.comp {Z Z₁ Z₂ : Model O} (g : Hom Z₂ Z₁) (f : Hom Z₁ Z) : Hom Z₂ Z :=
  ⟨g.f ≫ f.f, by rw [Category.assoc, f.comp_str, g.comp_str]⟩
section Over
variable {Z Z₁} {f : Z₁.X ⟶ Z.X} (hf : f ≫ Z.str = Z₁.str)
include hf
theorem preimage_gen : f ⁻¹ᵁ Z.gen = Z₁.gen := by
  rw [gen, ← Scheme.Hom.comp_preimage, hf]; rfl
theorem appTop_const (g : O) : f.appTop (Z.const g) = Z₁.const g := by
  rw [const, const, const_eq, const_eq, ← hf, Scheme.Hom.comp_appTop]; rfl
end Over
def IsVertical (F : Z.X.Modules) : Prop := ∀ x ∈ support F, x ∉ Z.gen
variable {Z} {F G : Z.X.Modules}
theorem IsVertical.suppDim_lt (h : Z.IsVertical F) : suppDim F < (Z.relDim + 1 : ℕ) :=
  ((topologicalKrullDim_mono h).trans Z.dim_special_le).trans_lt
    (by exact_mod_cast Z.relDim.lt_succ_self)
theorem IsVertical.finiteLenTwists [IsFiniteQC F] (h : Z.IsVertical F) : FiniteLenTwists O F :=
  have ⟨_, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  finiteLenTwists_of_support Z.const_eq Z.isProjOver h.suppDim_lt hϖ.ne_zero
    (Z.gen_eq_basicOpen hϖ.ne_zero hϖ.not_isUnit ▸ h)
theorem IsVertical.diffVanish [IsFiniteQC F] (h : Z.IsVertical F) :
    DiffVanish (Z.relDim + 1) (chiLenPic O F) :=
  have ⟨_, hA⟩ := Z.exists_isAmpleLB
  diffVanish_chiLenPic hA h.finiteLenTwists h.suppDim_lt
def IsVertical.deg [IsFiniteQC F] (h : Z.IsVertical F) : PicSym Z.X →ₗ[ℚ] ℚ := picForm h.diffVanish
end Model
namespace Model
variable {O} (Z Z₁ : Model O)
def effVert : Submonoid Z.X.IdealSheafData where
  carrier := {I | FinalTheorems.EffCartier I ∧ ∀ x ∈ I.support, x ∉ Z.gen}
  one_mem' := ⟨(EffCartierData.idealSheaf_zero (X := Z.X)).subst
    (EffCartierData.zero _).effCartier_idealSheaf, fun x hx => by
      rw [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top] at hx
      exact hx.elim⟩
  mul_mem' := fun {I J} hI hJ => by
    obtain ⟨D, rfl⟩ := EffCartierData.exists_idealSheaf_eq hI.1
    obtain ⟨D', rfl⟩ := EffCartierData.exists_idealSheaf_eq hJ.1
    exact ⟨D.idealSheaf_add D' ▸ (D.add D').effCartier_idealSheaf,
      fun x hx => Or.elim hx (hI.2 x) (hJ.2 x)⟩
variable {Z}
def effData (I : Z.effVert) : EffCartierData Z.X :=
  (EffCartierData.exists_idealSheaf_eq I.2.1).choose
@[simp] theorem idealSheaf_effData (I : Z.effVert) : (effData I).idealSheaf = I.1 :=
  (EffCartierData.exists_idealSheaf_eq I.2.1).choose_spec
def effMk (D : EffCartierData Z.X) (h : ∀ i, Z.gen ⊓ D.U i ≤ Z.X.basicOpen (D.f i)) : Z.effVert :=
  ⟨D.idealSheaf, D.effCartier_idealSheaf, fun x hx hg =>
    have ⟨i, hi⟩ := D.exists_mem x
    (D.mem_support_iff i hi).1 hx (h i ⟨hg, hi⟩)⟩
theorem le_basicOpen_effData (I : Z.effVert) (i : (effData I).ι) :
    Z.gen ⊓ (effData I).U i ≤ Z.X.basicOpen ((effData I).f i) := fun x hx =>
  by_contra fun h => I.2.2 x (idealSheaf_effData I ▸ ((effData I).mem_support_iff i hx.2).2 h) hx.1
instance : IsCancelMul Z.effVert :=
  have : IsLeftCancelMul Z.effVert := ⟨fun E D D' h => Subtype.ext <| by
    rw [← idealSheaf_effData, ← idealSheaf_effData]
    refine idealSheaf_mul_left_cancel (E := effData E) ?_
    simp only [idealSheaf_effData]
    exact congrArg Subtype.val h⟩
  CommMagma.IsLeftCancelMul.toIsCancelMul _
instance (I : Z.effVert) : IsFiniteQC (divMod I.1) := idealSheaf_effData I ▸ isFiniteQC_divMod _
theorem isVertical_divMod (I : Z.effVert) : Z.IsVertical (divMod I.1) := fun x hx =>
  I.2.2 x (by rwa [← idealSheaf_effData, support_divMod, idealSheaf_effData] at hx)
def effCls (I : Z.effVert) : Pic Z.X := cls _ (effData I).isLB_lb
theorem effCls_eq {I : Z.effVert} {D : EffCartierData Z.X} (h : D.idealSheaf = I.1) :
    effCls I = cls _ D.isLB_lb :=
  (cls_eq_iff _ _).2 (EffCartierData.lbIso_of_idealSheaf_eq _ _ ((idealSheaf_effData I).trans h.symm))
theorem effCls_mul (I J : Z.effVert) : effCls (I * J) = effCls I + effCls J := by
  have h := (cls_eq_iff (effData J).isLB_lb (Semi.LB.isLB_div ((effData I).add (effData J)).isLB_lb
    (effData I).isLB_lb)).2 ((effData I).lbIso_add (effData J))
  rw [cls_div ((effData I).add (effData J)).isLB_lb (effData I).isLB_lb] at h
  rw [effCls_eq (D := (effData I).add (effData J)) (by simp [EffCartierData.idealSheaf_add]),
    effCls, effCls, h, add_sub_cancel]
def effDeg (I : Z.effVert) : PicSym Z.X →ₗ[ℚ] ℚ := (isVertical_divMod I).deg
theorem effDeg_mul (I J : Z.effVert) : effDeg (I * J) = effDeg I + effDeg J := by
  obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_shortExact_add (effData I) (effData J)
  simp only [idealSheaf_effData] at e₁ e₂ e₃
  have hM := Twist.isLB_lbZPow (effData J).isLB_lb (-1)
  refine picForm_eq_add (isVertical_divMod (I * J)).diffVanish (isVertical_divMod I).diffVanish
    (isVertical_divMod J).diffVanish (cls _ hM) fun c => ?_
  have := chiLenPic_shortExact hS (((isVertical_divMod I).finiteLenTwists.twist hM).of_iso e₁.symm)
    ((isVertical_divMod J).finiteLenTwists.of_iso e₃.symm)
  rw [chiLenPic_congr O e₁, chiLenPic_congr O e₂, chiLenPic_congr O e₃] at this
  exact (congrFun this c).trans (congrArg (· + _) (chiLenPic_twist O _ hM c))
variable (Z) in

abbrev VDivZ : Type := Algebra.GrothendieckAddGroup (Additive Z.effVert)
def ofEff (I : Z.effVert) : Z.VDivZ := Algebra.GrothendieckAddGroup.of (Additive.ofMul I)
theorem ofEff_mul (I J : Z.effVert) : ofEff (I * J) = ofEff I + ofEff J :=
  map_add Algebra.GrothendieckAddGroup.of (Additive.ofMul I) (Additive.ofMul J)
@[simp] theorem ofEff_one : ofEff (1 : Z.effVert) = 0 := map_zero Algebra.GrothendieckAddGroup.of
def IsEff (D : Z.VDivZ) : Prop := ∃ I, ofEff I = D
def vLift {A : Type*} [AddCommGroup A] (f : Z.effVert → A) (h : ∀ I J, f (I * J) = f I + f J) :
    Z.VDivZ →+ A :=
  Algebra.GrothendieckAddGroup.lift (AddMonoidHom.mk' (fun I => f I.toMul) h)
@[simp] theorem vLift_ofEff {A : Type*} [AddCommGroup A] (f : Z.effVert → A)
    (h : ∀ I J, f (I * J) = f I + f J) (I : Z.effVert) : vLift f h (ofEff I) = f I :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
    (AddMonoidHom.mk' (fun I : Additive Z.effVert => f I.toMul) h)) (Additive.ofMul I)
variable (Z)
def vCls : Z.VDivZ →+ Pic Z.X := vLift effCls effCls_mul
def vDeg : Z.VDivZ →+ (PicSym Z.X →ₗ[ℚ] ℚ) := vLift effDeg effDeg_mul
variable {Z} in

@[simp] theorem vCls_ofEff (I : Z.effVert) : Z.vCls (ofEff I) = effCls I := vLift_ofEff _ _ I
variable {Z} in

@[simp] theorem vDeg_ofEff (I : Z.effVert) : Z.vDeg (ofEff I) = effDeg I := vLift_ofEff _ _ I
def effConst (g : O) (hg : g ≠ 0) : Z.effVert :=
  effMk (.principal (Z.const g) (Z.isRegularFn_const hg))
    fun _ => inf_le_left.trans (Z.gen_le_basicOpen hg)
def div (g : O) (hg : g ≠ 0) : Z.VDivZ := ofEff (Z.effConst g hg)
@[simp] theorem vCls_div (g : O) (hg : g ≠ 0) : Z.vCls (Z.div g hg) = 0 := by
  rw [div, vCls_ofEff, effCls_eq (D := .principal (Z.const g) (Z.isRegularFn_const hg)) rfl]
  simp only [EffCartierData.lb_principal]
  rfl
section Pull
variable {Z Z₁} {f : Z₁.X ⟶ Z.X} (hf : f ≫ Z.str = Z₁.str)
include hf
theorem keepsRegular {I : Z.effVert} {D : EffCartierData Z.X} (h : D.idealSheaf = I.1) :
    D.KeepsRegular f :=
  D.keepsRegular_of_notMem_support f (y := genericPoint Z₁.X) fun hx =>
    I.2.2 _ (h ▸ hx) ((preimage_gen hf).ge Z₁.genericPoint_mem_gen)
def effPull (I : Z.effVert) : Z₁.effVert :=
  ⟨I.1.comap f, idealSheaf_effData I ▸ ((effData I).keepsRegular_iff_effCartier f).1
    (keepsRegular hf (idealSheaf_effData I)), fun x hx h => by
      rw [Scheme.IdealSheafData.support_comap] at hx
      exact I.2.2 _ hx ((preimage_gen hf).ge h)⟩
theorem effPull_mul (I J : Z.effVert) : effPull hf (I * J) = effPull hf I * effPull hf J := by
  refine Subtype.ext ?_
  have hI := keepsRegular hf (idealSheaf_effData I)
  have hJ := keepsRegular hf (idealSheaf_effData J)
  change (I.1 * J.1).comap f = I.1.comap f * J.1.comap f
  rw [← idealSheaf_effData I, ← idealSheaf_effData J, ← EffCartierData.idealSheaf_add,
    ← EffCartierData.idealSheaf_pull _ f (hI.add hJ), EffCartierData.pull_add _ _ f hI hJ,
    EffCartierData.idealSheaf_add, EffCartierData.idealSheaf_pull, EffCartierData.idealSheaf_pull]
def vPull : Z.VDivZ →+ Z₁.VDivZ :=
  vLift (fun I => ofEff (effPull hf I)) fun I J => by rw [effPull_mul, ofEff_mul]
@[simp] theorem vPull_ofEff (I : Z.effVert) : vPull hf (ofEff I) = ofEff (effPull hf I) :=
  vLift_ofEff _ _ I
@[simp] theorem vPull_div (g : O) (hg : g ≠ 0) : vPull hf (Z.div g hg) = Z₁.div g hg := by
  rw [div, vPull_ofEff]
  refine congrArg ofEff (Subtype.ext ((EffCartierData.idealSheaf_pull _ f
    (keepsRegular hf (I := Z.effConst g hg) rfl)).symm.trans
      (idealSheaf_eq_of_germ _ _ fun x i j hi hj => ?_)))
  exact Associated.of_eq (congrArg _ (appTop_const hf g))
end Pull
end Model
variable {O} in

structure VertDiv (Z : Model O) where

  M : LB Z.X

  isLB : M.IsLB

  t : Γ(toMod M, Z.gen)

  isUnit : ∀ i, IsUnit (coord t i)
namespace VertDiv
open Model
variable {O} {Z : Model O} (P P' P'' : VertDiv Z)
def eqn (i : P.M.ι) {W : Z.X.Opens} (h : W ≤ Z.gen ⊓ P.M.U i) : Γ(Z.X, W) :=
  resG Z.X h (coord P.t i)
theorem isUnit_eqn (i : P.M.ι) {W : Z.X.Opens} (h : W ≤ Z.gen ⊓ P.M.U i) : IsUnit (P.eqn i h) :=
  (P.isUnit i).map _
@[simp] theorem resG_eqn (i : P.M.ι) {W W' : Z.X.Opens} (h : W ≤ Z.gen ⊓ P.M.U i) (h' : W' ≤ W) :
    resG Z.X h' (P.eqn i h) = P.eqn i (h'.trans h) := resG_resG _ _ _
theorem eqn_rel (i j : P.M.ι) {W : Z.X.Opens} (hi : W ≤ Z.gen ⊓ P.M.U i)
    (hj : W ≤ Z.gen ⊓ P.M.U j) (hij : W ≤ P.M.U i ⊓ P.M.U j) :
    P.eqn i hi = resG Z.X hij (P.M.g i j : Γ(Z.X, P.M.U i ⊓ P.M.U j)) * P.eqn j hj :=
  LB.coord_rel P.t i j hi hj hij
theorem eqn_mul_rel (i j : P.M.ι) (i' j' : P'.M.ι) {W V : Z.X.Opens} (hi : W ≤ Z.gen ⊓ P.M.U i)
    (hj : W ≤ Z.gen ⊓ P.M.U j) (hi' : W ≤ Z.gen ⊓ P'.M.U i') (hj' : W ≤ Z.gen ⊓ P'.M.U j')
    (h : W ≤ V) (hij : V ≤ P.M.U i ⊓ P.M.U j) (hij' : V ≤ P'.M.U i' ⊓ P'.M.U j') :
    P.eqn i hi * P'.eqn i' hi' =
      resG Z.X h (res hij (P.M.g i j) * res hij' (P'.M.g i' j')).val *
        (P.eqn j hj * P'.eqn j' hj') := by
  rw [P.eqn_rel i j hi hj (h.trans hij), P'.eqn_rel i' j' hi' hj' (h.trans hij'), mul_mul_mul_comm,
    Units.val_mul, map_mul, val_res, val_res, resG_resG, resG_resG]
def ofUnits (M : LB Z.X) (hM : M.IsLB) (u : ∀ i, Γ(Z.X, Z.gen ⊓ M.U i))
    (hu : ∀ i, IsUnit (u i)) (h : u ∈ secOn M Z.gen) : VertDiv Z :=
  ⟨M, hM, LB.mkSec u h, hu⟩
variable (Z) in

def zero : VertDiv Z :=
  ofUnits (LB.triv _) (LB.isLB_triv _) (fun _ => 1) (fun _ => isUnit_one) fun _ _ => by
    change _ = resG Z.X _ 1 * _
    simp only [map_one, mul_one]
variable (Z) in

def const (g : O) (hg : g ≠ 0) : VertDiv Z :=
  ofUnits (LB.triv _) (LB.isLB_triv _) (fun _ => resG Z.X le_top (Z.const g))
    (fun _ => Z.isUnit_const hg inf_le_left) fun _ _ => by
      change _ = resG Z.X _ 1 * _
      simp only [map_one, one_mul, resG_resG]
def add : VertDiv Z :=
  ofUnits (tens P.M P'.M) (isLB_tens P.isLB P'.isLB)
    (fun p => P.eqn p.1 (inf_le_inf_left _ inf_le_left) * P'.eqn p.2 (inf_le_inf_left _ inf_le_right))
    (fun _ => (P.isUnit_eqn _ _).mul (P'.isUnit_eqn _ _)) fun p q => by
      simp only [map_mul, resG_eqn]
      exact eqn_mul_rel P P' p.1 q.1 p.2 q.2 _ _ _ _ _ _ _
def neg : VertDiv Z :=
  ofUnits (dual P.M) (isLB_dual P.isLB) (fun i => ((P.isUnit i).unit⁻¹).val)
    (fun _ => Units.isUnit _) fun i j => by
      have : res (inf_le_left : Z.gen ⊓ P.M.U i ⊓ P.M.U j ≤ _) (P.isUnit i).unit =
          res (inf_le_inf_right _ inf_le_right) (P.M.g i j) *
            res (inf_le_inf_right _ inf_le_left) (P.isUnit j).unit :=
        Units.ext (LB.coord_mem P.t i j)
      have := congrArg (fun u => Units.val u⁻¹) this
      simp only [mul_inv, ← map_inv] at this
      exact this
def ofEff (I : Z.effVert) : VertDiv Z :=
  ⟨(effData I).lb, (effData I).isLB_lb, ofSec (effData I).canonical _, fun i => by
    refine (resG_resG (Z.X.basicOpen_le ((effData I).f i)) (le_basicOpen_effData I i) _).subst ?_
    exact (Z.X.toRingedSpace.isUnit_res_basicOpen _).map _⟩
def IsIsom : Prop := ∃ w : LB.Iso P.M P'.M, w.IsGen ∧ ∀ (p : P'.M.ι) (q : P.M.ι),
  P'.eqn p (inf_le_inf_left _ inf_le_left : Z.gen ⊓ (P'.M.U p ⊓ P.M.U q) ≤ _) =
    resG Z.X inf_le_right (Twist.isoUnit w p q : Γ(Z.X, P'.M.U p ⊓ P.M.U q)) *
      P.eqn q (inf_le_inf_left _ inf_le_right)
def Extends (g : O) (s : P.M.Sec) : Prop :=
  ofSec s Z.gen = resG Z.X (le_top : Z.gen ≤ ⊤) (Z.const g) • P.t
variable {P P' P''} {g g' g'' : O} {s : P.M.Sec} {s' : P'.M.Sec} {s'' : P''.M.Sec}
theorem Extends.resG_f (h : P.Extends g s) (i : P.M.ι) {W : Z.X.Opens}
    (hW : W ≤ Z.gen ⊓ P.M.U i) :
    resG Z.X (hW.trans inf_le_right) (s.f i) = resG Z.X le_top (Z.const g) * P.eqn i hW := by
  have := congrArg (fun t => resG Z.X hW (coord t i)) h
  simpa only [LB.coord_ofSec, LB.coord_smul, map_mul, resG_resG, eqn] using this
theorem Extends.le_basicOpen (h : P.Extends g s) (hg : g ≠ 0) (i : P.M.ι) :
    Z.gen ⊓ P.M.U i ≤ Z.X.basicOpen (s.f i) :=
  le_basicOpen_of_isUnit inf_le_right
    (h.resG_f i le_rfl ▸ (Z.isUnit_const hg inf_le_left).mul (P.isUnit_eqn i _))
theorem Extends.isRegularSec (h : P.Extends g s) (hg : g ≠ 0) : IsRegularSec s :=
  Cartier.isRegularSec_of_ne_zero s (i := Cartier.genericChart P.isLB) fun e => by
    simpa [e] using h.le_basicOpen hg _ ⟨Z.genericPoint_mem_gen, Cartier.mem_genericChart P.isLB⟩
def Extends.eff (h : P.Extends g s) (hg : g ≠ 0) : Z.effVert :=
  effMk (.ofSec P.isLB s (h.isRegularSec hg)) (h.le_basicOpen hg)
variable (P) in

theorem exists_extends {a : O} (ha : a ≠ 0) (hm : a ∈ maximalIdeal O) :
    ∃ (m : ℕ) (s : P.M.Sec), P.Extends (a ^ m) s := by
  have := LB.isQuasicoherent_toMod P.isLB
  obtain ⟨m, t, ht⟩ := Qcqs.exists_pow_smul_eq_res_of_qcqs (toMod P.M) (U := ⊤) isCompact_univ
    isQuasiSeparated_univ (Z.const a) le_top (Z.gen_eq_basicOpen ha hm) P.t
  refine ⟨m, LB.globalEquiv _ t, ?_⟩
  rw [Extends, ← LB.map_ofSec _ (le_top : Z.gen ≤ ⊤), ← LB.globalEquiv_symm_apply,
    LinearEquiv.symm_apply_apply, ← ht]
  simp only [Model.const, map_pow]
variable (P P' P'') in

def IsSum : Prop := ∀ (i : P.M.ι) (j : P'.M.ι) (k : P''.M.ι),
  ∃ u : Γ(Z.X, P.M.U i ⊓ P'.M.U j ⊓ P''.M.U k)ˣ,
    P''.eqn k (inf_le_inf_left _ inf_le_right : Z.gen ⊓ (P.M.U i ⊓ P'.M.U j ⊓ P''.M.U k) ≤ _) =
      resG Z.X inf_le_right u * (P.eqn i (inf_le_inf_left _ (inf_le_left.trans inf_le_left)) *
        P'.eqn j (inf_le_inf_left _ (inf_le_left.trans inf_le_right)))
variable (P) in

theorem exists_extends' : ∃ q : {g : O // g ≠ 0} × P.M.Sec, P.Extends q.1 q.2 :=
  have ⟨_, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have ⟨m, s, h⟩ := P.exists_extends hϖ.ne_zero hϖ.not_isUnit
  ⟨⟨⟨_, pow_ne_zero m hϖ.ne_zero⟩, s⟩, h⟩
variable (P) in

def cls : Z.VDivZ :=
  Model.ofEff (P.exists_extends'.choose_spec.eff P.exists_extends'.choose.1.2) -
    Z.div _ P.exists_extends'.choose.1.2
section Pull
variable {Z₁ : Model O} {f : Z₁.X ⟶ Z.X} (hf : f ≫ Z.str = Z₁.str)
variable (P) in

def pull : VertDiv Z₁ where
  M := P.M.pull f
  isLB := Semi.LB.isLB_pull P.isLB f
  t := Twist.resM _ (preimage_gen hf).ge (LB.pullSec P.M f _ P.t)
  isUnit j := ((P.isUnit (j ⟨⟩)).map (f.appLE _ _ (LB.pull_inf_le f _ j)).hom).map _
theorem Extends.pull (h : P.Extends g s) : (P.pull hf).Extends g (Cartier.secPull s f) :=
  LB.sec_ext fun j => by
    have e : Z₁.gen ⊓ (P.M.pull f).U j ≤ f ⁻¹ᵁ (Z.gen ⊓ P.M.U (j ⟨⟩)) :=
      inf_le_inf (preimage_gen hf).ge (LB.pull_U_le f j)
    have := congrArg (f.appLE _ _ e).hom (h.resG_f (j ⟨⟩) le_rfl)
    rw [map_mul, LB.appLE_resG, LB.appLE_resG, eqn, resG_self] at this
    change resG Z₁.X _ (resG Z₁.X _ _) = resG Z₁.X _ (resG Z₁.X _ _) * resG Z₁.X _ _
    rw [resG_resG, resG_resG, ← appTop_const hf]
    exact this.trans (congrArg _ (LB.resG_appLE f (LB.pull_inf_le f _ j) _ _).symm)
end Pull
end VertDiv
namespace Model
variable {O} {Z : Model O}
end Model
end GlobalTheory.Vert


