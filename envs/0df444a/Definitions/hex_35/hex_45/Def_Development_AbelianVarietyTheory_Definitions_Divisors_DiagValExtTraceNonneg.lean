-- Prove2me | Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:46:46.822935+00:00
-- url     : https://prove2.me/theorems/3545e897-fa54-500f-a991-7b66a5f81db0
-- title:
--   Diag Val Ext Trace Nonneg
-- statement:
--   Definitions and structural lemmas for Diag Val Ext Trace Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DiagValExtTraceNonneg.lean

import Mathlib
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Theorems.hex_cf.hex_d2.Thm_GlobalTheory_Adelic_projSys_form_eq
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_77.hex_ea.Thm_GlobalTheory_CxPts_ev_of_notMem
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_5f.hex_03.Thm_GlobalTheory_HermFrame_extFormAdj_eq_neg_secondForm
import Theorems.hex_8d.hex_e7.Thm_GlobalTheory_HermFrame_extForm_eq_neg_secondFormAdj
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_10.hex_b7.Thm_GlobalTheory_HermFrame_posDef_quotGram
import Theorems.hex_74.hex_0c.Thm_GlobalTheory_HermFrame_posDef_subGram
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_11.hex_d4.Thm_GlobalTheory_Met_IsConj_form_eq
import Theorems.hex_21.hex_d3.Thm_GlobalTheory_Met_form_eq
import Theorems.hex_82.hex_db.Thm_GlobalTheory_Met_form_frame
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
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
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_9b.hex_6d.Thm_GlobalTheory_VBExt_exists_adaptedChart
import Theorems.hex_6f.hex_9d.Thm_GlobalTheory_VBExt_isVB_and_cls_det_of_shortExact
import Theorems.hex_8c.hex_36.Thm_GlobalTheory_VB_Chart_crd_zero
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_dc.hex_47.Thm_GlobalTheory_VB_IsFrame_comp_equiv
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_14.hex_4d.Thm_GlobalTheory_VB_IsVB_rank_unique
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_00.hex_09.Thm_GlobalTheory_Vert_VertDiv_cls_add
import Theorems.hex_ce.hex_95.Thm_GlobalTheory_Vert_VertDiv_cls_const
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_Vert_VertDiv_cls_neg
import Theorems.hex_61.hex_8c.Thm_GlobalTheory_Vert_VertDiv_cls_ofEff
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_Vert_VertDiv_cls_pull
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_Vert_VertDiv_cls_zero
import Theorems.hex_fd.hex_73.Thm_GlobalTheory_Vert_VertDiv_vCls_cls
import Theorems.hex_1d.hex_60.Thm_GlobalTheory_Vert_firstChernPic_class
import Theorems.hex_b6.hex_22.Thm_GlobalTheory_Vert_smallPicEquiv_smallCls
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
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
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero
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
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_add
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_const
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_neg
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_ofEff
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_pull
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_zero
attribute [local simp] GlobalTheory.Vert.VertDiv.vCls_cls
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
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.VBExt (AdaptedChart)
open ReciprocityTheory.L2DbarEstimates (V)
open MeasureTheory
open scoped ContDiff ComplexOrder ENNReal
namespace GlobalTheory
namespace HermFrame
variable {m l n n' : Type} [Fintype m] [Fintype l] [Fintype n] [Fintype n'] [DecidableEq m]
  [DecidableEq l]
omit [Fintype n'] in

theorem chg_submatrix {m' : Type} [Fintype m'] (A : Matrix n n' ℂ) (H : Matrix n n ℂ) (e : m' ≃ n)
    {l' : Type} (f : l' → n') :
    chg (A.submatrix e f) (H.submatrix e e) = (chg A H).submatrix f f := by
  ext a b
  simp only [chg, mul_apply, submatrix_apply, transpose_apply, conjTranspose_apply]
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [← e.sum_comp]
variable (A₁ : Matrix m m ℂ) (B : Matrix m l ℂ) (A₂ : Matrix l l ℂ) (H : Matrix (m ⊕ l) (m ⊕ l) ℂ)
omit [DecidableEq m] [DecidableEq l] in

theorem chg_fromBlocks : chg (fromBlocks A₁ B 0 A₂) H = fromBlocks (chg A₁ H.toBlocks₁₁)
    (A₁ᵀ * (H.toBlocks₁₁ * Bᴴᵀ + H.toBlocks₁₂ * A₂ᴴᵀ)) ((Bᵀ * H.toBlocks₁₁ + A₂ᵀ * H.toBlocks₂₁) * A₁ᴴᵀ)
    ((Bᵀ * H.toBlocks₁₁ + A₂ᵀ * H.toBlocks₂₁) * Bᴴᵀ + (Bᵀ * H.toBlocks₁₂ + A₂ᵀ * H.toBlocks₂₂) * A₂ᴴᵀ) := by
  conv_lhs => rw [← fromBlocks_toBlocks H]
  simp [chg, fromBlocks_transpose, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_add,
    Matrix.mul_assoc]
omit [DecidableEq l] in
variable {A₁ H} in

theorem quotGram_chg (hA : IsUnit A₁.det) (hH : IsUnit (subGram H).det) :
    quotGram (chg (fromBlocks A₁ B 0 A₂) H) = chg A₂ (quotGram H) := by
  have h₁ : IsUnit A₁ᵀ.det := by rwa [det_transpose]
  have h₂ : IsUnit A₁ᴴᵀ.det := by rw [det_transpose, det_conjTranspose]; exact hA.star
  have h₃ : IsUnit H.toBlocks₁₁.det := hH
  rw [chg_fromBlocks]
  simp only [quotGram, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, chg, Matrix.mul_inv_rev, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ h₂, nonsing_inv_mul_cancel_left _ _ h₁, Matrix.mul_add,
    Matrix.add_mul, nonsing_inv_mul_cancel_left _ _ h₃, mul_nonsing_inv_cancel_left _ _ h₃,
    Matrix.mul_sub, Matrix.sub_mul]
  abel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {K : E → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : E}
theorem extTrace_eq (h : MContDiffAt 1 K z) (hp : ∀ᶠ x in 𝓝 z, (K x).PosDef) (ξ η : E) :
    extTrace K z ξ η = kappa * (secondForm K z ξ * secondFormAdj K z η).trace := by
  have hh := hp.mono fun x hx => hx.isHermitian
  have hu := hp.self_of_nhds.det_pos.ne'.isUnit
  have hs := (posDef_subGram hp.self_of_nhds).det_pos.ne'.isUnit
  rw [extTrace, extFormAdj_eq_neg_secondForm h hh hu hs, extForm_eq_neg_secondFormAdj h hh hu hs,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]
end HermFrame
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ σ' : k →+* ℂ}
namespace VB.Chart
variable {E F : X.Modules} {r s : ℕ} (c₀ : Chart E r) (c : Chart F s) {U : X.Opens}
  {y : CxPts p σ}
theorem crd_app (φ : F ⟶ E) (t : Γ(F, U)) (hy : y ∈ ptsIn p σ U) (h : y ∈ ptsIn p σ c.U) :
    c₀.crd p σ (φ.app U t) y =
      (Matrix.of fun a b => c₀.crd p σ (φ.app c.U (c.e b)) y a) *ᵥ c.crd p σ t y := by
  have hW := mem_ptsIn_inf.2 ⟨hy, h⟩
  rw [← c₀.crd_resM _ inf_le_left hW, ← app_resM,
    ← (c.isFrame.basis inf_le_right).sum_repr (resM F _ t), map_sum, crd_sum]
  funext a
  simp only [Scheme.Modules.Hom.app_smul, crd_smul, IsFrame.basis_apply, app_resM,
    c₀.crd_resM _ _ hW, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
theorem crd_of_notMem (t : Γ(E, U)) (hy : y ∉ ptsIn p σ U) : c₀.crd p σ t y = 0 :=
  funext fun _ => ev_of_notMem (fun h => hy (mem_ptsIn_inf.1 h).1) _
end VB.Chart
namespace Met
variable {E F : X.Modules} {r s : ℕ} (h : Met p σ E r) {U : X.Opens} {y : CxPts p σ} {ι : Type}
def gram (t : ι → Γ(E, U)) (y : CxPts p σ) : Matrix ι ι ℂ := Matrix.of fun a b => h.form (t a) (t b) y
theorem gram_eq [Fintype ι] (c : Chart E r) (hc : y ∈ ptsIn p σ c.U) (t : ι → Γ(E, U))
    (hy : y ∈ ptsIn p σ U) :
    h.gram t y = chg (Matrix.of fun a b => c.crd p σ (t b) y a) (h.G c y) := by
  ext a b
  rw [chg_apply, gram, of_apply, h.form_eq c hc _ _ hy]
  rfl
theorem gram_app_trans (φ : F ⟶ E) (c c' : Chart F s) (hc : y ∈ ptsIn p σ c.U) :
    h.gram (fun a => φ.app c'.U (c'.e a)) y =
      chg (c.tr p σ c' y) (h.gram (fun a => φ.app c.U (c.e a)) y) := by
  by_cases hc' : y ∈ ptsIn p σ c'.U
  · have h₀ := h.isVB.mem_pick y
    rw [h.gram_eq _ h₀ _ hc, h.gram_eq _ h₀ _ hc', chg_chg]
    congr 1
    ext a b
    exact congrFun (Chart.crd_app _ c φ (c'.e b) hc' hc) a
  · rw [Chart.tr_of_notMem _ _ hc', chg_zero]
    ext a b
    simp [gram, form, Chart.crd_of_notMem _ _ hc', HermFrame.form]
theorem IsCInf.gram {h : Met p σ E r} (H : h.IsCInf) [Fintype ι] (t : ι → Γ(E, U))
    (hy : y ∈ ptsIn p σ U) : MInfAt (h.gram t) y := by
  have h₀ := h.isVB.mem_pick y
  refine (MInfAt.chg (A := fun z => Matrix.of fun a b => (h.isVB.pick y).crd p σ (t b) z a)
    (fun a b => Chart.vInfAt_crd _ _ hy h₀ a) (H _ y h₀)).congr ?_
  filter_upwards [(isOpen_ptsIn _).mem_nhds h₀, (isOpen_ptsIn _).mem_nhds hy] with z h₁ h₂
  exact h.gram_eq _ h₁ t h₂
theorem IsConj.gram {h : Met p σ E r} {h' : Met p σ' E r} (H : h.IsConj h') (t : ι → Γ(E, U))
    {y' : CxPts p σ'} (e : y'.1 = spMap (starRingEnd ℂ) ≫ y.1) (hy : y ∈ ptsIn p σ U) :
    h'.gram t y' = (h.gram t y).map star := by
  ext a b
  exact H.form_eq _ _ e hy
end Met
namespace VBExt.AdaptedChart
variable {S : ShortComplex X.Modules} {r s : ℕ} (hS : S.ShortExact) (a a' : AdaptedChart S r s)
  {U : X.Opens} {y : CxPts p σ}
def sub : Chart S.X₁ r := ⟨a.U, a.e, a.he⟩
def quot : Chart S.X₃ s := ⟨a.U, _, a.ht⟩
def frame : Fin r ⊕ Fin s → Γ(S.X₂, a.U) := Sum.elim (fun i => S.f.app a.U (a.e i)) a.t
def mid : Chart S.X₂ (r + s) :=
  ⟨a.U, a.frame ∘ finSumFinEquiv.symm,
    (isFrame_sumElim hS a.he a.ht).comp_equiv finSumFinEquiv.symm⟩
theorem crd_frame (hy : y ∈ ptsIn p σ a.U) (i j : Fin r ⊕ Fin s) :
    (a.mid hS).crd p σ (a.frame j) y (finSumFinEquiv i) = (1 : Matrix _ _ ℂ) i j := by
  have := congrFun ((a.mid hS).crd_frame hy (finSumFinEquiv j)) (finSumFinEquiv i)
  simpa [mid, Pi.single_apply, one_apply] using this
variable (p σ) in

def tr (y : CxPts p σ) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ :=
  ((a.mid hS).tr p σ (a'.mid hS) y).submatrix finSumFinEquiv finSumFinEquiv
theorem tr_apply (i j : Fin r ⊕ Fin s) :
    a.tr p σ hS a' y i j = (a.mid hS).crd p σ (a'.frame j) y (finSumFinEquiv i) := by
  simp [tr, Chart.tr, mid]
theorem tr_eq (hy : y ∈ ptsIn p σ a.U) (hy' : y ∈ ptsIn p σ a'.U) :
    a.tr p σ hS a' y = fromBlocks (a.sub.tr p σ a'.sub y) (a.tr p σ hS a' y).toBlocks₁₂ 0
      (a.quot.tr p σ a'.quot y) := by
  have h₁ (i) (j : Fin r) : a.tr p σ hS a' y i (.inl j) =
      Sum.elim (fun i => a.sub.tr p σ a'.sub y i j) 0 i := by
    rw [tr_apply]
    refine (congrFun ((a.mid hS).crd_app a.sub S.f (a'.e j) hy' hy) _).trans ?_
    have e (b : Fin r) := a.crd_frame hS hy i (.inl b)
    simp only [mulVec, dotProduct, of_apply]
    refine (Finset.sum_congr rfl fun b _ => congrArg (· * _) (e b)).trans ?_
    rcases i with i | i <;> simp [one_apply, Chart.tr, sub]
  have h₂ (i j : Fin s) : a.tr p σ hS a' y (.inr i) (.inr j) = a.quot.tr p σ a'.quot y i j := by
    rw [tr_apply]
    refine Eq.symm ((congrFun (a.quot.crd_app (a.mid hS) S.g (a'.t j) hy' hy) _).trans ?_)
    have e₁ (b : Fin r) : a.quot.crd p σ (S.g.app a.U (a.frame (.inl b))) y = 0 := by
      rw [show S.g.app a.U (a.frame (.inl b)) = 0 from congr(($(S.zero)).app a.U (a.e b)),
        Chart.crd_zero]
    have e₂ (b : Fin s) : a.quot.crd p σ (S.g.app a.U (a.frame (.inr b))) y = Pi.single b 1 :=
      a.quot.crd_frame hy b
    simp only [mulVec, dotProduct, of_apply]
    have e₃ (b) : (a.mid hS).e (finSumFinEquiv b) = a.frame b := by simp [mid]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun b _ => ?_)
      (Finset.sum_congr rfl fun b _ => congrArg (· * _) (congrFun
        ((congrArg (fun t => a.quot.crd p σ (S.g.app a.U t) y) (e₃ _)).trans (e₂ b)) i))).trans ?_
    · exact mul_eq_zero_of_left (congrFun
        ((congrArg (fun t => a.quot.crd p σ (S.g.app a.U t) y) (e₃ _)).trans (e₁ b)) i) _
    · simp [Pi.single_apply, frame]
  ext (i | i) (j | j)
  exacts [h₁ _ j, rfl, h₁ _ j, h₂ i j]
end VBExt.AdaptedChart
namespace Met
variable {S : ShortComplex X.Modules} {r s : ℕ} (h : Met p σ S.X₂ (r + s)) (hS : S.ShortExact)
  (h₁ : IsVB S.X₁ r) (h₃ : IsVB S.X₃ s) {y : CxPts p σ} (a a' : AdaptedChart S r s)
include hS in

theorem gram_frame (hy : y ∈ ptsIn p σ a.U) :
    h.gram a.frame y = (h.G (a.mid hS) y).submatrix finSumFinEquiv finSumFinEquiv := by
  ext i j
  rw [submatrix_apply, ← h.form_frame _ hy]
  simp [gram, AdaptedChart.mid]
include hS in

theorem posDef_gram_frame (hy : y ∈ ptsIn p σ a.U) : (h.gram a.frame y).PosDef := by
  rw [h.gram_frame hS a hy]
  exact (h.posDef _ y hy).submatrix finSumFinEquiv.injective
theorem gram_frame_trans (hy : y ∈ ptsIn p σ a.U) (hy' : y ∈ ptsIn p σ a'.U) :
    h.gram a'.frame y = chg (a.tr p σ hS a' y) (h.gram a.frame y) := by
  rw [h.gram_frame hS a hy, h.gram_frame hS a' hy', AdaptedChart.tr, chg_submatrix,
    ← h.trans _ _ y hy]
include hS h₁ h₃ in

theorem exists_adapted (y : CxPts p σ) : ∃ a : AdaptedChart S r s, y ∈ ptsIn p σ a.U :=
  (VBExt.exists_adaptedChart hS h₁ h₃ _).imp fun _ => mem_ptsIn.2
def quot : Met p σ S.X₃ s :=
  ofCover h₃ AdaptedChart.quot (exists_adapted hS h₁ h₃) (fun a y => quotGram (h.gram a.frame y))
    fun a _ hy => posDef_quotGram (h.posDef_gram_frame hS a hy)
theorem quot_G (hy : y ∈ ptsIn p σ a.U) :
    (h.quot hS h₁ h₃).G a.quot y = quotGram (h.gram a.frame y) :=
  ofCover_G (c := AdaptedChart.quot) (fun a a' y hy hy' => by
    rw [h.gram_frame_trans hS a a' hy hy', a.tr_eq hS a' hy hy', quotGram_chg _ _
      ((isUnit_iff_isUnit_det _).1 (a.sub.isUnit_tr a'.sub hy hy'))
      (posDef_subGram (h.posDef_gram_frame hS a hy)).det_pos.ne'.isUnit]) hy
variable {h}
theorem IsCInf.quot (H : h.IsCInf) : (h.quot hS h₁ h₃).IsCInf := isCInf_of_exists fun y => by
  obtain ⟨a, hy⟩ := exists_adapted hS h₁ h₃ y
  refine ⟨a.quot, hy, MInfAt.congr (A := fun z => quotGram (h.gram a.frame z)) (fun i j => ?_) ?_⟩
  · exact (H.gram a.frame hy).comp (Ψ := fun M => quotGram (of M) i j)
      (T := {M | IsUnit (subGram (of M)).det}) (isOpen_iff_mem_nhds.2 fun M hM =>
        (mContDiffAt_id M).subGram.eventually_isUnit hM)
      (posDef_subGram (h.posDef_gram_frame hS a hy)).det_pos.ne'.isUnit
      fun M hM => (mContDiffAt_id M).quotGram hM i j
  · filter_upwards [(isOpen_ptsIn _).mem_nhds hy] with z hz using h.quot_G hS h₁ h₃ a hz
theorem IsConj.quot {h' : Met p σ' S.X₂ (r + s)} (H : h.IsConj h') :
    (h.quot hS h₁ h₃).IsConj (h'.quot hS h₁ h₃) := isConj_of_exists fun y y' e => by
  obtain ⟨a, hy⟩ := exists_adapted hS h₁ h₃ y
  refine ⟨a.quot, hy, ?_⟩
  rw [h.quot_G hS h₁ h₃ a hy, h'.quot_G hS h₁ h₃ a ((mem_ptsIn_iff_of_conj e).2 hy), H.gram _ e hy]
  generalize h.gram a.frame y = M
  have e₁ : (M.map star).toBlocks₁₁⁻¹ = M.toBlocks₁₁⁻¹.map star :=
    congrArg transpose (dualGram_map_star M.toBlocks₁₁)
  rw [quotGram, quotGram, e₁]
  ext i j
  simp [mul_apply, toBlocks₂₁, toBlocks₁₂, toBlocks₂₂]
end Met
namespace Met
variable {E F : X.Modules} {r s : ℕ} (h : Met p σ E r) {i : F ⟶ E}
def restrict (hi : IsSubbundle i) (hF : IsVB F s) : Met p σ F s where
  isVB := hF
  G c := h.gram fun a => i.app c.U (c.e a)
  posDef c y hy := by
    obtain ⟨_, t, ht⟩ := hi
    have hS : (ShortComplex.mk i _ (Limits.cokernel.condition i)).ShortExact :=
      { exact := ShortComplex.exact_cokernel i }
    obtain ⟨hE, -⟩ := VBExt.isVB_and_cls_det_of_shortExact X _ s t hS hF ht
    have : Nonempty X := ⟨y.1 (IsLocalRing.closedPoint ℂ)⟩
    obtain rfl := hE.rank_unique h.isVB
    obtain ⟨a, ha⟩ := exists_adapted hS hF ht y
    rw [h.gram_app_trans i a.sub c ha]
    exact posDef_chg (a.sub.isUnit_tr c ha hy)
      (posDef_subGram (posDef_gram_frame (S := .mk i _ _) h hS a ha))
  trans c c' y hy := h.gram_app_trans i c c' hy
variable {h}
theorem IsCInf.restrict (H : h.IsCInf) (hi : IsSubbundle i) (hF : IsVB F s) :
    (h.restrict hi hF).IsCInf := fun _ _ hy => H.gram _ hy
theorem IsConj.restrict {h' : Met p σ' E r} (H : h.IsConj h') (hi : IsSubbundle i) (hF : IsVB F s) :
    (h.restrict hi hF).IsConj (h'.restrict hi hF) := isConj_of_exists fun y _ e =>
  ⟨_, hF.mem_pick y, H.gram _ e (hF.mem_pick y)⟩
end Met
namespace Met
variable {S : ShortComplex X.Modules} {r s : ℕ} (h : Met p σ S.X₂ (r + s)) (hS : S.ShortExact)
  (h₁ : IsVB S.X₁ r) (h₃ : IsVB S.X₃ s) {y : CxPts p σ} (a a' : AdaptedChart S r s)
  {D : ℕ} (c c' : AlgChart p σ D)
def bcForm (y : CxPts p σ) : V D → V D → ℂ :=
  extTrace (fun v => h.gram a.frame (c.e.symm v)) (c.e y)
variable {h}
variable (h) (c c' : AlgChart p σ 1)
def bcDens (y : CxPts p σ) : ℝ :=
  2 * diagVal (h.bcForm (exists_adapted hS h₁ h₃ y).choose c y) (EuclideanSpace.single 0 1)
def bcMeas : Measure (CxPts p σ) :=
  ChartGlue.glueMeas (fun c : AlgChart p σ 1 => c.e) fun c y => ENNReal.ofReal (h.bcDens hS h₁ h₃ c y)
variable {h}
end Met
namespace VMetric
section Seq
variable {S : ShortComplex X.Modules} {r s : ℕ} (h : VMetric p S.X₂ (r + s)) (hS : S.ShortExact)
  (h₁ : IsVB S.X₁ r) (h₃ : IsVB S.X₃ s)
def quot : VMetric p S.X₃ s :=
  ⟨h₃, fun σ => (h.met σ).quot hS h₁ h₃, fun σ σ' => (h.conj σ σ').quot hS h₁ h₃⟩
def BcFinite : Prop := ∀ σ, (h.met σ).bcMeas hS h₁ h₃ univ ≠ ⊤
def bcInt : ℝ := ∑ᶠ σ, ((h.met σ).bcMeas hS h₁ h₃ univ).toReal
variable {h} in

theorem IsCInf.quot (H : h.IsCInf) : (h.quot hS h₁ h₃).IsCInf := fun σ => (H σ).quot hS h₁ h₃
end Seq
variable {E F : X.Modules} {r s : ℕ} (h : VMetric p E r)
def restrict {i : F ⟶ E} (hi : IsSubbundle i) (hF : IsVB F s) : VMetric p F s :=
  ⟨hF, fun σ => (h.met σ).restrict hi hF, fun σ σ' => (h.conj σ σ').restrict hi hF⟩
variable {h} in

theorem IsCInf.restrict (H : h.IsCInf) {i : F ⟶ E} (hi : IsSubbundle i) (hF : IsVB F s) :
    (h.restrict hi hF).IsCInf := fun σ => (H σ).restrict hi hF
variable (fl : Vert.Flag E r) (i : Fin r)
abbrev stepSeq : ShortComplex X.Modules := .mk (fl.step i) (fl.π i) (Limits.cokernel.condition _)
theorem stepSeq_shortExact : (stepSeq fl i).ShortExact :=
  { exact := ShortComplex.exact_cokernel _ }
def stepMet : VMetric p (stepSeq fl i).X₂ (i + 1) :=
  h.restrict (fl.isSubbundle i.succ) (fl.isVB i.succ)
def grMet : VMetric p (fl.gr i) 1 :=
  (h.stepMet fl i).quot (stepSeq_shortExact fl i) (fl.isVB i.castSucc) (fl.isVB_gr i)
def FlagBcFinite : Prop :=
  ∀ i, (h.stepMet fl i).BcFinite (stepSeq_shortExact fl i) (fl.isVB i.castSucc) (fl.isVB_gr i)
def flagBc : ℝ :=
  ∑ i, (h.stepMet fl i).bcInt (stepSeq_shortExact fl i) (fl.isVB i.castSucc) (fl.isVB_gr i)
variable {h}
theorem IsCInf.grMet (H : h.IsCInf) : (h.grMet fl i).IsCInf :=
  IsCInf.quot (h := h.stepMet fl i) _ _ _ (H.restrict _ _)
def grLB (H : h.IsCInf) : HermLB p := det (H.grMet fl i)
end VMetric
example : 2 * diagVal (extTrace tautPairGram 0) 1 = 1 / Real.pi := by
  have hc : ContDiff ℝ 1 fun z : ℂ => starRingEnd ℂ z := Complex.conjCLE.contDiff
  have h : MContDiffAt 1 tautPairGram 0 := by
    rintro (_ | _) (_ | _)
    exacts [contDiffAt_const.add (contDiffAt_id.mul hc.contDiffAt), contDiffAt_id, hc.contDiffAt,
      contDiffAt_const]
  have hp : ∀ᶠ x in 𝓝 (0 : ℂ), (tautPairGram x).PosDef := .of_forall fun x => by
    have := posDef_chg (A := fromBlocks (1 : Matrix Unit Unit ℂ) 0 (of fun _ _ => x) (1 : Matrix Unit Unit ℂ))
      (H := 1)
      ((isUnit_iff_isUnit_det _).2 (by rw [det_fromBlocks_zero₁₂]; simp)) PosDef.one
    convert this using 1
    ext (_ | _) (_ | _) <;> simp [chg, tautPairGram, mul_apply]
  have h0 : tautPairGram 0 = 1 := by
    ext (_ | _) (_ | _) <;> simp [tautPairGram]
  have hb : secondForm tautPairGram 0 1 = 1 := by
    ext
    rw [secondForm_eq, conn, h0, transpose_one, inv_one, Matrix.one_mul]
    change del (fun z : ℂ => z) 0 1 = _
    rw [del_eq_fderiv differentiableAt_fun_id]
    simp
  have e : -Complex.I * kappa = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [kappa, ← mul_div_assoc, neg_mul, Complex.I_mul_I]; simp
  have hs : subGram (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) = 1 := by ext; simp [subGram, toBlocks₁₁]
  have hq : quotGram (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) = 1 := by
    ext; simp [quotGram, toBlocks₂₁, toBlocks₂₂, mul_apply]
  rw [diagVal, extTrace_eq h hp, ← mul_assoc, e, Complex.re_ofReal_mul, secondFormAdj, hb, h0, hs, hq]
  simp [adj]
  ring
end GlobalTheory


