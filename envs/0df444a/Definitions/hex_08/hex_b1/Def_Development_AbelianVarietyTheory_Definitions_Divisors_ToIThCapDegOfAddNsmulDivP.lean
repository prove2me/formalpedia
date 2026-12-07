-- Prove2me | Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:19:02.439114+00:00
-- url     : https://prove2.me/theorems/08b12d7c-2c89-51e0-a4b7-f3711f5e1d7d
-- title:
--   To ITh Cap Deg Of Add Nsmul Div P
-- statement:
--   Definitions and structural lemmas for To ITh Cap Deg Of Add Nsmul Div P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToIThCapDegOfAddNsmulDivP.lean

import Mathlib
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Definitions.hex_5a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthQuotientMaximalIdealPowSmulTop
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_Cartier_ext_germK
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Models_Point_isProjOver_id
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_ProjCoh_finrank_coh_zero
import Theorems.hex_eb.hex_d1.Thm_GlobalTheory_ProjCoh_subsingleton_coh_of_neg_le
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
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
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Twist_isFiniteQC_twist
import Theorems.hex_ea.hex_16.Thm_GlobalTheory_Twist_shortExact_map
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_8a.hex_23.Thm_GlobalTheory_VB_IsVB_lbIso_det_of_iso
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_VB_isVB_structureModule
import Theorems.hex_53.hex_e3.Thm_GlobalTheory_VB_lbIso_det_toMod
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_59.hex_cc.Thm_GlobalTheory_Vert_Flag_nonempty_gr_ofBiprod
import Theorems.hex_4b.hex_b8.Thm_GlobalTheory_Vert_Model_FlagPair_cls_div_ofSMul
import Theorems.hex_d8.hex_77.Thm_GlobalTheory_Vert_Model_vDeg_eq_zero
import Theorems.hex_86.hex_37.Thm_GlobalTheory_Vert_Model_vDeg_ofEff_prod
import Theorems.hex_a4.hex_ee.Thm_GlobalTheory_Vert_VertDiv_Extends_cls_eq
import Theorems.hex_32.hex_35.Thm_GlobalTheory_Vert_VertDiv_IsIsom_cls_eq
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_eb.hex_b3.Thm_GlobalTheory_Vert_VertDiv_IsSum_cls_eq
import Theorems.hex_00.hex_09.Thm_GlobalTheory_Vert_VertDiv_cls_add
import Theorems.hex_ce.hex_95.Thm_GlobalTheory_Vert_VertDiv_cls_const
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_Vert_VertDiv_cls_neg
import Theorems.hex_61.hex_8c.Thm_GlobalTheory_Vert_VertDiv_cls_ofEff
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_Vert_VertDiv_cls_pull
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_Vert_VertDiv_cls_zero
import Theorems.hex_fd.hex_73.Thm_GlobalTheory_Vert_VertDiv_vCls_cls
import Theorems.hex_66.hex_ba.Thm_GlobalTheory_Vert_chiLen_eq_sum_range
import Theorems.hex_1d.hex_60.Thm_GlobalTheory_Vert_firstChernPic_class
import Theorems.hex_71.hex_4e.Thm_GlobalTheory_Vert_interLen_eq_multiDiff
import Theorems.hex_f8.hex_67.Thm_GlobalTheory_Vert_smallCls_eq_iff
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
import Theorems.hex_3e.hex_7e.Thm_GlobalTheory_cohOn_map_g_surjective
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_6b.hex_49.Thm_GlobalTheory_finite_coh_of_isProjOver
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
import Theorems.hex_d2.hex_6e.Thm_P2M_GlobalTheory_SheafLES_exact__a6249fcd4aae
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_29.hex_45.Thm_P2M_GlobalTheory_SheafLES_subsingleton__c7111a18855b
import Theorems.hex_ba.hex_6a.Thm_P2M_GlobalTheory_Vert_Model_FlagPair_cls_root__d65ce7314a0f
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_a9.hex_eb.Thm_P2M_GlobalTheory_cohOn_exact__9304e9eeff37
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_d2.hex_e1.Thm_P2M_GlobalTheory_cohOn_subsingleton__f1f7d3cc4818
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory.Cartier (IsRegularFn IsRegularSec SecMaps germ_resG ext_germK)
open GlobalTheory.VB (IsVB IsFrame IsSubbundle Chart det)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
namespace GlobalTheory.Vert
open Formalism.BasicNotions.DV (ITh FPair)
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def ramIdx (p : ℕ) : ℕ := (IsDiscreteValuationRing.addVal O p).toNat
section Char
variable (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
omit [IsDomain O] [IsDiscreteValuationRing O] in

theorem natCast_ne_zero : (p : O) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
omit [Fact p.Prime] [CharZero O] in

theorem natCast_mem_maximalIdeal : (p : O) ∈ maximalIdeal O :=
  (residue_eq_zero_iff _).1 ((map_natCast _ p).trans (CharP.cast_eq_zero _ p))
omit [CharP (ResidueField O) p] in

theorem natCast_ramIdx : (ramIdx O p : ℕ∞) = IsDiscreteValuationRing.addVal O p :=
  ENat.natCast_toNat (mt IsDiscreteValuationRing.addVal_eq_top_iff.1 (natCast_ne_zero O p))
theorem ramIdx_ne_zero : ramIdx O p ≠ 0 := fun h =>
  natCast_mem_maximalIdeal O p (IsDiscreteValuationRing.addVal_eq_zero_iff.1
    ((natCast_ramIdx O p).symm.trans (by rw [h]; rfl)))
end Char
theorem charP_residueField_padicInt (p : ℕ) [Fact p.Prime] : CharP (ResidueField ℤ_[p]) p :=
  charP_of_injective_ringHom (f := PadicInt.residueField.symm.toRingHom)
    PadicInt.residueField.symm.injective p
namespace Model
variable {O} (Z : Model O)
abbrev VDivQ : Type := ℚ ⊗[ℤ] Z.VDivZ
variable {Z} in

def toQ : Z.VDivZ →+ Z.VDivQ := (TensorProduct.mk ℤ ℚ Z.VDivZ 1).toAddMonoidHom
def cDQ : Z.VDivQ →ₗ[ℚ] PicSym Z.X :=
  LinearMap.liftBaseChange ℚ (firstChernPic.comp Z.vCls).toIntLinearMap
def vDegQ : Z.VDivQ →ₗ[ℚ] PicSym Z.X →ₗ[ℚ] ℚ := LinearMap.liftBaseChange ℚ Z.vDeg.toIntLinearMap
def capDeg_vp (p : ℕ) : Z.VDivQ →ₗ[ℚ] PicSym Z.X →ₗ[ℚ] ℚ := (ramIdx O p : ℚ)⁻¹ • Z.vDegQ
variable {Z}
@[simp] theorem cDQ_toQ (D : Z.VDivZ) : Z.cDQ (toQ D) = firstChernPic (Z.vCls D) := by
  simp [cDQ, toQ]
@[simp] theorem vDegQ_toQ (D : Z.VDivZ) : Z.vDegQ (toQ D) = Z.vDeg D := by
  simp [vDegQ, toQ]
theorem capDeg_vp_toQ (p : ℕ) (D : Z.VDivZ) (Q : PicSym Z.X) :
    Z.capDeg_vp p (toQ D) Q = Z.vDeg D Q / ramIdx O p := by
  simp [capDeg_vp, div_eq_inv_mul]
def vPullQ {Z₁ : Model O} {f : Z₁.X ⟶ Z.X} (hf : f ≫ Z.str = Z₁.str) : Z.VDivQ →ₗ[ℚ] Z₁.VDivQ :=
  (vPull hf).toIntLinearMap.baseChange ℚ
@[simp] theorem vPullQ_toQ {Z₁ : Model O} {f : Z₁.X ⟶ Z.X} (hf : f ≫ Z.str = Z₁.str)
    (D : Z.VDivZ) : vPullQ hf (toQ D) = toQ (vPull hf D) := rfl
section Theory
variable (Z) (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
def divP : Z.VDivZ := Z.div p (natCast_ne_zero O p)
set_option linter.overlappingInstances false in

@[reducible] def toITh [CharP (ResidueField O) p] : ITh where
  LB := SmallPic Z.X
  Ch := PicSym Z.X
  c1 := symOf
  VDiv := Z.VDivQ
  cD := Z.cDQ
  capDeg := Z.capDeg_vp p
  divP := toQ (Z.divP p)
  cD_divP := by simp [divP]
  dim := Z.relDim + 1
variable {Z}
theorem toITh_capDeg_eq_zero (D : Z.VDivQ) {n : ℕ} (hn : n ≠ Z.relDim) {x : PicSym Z.X}
    (hx : x ∈ symDeg (SmallPic Z.X) n) : (Z.toITh p).capDeg D x = 0 := by
  induction D using TensorProduct.induction_on with
  | zero => simp
  | tmul a D => simp [capDeg_vp, vDegQ, vDeg_eq_zero D hn hx]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
variable {E E' : Z.X.Modules} {N : ℕ} {φ : Z.GenIso E E'}
def FlagPair.toFPair (P : FlagPair φ N) : FPair (Z.toITh p) N where
  x i := smallCls _ (P.fl.isLB_root i)
  x' i := smallCls _ (P.fl'.isLB_root i)
  Dv i := toQ (P.div i).cls
  hx i := by
    change firstChernPic (cls _ _) = firstChernPic (cls _ _) - Z.cDQ _
    rw [P.cls_root', map_sub, cDQ_toQ]
def FlagModel.toFPair (M : FlagModel φ N) : FPair (M.B.toITh p) N := M.pair.toFPair p
theorem FlagPair.toFPair_ofSMul_Dv (fl : Flag E N) (i : Fin N) :
    ((FlagPair.ofSMul fl p (natCast_ne_zero O p)).toFPair p).Dv i = (Z.toITh p).divP :=
  congrArg toQ (FlagPair.cls_div_ofSMul fl _ _ i)
end Theory
variable (O) in

def base : Model O where
  X := Sp O
  str := 𝟙 _
  isProjOver := Models.Point.isProjOver_id O
@[simp] theorem relDim_base : (base O).relDim = 0 :=
  relDim_eq_iff.2 ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := O)).trans
    (IsDiscreteValuationRing.ringKrullDim_eq_one O))
variable (Z) in

def toBase : Hom Z (base O) where
  f := Z.str
  comp_str := Category.comp_id _
  surjective := ⟨fun y => Set.mem_range.1 (((PrimeSpectrum.le_iff_specializes _ y).1
    ((mem_gen_iff_eq_bot.1 Z.genericPoint_mem_gen).trans_le bot_le)).mem_closed
      Z.str.isClosedMap.isClosed_range ⟨_, rfl⟩)⟩
@[simp] theorem relDim_toBase : Z.toBase.relDim = Z.relDim := by simp [Hom.relDim]
theorem chiLen_twist_effConst {g : O} (hg : g ≠ 0) {M : LB Z.X} (hM : M.IsLB)
    (h : ∀ n, 0 < n → Subsingleton (coh (twist (structureModule Z.X) M) n))
    [Module.Free O (coh (twist (structureModule Z.X) M) 0)] :
    chiLen O (twist (divMod (Z.effConst g hg).1) M) = (IsDiscreteValuationRing.addVal O g).toNat *
      Module.finrank O (coh (twist (structureModule Z.X) M) 0) := by
  have := Twist.isFiniteQC_twist (F := structureModule Z.X) hM
  have := finite_coh_of_isProjOver Z.const_eq (twist (structureModule Z.X) M) Z.isProjOver 0
  obtain ⟨e⟩ := nonempty_cokernel_iso (.principal (Z.const g) (Z.isRegularFn_const hg))
    (φ := smulHom (structureModule Z.X) (Z.const g)) fun _ _ _ => ⟨.refl _ _, fun _ => rfl⟩
  have : Mono (smulHom (structureModule Z.X) (Z.const g)) :=
    mono_of_locally_app_injective _ fun W x hx => ⟨W, hx, le_rfl, fun _ _ h =>
      (mul_cancel_left_mem_nonZeroDivisors (Z.isRegularFn_const hg W le_top)).1 h⟩
  have hS := Twist.shortExact_map hM (S := .mk _ (cokernel.π _)
    (cokernel.condition (smulHom (structureModule Z.X) (Z.const g))))
    { exact := ShortComplex.exact_cokernel _ }
  have hf : Twist.map M (smulHom (structureModule Z.X) (Z.const g)) = smulHom _ (Z.const g) :=
    Twist.hom_ext fun V s i => by
      rw [Twist.coord_map_app, smulHom_app_apply, smulHom_app_apply, Twist.coord_smul]
      exact congrArg (· • Twist.coord s i) (map_restrictGlobal (homOfLE inf_le_left) _).symm
  refine (chiLen_congr O ((twistFunctor M).mapIso e)).symm.trans ?_
  refine (chiLen_eq_sum_range O 1 fun n hn =>
    cohOn.subsingleton₃ hS ⊤ n (h n hn) (h (n + 1) n.succ_pos)).trans ?_
  have e' := ((cohOn.exact₂ O hS ⊤ 0).linearEquivOfSurjective
    (cohOn.map_g_surjective O hS ⊤ 0 (h 1 one_pos))).length_eq
  have hr : LinearMap.range (cohOn.map O (Twist.map M
      (smulHom (structureModule Z.X) (Z.const g))) ⊤ 0) = LinearMap.range (LinearMap.lsmul O _ g) := by
    rw [hf]; rfl
  rw [Finset.sum_range_one, pow_zero, one_mul, ← Nat.cast_mul, Nat.cast_inj]
  refine (congrArg ENat.toNat (e'.symm.trans ?_)).trans
    ((ENat.toNat_mul _ _).trans (congrArg _ (ENat.toNat_natCast _)))
  exact (Submodule.quotEquivOfEq _ _ hr).length_eq.trans
    (((Submodule.quotEquivOfEq _ _ (Submodule.map_top _).symm).length_eq).trans
      (length_quotient_smul_top_dvr (coh (twist (structureModule Z.X) M) 0) g))
section Proj
open ProjSpace ProjCoh
variable (O) (N : ℕ)
abbrev formalTwistingSheaf : LB (projSpace O N).X := O1 O N
theorem algebraTop_projSpace : (projSpace O N).algebraTop = algebraSections O N ⊤ :=
  Algebra.algebra_ext _ _ fun r =>
    congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of O)).inv r))
      ((PSpace.str O N).app_eq_appLE (U := ⊤))
variable {O} in

theorem chiLen_projSpace {g : O} (hg : g ≠ 0) {j : ℕ} (hj : j ≤ N + 1) :
    chiLenPic O (divMod ((projSpace O (N + 1)).effConst g hg).1)
      (-(j : ℤ) • cls (formalTwistingSheaf O (N + 1)) (O1_isLB O _)) =
      if j = 0 then ((IsDiscreteValuationRing.addVal O g).toNat : ℤ) else 0 := by
  have hM := Twist.isLB_lbZPow (O1_isLB O (N + 1)) (-j)
  have H : ∀ A : Algebra O Γ(PSpace O (N + 1), ⊤), A = algebraSections O (N + 1) ⊤ →
      Module.Free O (coh (sheafO O (N + 1) (-j)) 0) ∧
      Module.finrank O (coh (sheafO O (N + 1) (-j)) 0) = (-j + (N + 1 : ℕ) : ℤ).toNat.choose (N + 1) := by
    rintro _ rfl
    exact ⟨inferInstance, finrank_coh_zero O (by omega) _⟩
  obtain ⟨h₁, h₂⟩ := H _ (algebraTop_projSpace O (N + 1))
  rw [← cls_lbZPow (O1_isLB O _) _ hM, chiLenPic_cls]
  refine (@chiLen_twist_effConst _ _ _ _ (projSpace O (N + 1)) _ hg _ hM
    (fun n hn => subsingleton_coh_of_neg_le O _ (by omega) hn) h₁).trans
    ((congrArg (fun n : ℕ => _ * (n : ℤ)) h₂).trans ?_)
  split_ifs with h
  · simp [h]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
variable {O} in

theorem vDeg_div_projSpace {g : O} (hg : g ≠ 0) :
    (projSpace O (N + 1)).vDeg ((projSpace O (N + 1)).div g hg)
      (c1 (formalTwistingSheaf O (N + 1)) (O1_isLB O _) ^ (N + 1)) =
      (IsDiscreteValuationRing.addVal O g).toNat := by
  rw [← Fin.prod_const, div, vDeg_ofEff_prod, if_pos (by simp),
    interLen_eq_multiDiff O _ fun _ => O1_isLB O _, multiDiff_apply, Finset.sum_eq_single ∅]
  · have := chiLen_projSpace N hg (j := 0) (by omega)
    simp only [Nat.cast_zero, neg_zero, zero_smul, if_true] at this
    simp [this]
  · intro S _ hS
    have := chiLen_projSpace N hg (j := S.card) (by simpa using S.card_le_univ)
    rw [if_neg (by simpa using hS), neg_smul, natCast_zsmul] at this
    simp [this]
  · simp
variable (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
theorem capDeg_divP_projSpace : ((projSpace O (N + 1)).toITh p).capDeg
    ((projSpace O (N + 1)).toITh p).divP (c1 (formalTwistingSheaf O (N + 1)) (O1_isLB O _) ^ (N + 1)) = 1 := by
  rw [capDeg_vp_toQ, divP, vDeg_div_projSpace]
  exact div_self (Nat.cast_ne_zero.2 (ramIdx_ne_zero O p))
theorem capDeg_divP_line : ((projSpace O 1).toITh p).capDeg ((projSpace O 1).toITh p).divP
    (c1 (formalTwistingSheaf O 1) (O1_isLB O 1)) = 1 := by
  rw [← pow_one (c1 _ _)]
  exact capDeg_divP_projSpace O 0 p
example : ((projSpace O 1).toITh p).capDeg (-((projSpace O 1).toITh p).divP)
      (c1 (formalTwistingSheaf O 1) (O1_isLB O 1)) = -1 ∧
    ((projSpace O 1).toITh p).capDeg ((projSpace O 1).toITh p).divP 1 = 0 :=
  ⟨by rw [map_neg, LinearMap.neg_apply, capDeg_divP_line],
    toITh_capDeg_eq_zero p _ (n := 0) (by simp) (Submodule.subset_span ⟨finZeroElim, by simp⟩)⟩
example (h : IsVB (toMod (formalTwistingSheaf O 1)) 1) :
    Formalism.BasicNotions.DV.ck ((FlagPair.ofSMul (Flag.ofBiprod h h) p (natCast_ne_zero O p)).toFPair p) 1
      (c1 (formalTwistingSheaf O 1) (O1_isLB O 1)) = 2 ∧
    Formalism.BasicNotions.DV.ck ((FlagPair.ofSMul (Flag.ofBiprod h h) p (natCast_ne_zero O p)).toFPair p) 2 1
      = 4 := by
  have hx (i : Fin 2) : smallCls _ ((Flag.ofBiprod h h).isLB_root i) =
      smallCls (formalTwistingSheaf O 1) (O1_isLB O 1) := by
    have e : Nonempty ((Flag.ofBiprod h h).gr i ≅ toMod (formalTwistingSheaf O 1)) := by
      fin_cases i
      exacts [(Flag.nonempty_gr_ofBiprod h h).1, (Flag.nonempty_gr_ofBiprod h h).2]
    exact (smallCls_eq_iff _ h.isLB_det).2 (((Flag.ofBiprod h h).isVB_gr i).lbIso_det_of_iso e.some)
      |>.trans ((smallCls_eq_iff _ _).2 (VB.lbIso_det_toMod (O1_isLB O 1))).symm
  have hx₁ (i) : ((FlagPair.ofSMul (Flag.ofBiprod h h) p (natCast_ne_zero O p)).toFPair p).x i =
    smallCls (formalTwistingSheaf O 1) (O1_isLB O 1) := hx i
  have hx₂ (i) : ((FlagPair.ofSMul (Flag.ofBiprod h h) p (natCast_ne_zero O p)).toFPair p).x' i =
    smallCls (formalTwistingSheaf O 1) (O1_isLB O 1) := hx i
  simp only [Formalism.BasicNotions.DV.ck, Formalism.BasicNotions.DV.Gk, FlagPair.toFPair_ofSMul_Dv, hx₁, hx₂,
    Finset.sum_range_succ, Finset.sum_range_zero]
  have h₁ := capDeg_divP_line O p
  have h₂ : ((projSpace O 1).toITh p).capDeg ((projSpace O 1).toITh p).divP
    (symOf (smallCls (formalTwistingSheaf O 1) (O1_isLB O 1))) = 1 := h₁
  simp only [pow_zero, pow_one, one_mul, mul_one, zero_add, Nat.sub_self, Nat.reduceSub, map_add,
    h₁, h₂]
  norm_num
example : ¬ (VertDiv.const (projSpace O 1) p (natCast_ne_zero O p)).IsIsom (.zero _) := fun h => by
  have := capDeg_divP_line O p
  rw [capDeg_vp_toQ, divP, ← VertDiv.cls_const, h.cls_eq, VertDiv.cls_zero] at this
  simp at this
omit [CharP (ResidueField O) p] in

example : (FlagModel.ofBiprod (VB.isVB_structureModule _) (VB.isVB_structureModule _)
    (projSpace O 1).toBase p (natCast_ne_zero O p)).relDim = 1 :=
  (relDim_toBase (Z := projSpace O 1)).trans (relDim_projSpace 1)
end Proj
example (p : ℕ) [Fact p.Prime] : haveI := charP_residueField_padicInt p
    ((projSpace ℤ_[p] 1).toITh p).dim = 2 ∧ ((projSpace ℤ_[p] 1).toITh p).divP ≠ 0 :=
  haveI := charP_residueField_padicInt p
  ⟨by simp, fun h => by
    have := capDeg_divP_line ℤ_[p] p
    rw [h, map_zero] at this
    exact zero_ne_one this⟩
end Model
end GlobalTheory.Vert


