-- Prove2me | Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:49:46.859212+00:00
-- url     : https://prove2.me/theorems/d82dc675-d8e2-58d1-a4f2-b738bc3ce13d
-- title:
--   Herm Sys Hyp One Le Lambda Zero
-- statement:
--   Definitions and structural lemmas for Herm Sys Hyp One Le Lambda Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HermSysHypOneLeLambdaZero.lean

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_43.hex_01.Thm_GlobalTheory_Adelic_projSys_indep
import Theorems.hex_a5.hex_8a.Thm_GlobalTheory_Adelic_projTuple_spans
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_Cartier_SecMaps_on
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_8f.hex_51.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mulBound
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_f8.hex_50.Thm_GlobalTheory_ProjVar_CxExt_lift_of
import Theorems.hex_a9.hex_97.Thm_GlobalTheory_ProjVar_CxExt_map_of
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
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
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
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
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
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
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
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
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermTools.IsExtension.basis_apply
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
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
attribute [local simp] GlobalTheory.Vanishing.ProdChart.mulEquiv_apply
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
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice
namespace GlobalTheory.HSShort
def ht {F : Type} [Field F] [NumberField F] {B N n : ℕ} (w : Matrix (Fin N) (Fin n) F)
    (A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (G : MvPolynomial (Fin B × Fin N) F) : ℝ := formHeight 0 w A G
def cst (n Λ : ℝ) : ℝ := Real.log (n * Λ) + (Real.log n + 1) / 2
structure Lat {F : Type} [Field F] [NumberField F] {N n : ℕ} (w : Matrix (Fin N) (Fin n) F)
    (A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (Λ : ℝ) : Prop where
  pos : 0 < N
  spans : Submodule.span F (Set.range w.col) = ⊤
  det : ∀ σ, (A σ).det ≠ 0
  le : ∀ k σ, frameNorm (A σ) (fun j => σ (w j k)) ≤ Λ
  one_le : 1 ≤ Λ
def HtMul : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B N n : ℕ) (w : Matrix (Fin N) (Fin n) F) (A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ)
    (Λ : ℝ), Lat w A Λ → (∀ (a a' : Fin B → ℕ) (G G' : MvPolynomial (Fin B × Fin N) F), G ≠ 0 → G' ≠ 0 →
      IsMultiHomogeneous a G → IsMultiHomogeneous a' G' → ht w A (G * G') = ht w A G + ht w A G') ∧
    ∀ c : F, c ≠ 0 → ht w A (C c : MvPolynomial (Fin B × Fin N) F) = 0
def HtLow : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B N n : ℕ) (w : Matrix (Fin N) (Fin n) F) (A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ)
    (Λ : ℝ), Lat w A Λ → ∀ (a : Fin B → ℕ) (G : MvPolynomial (Fin B × Fin N) F), G ≠ 0 → IsMultiHomogeneous a G →
      -(cst n Λ * ∑ b, (a b : ℝ)) ≤ ht w A G
abbrev GenK (F : Type) [Field F] (D N : ℕ) : Type := FractionRing (MvPolynomial (Fin D × Fin N) F)
def gen (F : Type) [Field F] (D N : ℕ) : Fin D → Fin N → GenK F D N :=
  fun i j => algebraMap (MvPolynomial (Fin D × Fin N) F) _ (X (i, j))
def normForm (K : Type) [Field K] {O : Type} [CommRing O] [Algebra K O] [Module.Finite K O] {N : ℕ} (r : Fin N → O) :
    MvPolynomial (Fin 1 × Fin N) K :=
  (∑ j, (X ((0 : Fin 1), j) : MvPolynomial (Fin 1 × Fin N) K) •
    (Algebra.leftMulMatrix (Module.finBasis K O) (r j)).map (C : K → MvPolynomial (Fin 1 × Fin N) K)).det
def Primitive {F : Type} [Field F] {D N : ℕ} (G : MvPolynomial (Fin (D + 1) × Fin N) F) : Prop :=
  ∀ a : MvPolynomial (Fin D × Fin N) F, rename (Prod.map Fin.castSucc id) a ∣ G → IsUnit a
def IsCh {F : Type} [Field F] {D N : ℕ} {O : Type} [CommRing O] [Algebra (GenK F D N) O] [Module.Finite (GenK F D N) O]
    (r : Fin N → O) (G : MvPolynomial (Fin (D + 1) × Fin N) F) : Prop :=
  (∃ c : GenK F D N, c ≠ 0 ∧ spec (gen F D N) G = C c * normForm (GenK F D N) r) ∧ Primitive G
structure IsSection {F K : Type} [Field F] [Field K] [Algebra F K] {D N : ℕ} (I : Ideal (MvPolynomial (Fin N) F))
    (s : Fin D → Fin N → K) {O : Type} [CommRing O] [Algebra K O] (r : Fin N → O) (e : ℕ) : Prop where
  ne : ∀ τ : O →ₐ[K] AlgebraicClosure K, (fun j => τ (r j)) ≠ 0
  on : ∀ τ : O →ₐ[K] AlgebraicClosure K, ∀ g ∈ I, aeval (fun j => τ (r j)) g = 0
  cut : ∀ i, ∑ j, s i j • r j = 0
  count : ∀ y : Fin N → AlgebraicClosure K, y ≠ 0 → (∀ g ∈ I, aeval y g = 0) →
    (∀ i, ∑ j, algebraMap K _ (s i j) * y j = 0) →
    Nat.card {τ : O →ₐ[K] AlgebraicClosure K // ∃ c : AlgebraicClosure K, (fun j => τ (r j)) = c • y} = e
def ChowPower : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (D N d : ℕ) (I : Ideal (MvPolynomial (Fin N) F))
    (f : MvPolynomial (Fin (D + 1) × Fin N) F), IsChowForm I D d f →
    ∀ (O : Type) [CommRing O] [Algebra (GenK F D N) O] [Module.Finite (GenK F D N) O] [Algebra.Etale (GenK F D N) O]
      (r : Fin N → O) (e : ℕ), 1 ≤ e → IsSection I (gen F D N) r e →
      Module.finrank (GenK F D N) O = e * d ∧ IsCh r (f ^ e) ∧
        ∀ G, IsCh r G → (∃ c : F, c ≠ 0 ∧ G = C c * f ^ e) ∧ IsMultiHomogeneous (fun _ => Module.finrank (GenK F D N) O) G
def HeightTie : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : HermSys F) (Λ : ℝ), Lat T.w T.A Λ → ∀ h, T.IsHeight h →
    ∀ (d e : ℕ) (f : MvPolynomial (Fin (T.D + 1) × Fin T.N) F) (c : F), IsChowForm T.imageIdeal T.D d f → 1 ≤ e → c ≠ 0 →
      ht T.w T.A (C c * f ^ e) / (((T.D : ℝ) + 1) * (e * d : ℕ)) = h - (harmonic (T.N - 1) : ℝ) / 2 ∧
      h - (Real.log T.n + 1) / 2 ≤ ht T.w T.A (C c * f ^ e) / (((T.D : ℝ) + 1) * (e * d : ℕ))
structure SimpleAt {F : Type} [Field F] [NumberField F] (T : Tuple F) (δ : ℕ) (f : MvPolynomial (Fin (T.D + 1) × Fin T.N) F)
    (E : Type) [Field E] [Algebra F E] (s : Fin T.D → Fin T.N → E) : Prop where
  good : T.IsGoodSection E s
  card : (T.geomPts E (T.linSection E s)).ncard = δ
  inj : (T.toLinSys.baseChange E).InjOnPts (T.geomPts E (T.linSection E s))
  fac : ∃ c : AlgebraicClosure E, c ≠ 0 ∧ spec (fun i j => algebraMap E (AlgebraicClosure E) (s i j)) f =
    C c * ∏ᶠ x ∈ T.geomPts E (T.linSection E s), lin (T.coords (LinSys.toBase x : T.Pt (AlgebraicClosure E)).1)
def Bertini : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : Tuple F), T.IsGeometric → T.Birational →
    ∀ (δ : ℕ) (f : MvPolynomial (Fin (T.D + 1) × Fin T.N) F), IsChowForm T.imageIdeal T.D δ f →
      (δ : ℤ) = T.del ∧ ∃ Q : MvPolynomial (Fin T.D × Fin T.N) F, Q ≠ 0 ∧
        ∀ (E : Type) [Field E] [Algebra F E] (s : Fin T.D → Fin T.N → E),
          aeval (fun p : Fin T.D × Fin T.N => s p.1 p.2) Q ≠ 0 → SimpleAt T δ f E s
def BertiniNF : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : Tuple F), T.IsGeometric → T.Birational →
    ∀ (δ : ℕ) (f : MvPolynomial (Fin (T.D + 1) × Fin T.N) F), IsChowForm T.imageIdeal T.D δ f →
      (δ : ℤ) = T.del ∧ ∃ Q : MvPolynomial (Fin T.D × Fin T.N) F, Q ≠ 0 ∧
        ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (s : Fin T.D → Fin T.N → E),
          aeval (fun p : Fin T.D × Fin T.N => s p.1 p.2) Q ≠ 0 → SimpleAt T δ f E s
section Words
variable {K A : Type} [Field K] [AddCommGroup A] [Module K A] {N : ℕ} (mul : (Fin N → K) →ₗ[K] Module.End K A)
def word {t : ℕ} (u : Fin t → Fin N → K) : Module.End K A := (List.ofFn fun i => mul (u i)).prod
def pw {D : ℕ} (s : Fin D → Fin N → K) (α : Fin D →₀ ℕ) : Module.End K A := (List.ofFn fun i => mul (s i) ^ α i).prod
def coordP {B t : ℕ} (c : A →ₗ[K] K) (β : Fin t → Fin B) (m : A) : MvPolynomial (Fin B × Fin N) K :=
  ∑ e : Fin t → Fin N, C (c (word mul (fun i => Pi.single (e i) 1) m)) * ∏ i, X (β i, e i)
end Words
structure Sys (F A : Type) [Field F] [NumberField F] [AddCommGroup A] [Module F A] [Module (𝓞 F) A] [IsScalarTower (𝓞 F) F A] where

  N : ℕ

  n : ℕ

  D : ℕ

  T : ℕ

  w : Matrix (Fin N) (Fin n) F

  fr : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ

  mul : (Fin N → F) →ₗ[F] Module.End F A

  V : ℕ → Submodule F A

  M : ∀ j, Submodule (𝓞 F) (V j)

  nm : ∀ j, HermFam F (V j)

  beta : ℝ

  abelian₂ : ℝ

  Lam0 : ℝ

  LamD : ℝ

  LamT : ℝ
def ClaimS (T D : ℕ) (n Λ β Λ₀ ΛD ΛT δ h d deg : ℝ) : Prop :=
  0 ≤ 1 - ((T - 1).choose D : ℝ) * δ / d ∧ 1 - ((T - 1).choose D : ℝ) * δ / d ≤ 1 ∧
    (1 - (1 - ((T - 1).choose D : ℝ) * δ / d)) * (T * h - D * (D + 1) * cst n Λ - Real.log Λ₀ - T / 2 * Real.log β) -
      (1 - ((T - 1).choose D : ℝ) * δ / d) * (T * cst n Λ + T / 2 * Real.log β + Real.log ΛD + Real.log ΛT) ≤ deg / d
namespace Sys
variable {F A : Type} [Field F] [NumberField F] [AddCommGroup A] [Module F A] [Module (𝓞 F) A] [IsScalarTower (𝓞 F) F A]
  (S : Sys F A)
def Short (j : ℕ) (Λ : ℝ) : Prop :=
  ∃ (r : ℕ) (b : Module.Basis (Fin r) F (S.V j)), ∀ i, b i ∈ S.M j ∧ ∀ σ, (S.nm j).nrm σ (b i) ≤ Λ
structure Hyp : Prop where
  one_le : 1 ≤ S.D
  le_T : S.D + 1 ≤ S.T
  lat : Lat S.w S.fr S.abelian₂
  comm : ∀ u v, S.mul u * S.mul v = S.mul v * S.mul u
  full : ∀ j ≤ S.T, IsFull (S.M j)
  stable : ∀ j < S.T, ∀ k, ∀ f ∈ S.M j, ∃ g ∈ S.M (j + 1), (g : A) = S.mul (S.w.col k) f
  bound : ∀ σ, ∀ j < S.T, ∀ (u : Fin S.N → ℂ) (m : ℕ) (c : Fin m → ℂ) (f : Fin m → S.V j) (g : Fin S.N × Fin m → S.V (j + 1)),
    (∀ k i, (g (k, i) : A) = S.mul (Pi.single k 1) (f i)) →
      cnrm (S.nm (j + 1)) σ (fun t => u t.1 * c t.2) g ≤ Real.sqrt S.beta * frameNorm (S.fr σ) u * cnrm (S.nm j) σ c f
  one_le_beta : 1 ≤ S.beta
  hermSysHyp_one_le_lambdaZero : 1 ≤ S.Lam0
  one_le_LamD : 1 ≤ S.LamD
  one_le_LamT : 1 ≤ S.LamT
  short0 : S.Short 0 S.Lam0
  shortD : S.Short S.D S.LamD
  shortT : S.Short S.T S.LamT
structure Col where

  j : ℕ

  t : ℕ
  add : j + t = S.T

  β : Fin t → Fin (S.D + 1)

  x : S.V j
def IsCo {d : ℕ} (b : Module.Basis (Fin d) F (S.V S.T)) (c : Fin d → A →ₗ[F] F) : Prop := ∀ i (x : S.V S.T), c i x = b.repr x i
def det {d : ℕ} (c : Fin d → A →ₗ[F] F) (col : Fin d → S.Col) : MvPolynomial (Fin (S.D + 1) × Fin S.N) F :=
  (Matrix.of fun i k => coordP S.mul (c i) (col k).β ((col k).x : A)).det
def Col.HasType {S : Sys F A} (κ : S.Col) (α : Fin S.D →₀ ℕ) : Prop :=
  ∀ i : Fin S.D, (Finset.univ.filter fun q => κ.β q = i.castSucc).card = α i
structure Flat (E A' : Type) [Field E] [Algebra F E] [AddCommGroup A'] [Module E A'] (s : Fin S.D → Fin S.N → E) (δ : ℕ) where

  ι : A →ₛₗ[algebraMap F E] A'
  indep : ∀ (m : ℕ) (v : Fin m → S.V S.T), LinearIndependent F v → LinearIndependent E fun i => ι (v i)

  mul : (Fin S.N → E) →ₗ[E] Module.End E A'
  comm : ∀ u v, mul u * mul v = mul v * mul u
  mul_ι : ∀ u x, mul (fun k => algebraMap F E (u k)) (ι x) = ι (S.mul u x)

  y : Fin δ → Fin S.N → E
  y_ne : ∀ p, y p ≠ 0

  res : A' →ₗ[E] (Fin δ → E)
  onto : (Submodule.span E (ι '' S.V 0)).map res = ⊤

  U : ℕ → Submodule E A'

  sym : ∀ a, U a →ₗ[E] (MonoDeg (Fin S.D) a × Fin δ → E)
  le : ∀ a < S.T - S.D, U (a + 1) ≤ U a
  ker : ∀ a < S.T - S.D, ∀ x : U a, sym a x = 0 ↔ x.1 ∈ U (a + 1)
  mono : ∀ a < S.T - S.D, ∀ (α : MonoDeg (Fin S.D) a) (l : Fin (S.T - a) → Fin S.N → E), ∀ m ∈ Submodule.span E (ι '' S.V 0),
    ∃ h : pw mul s α.1 (word mul l m) ∈ U a, ∀ α' p,
      sym a ⟨_, h⟩ (α', p) = if α'.1 = α.1 then (∏ q, ∑ k, l q k * y p k) * res m p else 0
  div : U (S.T - S.D) = ⨆ α : MonoDeg (Fin S.D) (S.T - S.D), (Submodule.span E (ι '' S.V S.D)).map (pw mul s α.1)
def FlatAt (δ : ℕ) (f : MvPolynomial (Fin (S.D + 1) × Fin S.N) F) (s : Fin S.D → Fin S.N → F) : Prop :=
  ∃ (E A' : Type) (_ : Field E) (_ : Algebra F E) (_ : AddCommGroup A') (_ : Module E A')
    (Φ : S.Flat E A' (fun i k => algebraMap F E (s i k)) δ) (c : E), c ≠ 0 ∧
      spec (fun i k => algebraMap F E (s i k)) f = C c * ∏ p, lin (Φ.y p)
structure Shape {d : ℕ} (δ : ℕ) (col : Fin d → S.Col) (m : Fin δ → S.V 0)
    (ix : (Σ a : Fin (S.T - S.D), MonoDeg (Fin S.D) a) × Fin δ ↪ Fin d) : Prop where
  x_j : ∀ q, (col (ix q)).j = 0
  x_vec : ∀ q, ((col (ix q)).x : A) = m q.2
  x_type : ∀ q, (col (ix q)).HasType q.1.2.1
  rest : ∀ k, k ∉ Set.range ix → ((col k).j = S.D ∧ ∀ q, (col k).β q ≠ Fin.last S.D) ∨ (col k).j = S.T
def ShortCols {d : ℕ} (col : Fin d → S.Col) : Prop :=
  ∀ k, (col k).x ∈ S.M (col k).j ∧ ∀ σ, (S.nm (col k).j).nrm σ (col k).x ≤
    if (col k).j = 0 then S.Lam0 else if (col k).j = S.D then S.LamD else S.LamT
def deepRank (s : Fin S.D → Fin S.N → F) : ℕ :=
  Module.finrank F (⨆ α : MonoDeg (Fin S.D) (S.T - S.D), (S.V S.D).map (pw S.mul s α.1) : Submodule F A)
def expo : ℕ := ∑ a ∈ Finset.range (S.T - S.D), (a + S.D - 1).choose (S.D - 1) * (S.T - a)
end Sys
def SlopeBound : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [AddCommGroup A] [Module F A] [Module (𝓞 F) A] [IsScalarTower (𝓞 F) F A]
    (S : Sys F A), S.Hyp → ∀ (δ : ℕ) (f : MvPolynomial (Fin (S.D + 1) × Fin S.N) F) (Q : MvPolynomial (Fin S.D × Fin S.N) F),
      1 ≤ δ → IsMultiHomogeneous (fun _ => δ) f → Irreducible f → Q ≠ 0 →
      (∀ s : Fin S.D → Fin S.N → F, eval (fun p => s p.1 p.2) Q ≠ 0 → S.FlatAt δ f s) →
      0 < Module.finrank F (S.V S.T) ∧
        ClaimS S.T S.D S.n S.abelian₂ S.beta S.Lam0 S.LamD S.LamT δ (ht S.w S.fr f / (((S.D : ℝ) + 1) * δ))
          (Module.finrank F (S.V S.T)) (deg (S.nm S.T) (S.M S.T))
structure GeoHyp {F : Type} [Field F] [NumberField F] (X : Data F) (Λ₀ : ℝ) : Prop where
  totallyComplex : IsTotallyComplex F
  bir : X.Birational
  nef : IsNef F X.LA
  big : IsBig F X.LA
  nef₂ : IsNef F X.L₂
  big₂ : IsBig F X.L₂
  mulStable : X.MulStable
  mulBound : X.MulBound fun _ => X.beta
  normsLe : X.NormsLe
  one_le_Lam : 1 ≤ X.abelian₂
  hermSysHyp_one_le_lambdaZero : 1 ≤ Λ₀
  short0 : X.ShortFamily 0 Λ₀
  shortD : X.ShortFamily X.D X.LamD
  shortT : X.ShortFamily X.T X.LamT
def GeoBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (X : Data F) (Λ₀ : ℝ), GeoHyp X Λ₀ → ∀ h, X.IsHeight h →
    Formalism.NormVectorIdentities.Items.HSClaimS 26 X.T X.D X.n 1 X.abelian₂ X.beta X.LamD X.LamT (Real.log Λ₀) X.del h X.d (X.degM X.T)
example {K A : Type} [Field K] [AddCommGroup A] [Module K A] {N : ℕ} (mul : (Fin N → K) →ₗ[K] Module.End K A)
    (u : Fin 0 → Fin N → K) : word mul u = 1 := by simp [word]
end GlobalTheory.HSShort


