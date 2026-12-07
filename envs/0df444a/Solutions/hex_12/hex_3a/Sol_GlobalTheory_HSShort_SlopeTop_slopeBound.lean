-- Prove2me | solution 1 for GlobalTheory.HSShort.SlopeTop.slopeBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:24:17.648535+00:00
-- url     : https://prove2.me/submissions/98f106f6-3ee6-4efd-9ae9-cf5a30847aa0

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRightInvOfSpan
import Definitions.hex_f9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDegreeGeHeightPolynomialVectorsDetStatement
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiformHeightLowerBoundStatement
import Definitions.hex_22.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamComplexTensorNormColumnUnitSpheresLeStatement
import Definitions.hex_a7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShortColumnsDetNeZeroHilbertSamuelStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDeepestFiltrationStepEqRationalStatement
import Definitions.hex_19.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdOfSpecialisations
import Definitions.hex_6a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClaimSOfNumbers
import Definitions.hex_51.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetRationalSectionsEqPowProductLinearFormsStatement
import Definitions.hex_7e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousCofactor
import Definitions.hex_5a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetIsMultiHomogeneous
import Definitions.hex_1e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffLinearSubstColumnMemIntegralLatticeStatement
import Definitions.hex_25.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialCountsDegreeAndWeightedSum
import Definitions.hex_cd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeLowerBoundTopLatticeOffHypersurface
import Theorems.hex_5c.hex_41.Thm_GlobalTheory_HSShort_SlopeTop_mh_pow
import Theorems.hex_4f.hex_2e.Thm_GlobalTheory_HSShort_SlopeTop_ht_pow
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_HSShort_SlopeTop_map_join
import Theorems.hex_c3.hex_82.Thm_GlobalTheory_HSShort_SlopeTop_eval_spec
import Theorems.hex_13.hex_27.Thm_GlobalTheory_HSShort_SlopeTop_algebraMap_eval
import Theorems.hex_6c.hex_51.Thm_GlobalTheory_HSShort_SlopeTop_sum_three
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_a5.hex_8a.Thm_GlobalTheory_Adelic_projTuple_spans
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_HSShortDiv_pow_dvd_of_specialisations
import Theorems.hex_dc.hex_c9.Thm_GlobalTheory_HSShortEnd_claimS_of_numbers
import Theorems.hex_67.hex_b7.Thm_GlobalTheory_HSShort_det_isMultiHomogeneous
import Theorems.hex_ca.hex_c9.Thm_GlobalTheory_HSShort_htMul
import Theorems.hex_39.hex_fe.Thm_GlobalTheory_HSShort_isMultiHomogeneous_cofactor
import Theorems.hex_de.hex_74.Thm_GlobalTheory_HSShort_monomial_counts
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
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
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_01.hex_36.Thm_GlobalTheory_T_coeff_linearSubst_column_mem_integralLattice
import Theorems.hex_65.hex_6c.Thm_GlobalTheory_T_det_rational_sections_eq_pow_product_linearForms
import Theorems.hex_59.hex_6f.Thm_GlobalTheory_T_exists_short_columns_det_ne_zero_hilbertSamuel
import Theorems.hex_ff.hex_77.Thm_GlobalTheory_T_finrank_deepestFiltrationStep_eq_rational
import Theorems.hex_f2.hex_38.Thm_GlobalTheory_T_hermFamComplexTensorNorm_column_unitSpheres_le
import Theorems.hex_41.hex_43.Thm_GlobalTheory_T_lattice_degree_ge_height_polynomialVectors_det
import Theorems.hex_cb.hex_9f.Thm_GlobalTheory_T_multiformHeight_lowerBound
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
attribute [local simp] BlockPoly.translEquiv_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.SlopeTop
namespace GlobalTheory.HSShort.SlopeTop
theorem _root_.solution : SlopeBound := by
  intro F A _ _ _ _ _ _ S hS δ f Q hδ hfh hfi hQ hflat
  classical
  obtain ⟨d, b, -⟩ := hS.shortT
  have hfin : Module.finrank F (S.V S.T) = d := by simpa using Module.finrank_eq_card_basis b
  have hc : ∀ i, ∃ g : A →ₗ[F] F, g ∘ₗ (S.V S.T).subtype = b.coord i := fun i => LinearMap.exists_extend _
  choose c hc using hc
  have hco : S.IsCo b c := by
    intro i x
    have := congrArg (fun g => g x) (hc i)
    simpa using this
  have hex : ∃ s : Fin S.D → Fin S.N → F, eval (fun p => s p.1 p.2) Q ≠ 0 := by
    by_contra h
    push_neg at h
    apply hQ
    apply MvPolynomial.funext
    intro x
    simpa using h (fun i k => x (i, k))
  have hbd : ∀ s : Fin S.D → Fin S.N → F, eval (fun p => s p.1 p.2) Q ≠ 0 → S.deepRank s ≤ d := by
    intro s hs
    obtain ⟨E, A', _, _, _, _, Φ, -, -, -⟩ := hflat s hs
    rw [← hfin]; exact (GlobalTheory.T.finrank_deepestFiltrationStep_eq_rational F A S hS E A' s δ Φ).2.2
  let P : ℕ → Prop := fun y => ∃ s : Fin S.D → Fin S.N → F, eval (fun p => s p.1 p.2) Q ≠ 0 ∧ S.deepRank s = y
  obtain ⟨s₁, hs₁⟩ := hex
  obtain ⟨s₀, hs₀, hy⟩ : P (Nat.findGreatest P d) := Nat.findGreatest_spec (hbd s₁ hs₁) ⟨s₁, hs₁, rfl⟩
  have hmax : ∀ s : Fin S.D → Fin S.N → F, eval (fun p => s p.1 p.2) Q ≠ 0 → S.deepRank s ≤ Nat.findGreatest P d :=
    fun s hs => Nat.le_findGreatest (hbd s hs) ⟨s, hs, rfl⟩
  obtain ⟨E₀, A₀, _, _, _, _, Φ₀, -, -, -⟩ := hflat s₀ hs₀
  obtain ⟨col, m, ix, hsh, hshort, hcard, hdet⟩ := GlobalTheory.T.exists_short_columns_det_ne_zero_hilbertSamuel F A S hS E₀ A₀ s₀ δ Φ₀ d b c hco
  rw [hy] at hcard
  have hdiv : f ^ S.expo ∣ S.det c col := by
    refine GlobalTheory.HSShortDiv.pow_dvd_of_specialisations F S.D S.N δ S.expo f (S.det c col) Q hδ hfh hfi hQ ?_
    intro s hs
    obtain ⟨E, A', _, _, _, _, Φ, c', hc', hsp⟩ := hflat s hs
    obtain ⟨γ, hγ⟩ := GlobalTheory.T.det_rational_sections_eq_pow_product_linearForms F A S hS E A' s δ Φ d b c hco col m ix hsh (hcard ▸ hmax s hs)
    refine ⟨E, inferInstance, inferInstance, γ / c' ^ S.expo, fun l => ?_⟩
    have h1 := hγ (fun k => algebraMap F E (l k))
    have h2 : aeval (join (fun i k => algebraMap F E (s i k)) (fun k => algebraMap F E (l k))) f =
        c' * ∏ p, ∑ k, algebraMap F E (l k) * Φ.y p k := by
      rw [← eval_spec, hsp]; simp [lin]
    rw [algebraMap_eval, algebraMap_eval, map_join, h1, h2, mul_pow]
    field_simp
  obtain ⟨G', hG'⟩ := hdiv
  obtain ⟨a, ha, hsum⟩ := GlobalTheory.HSShort.det_isMultiHomogeneous F A S d c col
  have hf0 : f ≠ 0 := hfi.ne_zero
  have hfe : IsMultiHomogeneous (fun _ => S.expo * δ) (f ^ S.expo) := mh_pow hfh S.expo
  have hdet' : f ^ S.expo * G' ≠ 0 := hG' ▸ hdet
  have ha2 : IsMultiHomogeneous a (f ^ S.expo * G') := hG' ▸ ha
  obtain ⟨a', ha', hadd⟩ := GlobalTheory.HSShort.isMultiHomogeneous_cofactor F (S.D + 1) S.N a (fun _ => S.expo * δ) (f ^ S.expo) G' hdet' ha2 hfe
  have hG0 : G' ≠ 0 := right_ne_zero_of_mul hdet'
  have hfe0 : f ^ S.expo ≠ 0 := left_ne_zero_of_mul hdet'
  have hht : ht S.w S.fr (S.det c col) = S.expo * ht S.w S.fr f + ht S.w S.fr G' := by
    rw [hG', (htMul F _ _ _ S.w S.fr S.abelian₂ hS.lat).1 _ _ _ _ hfe0 hG0 hfe ha', ht_pow hS.lat hf0 hfh]
  have hlowf := GlobalTheory.T.multiformHeight_lowerBound F (S.D + 1) S.N S.n S.w S.fr S.abelian₂ hS.lat (fun _ => δ) f hf0 hfh
  have hlowG := GlobalTheory.T.multiformHeight_lowerBound F (S.D + 1) S.N S.n S.w S.fr S.abelian₂ hS.lat a' G' hG0 ha'
  let bnd : ℕ → ℝ := fun j => if j = 0 then S.Lam0 else if j = S.D then S.LamD else S.LamT
  let Bd : Fin d → ℝ := fun k => Real.sqrt S.beta ^ (col k).t * bnd (col k).j
  have hbnd1 : ∀ j, 1 ≤ bnd j := by
    intro j; simp only [bnd]
    split_ifs
    · exact hS.hermSysHyp_one_le_lambdaZero
    · exact hS.one_le_LamD
    · exact hS.one_le_LamT
  have hsb : 1 ≤ Real.sqrt S.beta := Real.one_le_sqrt.mpr hS.one_le_beta
  have hBd : ∀ k, 0 < Bd k := fun k => mul_pos (pow_pos (by linarith) _) (by linarith [hbnd1 (col k).j])
  have htop := GlobalTheory.T.lattice_degree_ge_height_polynomialVectors_det F (S.V S.T) (S.nm S.T) (S.M S.T) d b (hS.full S.T le_rfl) (S.D + 1) S.N S.n S.w S.fr S.abelian₂
    hS.lat (Matrix.of fun i k => coordP S.mul (c i) (col k).β ((col k).x : A)) a Bd hdet ha hBd
    (fun k m' => GlobalTheory.T.coeff_linearSubst_column_mem_integralLattice F A S hS d b c hco (col k) (hshort k).1 m')
    (fun k σ u hu => (GlobalTheory.T.hermFamComplexTensorNorm_column_unitSpheres_le F A S hS d b c hco (col k) σ u hu).trans
      (mul_le_mul_of_nonneg_left ((hshort k).2 σ) (pow_nonneg (by linarith) _)))

  have hD1 := hS.one_le
  have hDT := hS.le_T
  have hnum := GlobalTheory.HSShort.monomial_counts S.D S.T hD1 hDT
  let PR : Fin d → Prop := fun k => k ∈ Set.range ix
  let QY : Fin d → Prop := fun k => (col k).j = S.D
  have hPR : ∀ k, PR k → (col k).j = 0 := by rintro k ⟨q, rfl⟩; exact hsh.x_j q
  have hPQ : ∀ k, PR k → ¬ QY k := fun k hk hq => by
    have h0 := hPR k hk; simp only [QY] at hq; omega
  have hRest : ∀ k, ¬ PR k → ¬ QY k → (col k).j = S.T := by
    intro k h1 h2
    rcases hsh.rest k h1 with h | h
    · exact absurd h.1 h2
    · exact h
  have hcardR : (Finset.univ.filter PR).card = (S.T - 1).choose S.D * δ := by
    have : (Finset.univ.filter PR) = Finset.univ.map ix := by ext k; simp [PR]
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      hnum.2.1]
  have hcardQ : (Finset.univ.filter QY).card = Nat.findGreatest P d := hcard
  have hcard3 := sum_three PR QY hPQ (fun _ => (1 : ℕ)) 1 1 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hcard3
  have ht3 := sum_three PR QY hPQ (fun k => (col k).t) S.T (S.T - S.D) 0
    (fun k hk => by have := (col k).add; have h0 := hPR k hk; omega)
    (fun k hk => by have := (col k).add; simp only [QY] at hk; omega)
    (fun k h1 h2 => by have := (col k).add; have hj := hRest k h1 h2; omega)
  simp only [smul_eq_mul, mul_zero, add_zero] at ht3
  have hl3 := sum_three PR QY hPQ (fun k => Real.log (Bd k)) (Real.log (Real.sqrt S.beta ^ S.T * S.Lam0))
    (Real.log (Real.sqrt S.beta ^ (S.T - S.D) * S.LamD)) (Real.log S.LamT)
    (fun k hk => by
      have := (col k).add; have h0 := hPR k hk
      have ht' : (col k).t = S.T := by omega
      simp [Bd, bnd, h0, ht'])
    (fun k hk => by
      have := (col k).add; simp only [QY] at hk
      have hD0 : S.D ≠ 0 := by omega
      have ht' : (col k).t = S.T - S.D := by omega
      simp [Bd, bnd, hk, hD0, ht'])
    (fun k h1 h2 => by
      have := (col k).add; have hj := hRest k h1 h2
      have hT0 : S.T ≠ 0 := by omega
      have hTD : S.T ≠ S.D := by omega
      have ht0 : (col k).t = 0 := by omega
      simp [Bd, bnd, hj, hT0, hTD, ht0])
  simp only [nsmul_eq_mul] at hl3
  have hcountRest : (Finset.univ.filter fun k => ¬ PR k ∧ ¬ QY k).card =
      d - (S.T - 1).choose S.D * δ - Nat.findGreatest P d := by omega
  have hcount : (S.T - 1).choose S.D * δ + Nat.findGreatest P d ≤ d := by omega
  have e1 : ∑ i, a i = (S.D + 1) * (S.expo * δ) + ∑ i, a' i := by
    rw [← Finset.sum_congr rfl (fun i _ => hadd i)]; simp [Finset.sum_add_distrib]
  have hsumE : S.expo * ((S.D + 1) * δ) + ∑ i, a' i =
      (S.T - 1).choose S.D * δ * S.T + Nat.findGreatest P d * (S.T - S.D) := by
    calc _ = ∑ i, a i := by rw [e1]; ring
      _ = _ := by rw [hsum, ht3, hcardR, hcardQ]
  have hlowf' : -(cst (S.n : ℝ) S.abelian₂ * (((S.D : ℝ) + 1) * δ)) ≤ ht S.w S.fr f := by
    have := hlowf
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have hlowG' : -(cst (S.n : ℝ) S.abelian₂ * ((∑ i, a' i : ℕ) : ℝ)) ≤ ht S.w S.fr G' := by
    rw [Nat.cast_sum]; exact hlowG
  have htop' : ht S.w S.fr (S.det c col) - ∑ k, Real.log (Bd k) ≤ deg (S.nm S.T) (S.M S.T) := htop
  rw [hht, hl3, hcardR, hcardQ, hcountRest] at htop'
  have hn1 : (1 : ℝ) ≤ S.n := by
    have : 1 ≤ S.n := by
      by_contra h
      have h0 : S.n = 0 := by omega
      have hsp := hS.lat.spans
      have hN := hS.lat.pos
      have hem : Set.range S.w.col = ∅ := by
        rw [Set.range_eq_empty_iff, h0]; infer_instance
      rw [hem, Submodule.span_empty] at hsp
      have hmem : (Pi.single (⟨0, hN⟩ : Fin S.N) 1 : Fin S.N → F) ∈ (⊥ : Submodule F (Fin S.N → F)) :=
        hsp ▸ Submodule.mem_top
      simp at hmem
    exact_mod_cast this
  have hres := GlobalTheory.HSShortEnd.claimS_of_numbers S.T S.D δ d (Nat.findGreatest P d) (∑ i, a' i) (S.n : ℝ) S.abelian₂ S.beta S.Lam0 S.LamD S.LamT
    (ht S.w S.fr f) (ht S.w S.fr G') (deg (S.nm S.T) (S.M S.T)) hD1 hDT hδ hn1 hS.lat.one_le hS.one_le_beta
    hS.hermSysHyp_one_le_lambdaZero hS.one_le_LamD hS.one_le_LamT hcount S.expo (by simpa [Sys.expo] using hnum.2.2) hsumE
    hlowf' hlowG' htop'
  rw [hfin]
  exact hres
end GlobalTheory.HSShort.SlopeTop
