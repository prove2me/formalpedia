-- Prove2me | solution 1 for UpperTheory.exists_pkgCs_of_degree_bound_at_inert_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:59:31.546387+00:00
-- url     : https://prove2.me/submissions/f5a42aa0-2615-436e-9628-10d23a1781c0

import Mathlib
import Definitions.hex_99.hex_89.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowDefs
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_4e.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFlagS
import Definitions.hex_33.hex_57.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsOrbitLabellingAtInertPrimeOfOddOrder
import Definitions.hex_ab.hex_27.Def_Development_AutomorphicArithmetic_OrbitLabellings_LabelSetGeoOfEvenOfRankOKOfNotDvdDiscr
import Definitions.hex_e8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsCanonGaugeMapFB
import Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CmHostIdempotentTraceEqOne
import Definitions.hex_ea.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsClosedCompleteFieldOverPlace
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabellingInertFrobeniusNotConj
import Definitions.hex_6a.hex_f6.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsPkgCsOfDegreeBoundAtInertPrimes
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_ae.hex_09.Thm_Formalism_HC_Frame_card_A
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_62.hex_56.Thm_Formalism_L2_FormalSeriesBounds_Agr_trans
import Theorems.hex_7b.hex_e4.Thm_Formalism_L2_FormalSeriesBounds_CocycleSliceMultiplication_z2
import Theorems.hex_cc.hex_83.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_symm
import Theorems.hex_67.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_trans
import Theorems.hex_52.hex_3c.Thm_Formalism_L2_FormalSeriesBounds_UnitSeriesFrobeniusLemmas_hz1
import Theorems.hex_45.hex_c9.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_Pl_key
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_11.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_symm
import Theorems.hex_84.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_trans
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_89.hex_44.Thm_GlobalTheory_ChartBaseChange_exists_baseChange
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d5.hex_6e.Thm_GlobalTheory_FieldModel_exists_baseChange
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_55.hex_2f.Thm_GlobalTheory_GoodDepth_ne_two_of_not_small
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_15.hex_7e.Thm_GlobalTheory_InertLabelling_exists_reps
import Theorems.hex_72.hex_de.Thm_GlobalTheory_InertLabelling_inPsi_conj_iff
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a4.hex_43.Thm_GlobalTheory_LevelsOrbits_pos_mod
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_6e.hex_6f.Thm_GlobalTheory_PlaceClosedField_exists_closed_field_over_place
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_b3.hex_56.Thm_GlobalTheory_QuadDeriv_hUp
import Theorems.hex_fc.hex_76.Thm_GlobalTheory_QuadTrace_cmHost_idempotent_trace_eq_one
import Theorems.hex_8b.hex_f1.Thm_GlobalTheory_Retract_exists_baseChange
import Theorems.hex_97.hex_af.Thm_GlobalTheory_RowAt_gap_sums
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_34.hex_38.Thm_GlobalTheory_TauValues_even_iff
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_45.hex_72.Thm_GlobalTheory_ZH_RatModel_val_add
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_03.hex_86.Thm_GlobalTheory_gaussAddValFrac_algebraMap
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_83.hex_74.Thm_P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
import Theorems.hex_29.hex_d0.Thm_UpperTheory_G2_RowLab_inPsi_conj_iff
import Theorems.hex_b9.hex_9f.Thm_UpperTheory_G2_RowLab_pos_mod
import Theorems.hex_da.hex_54.Thm_UpperTheory_exists_orbit_labelling_at_inert_prime_of_odd_order
import Theorems.hex_cd.hex_9b.Thm_UpperTheory_labelSetGeo_of_even_of_rankOK_of_not_dvd_discr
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.gaussAddValFrac_algebraMap
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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


section
open scoped BigOperators
open Classical
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth UpperTheory.G2 NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace UpperTheory.OrbitFamilyRestriction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
private theorem card_reps (P : RF.Par) (Z : Finset P.Pl) (h : RF.IsReps P Z) : Z.card * P.d = Fintype.card P.Pl := by
  haveI := P.nz
  have hbij : Function.Bijective (fun x : {z // z ∈ Z} × ZMod P.d => P.pos x.1.1 x.2.val) := by
    constructor
    · rintro ⟨⟨z1, hz1⟩, s1⟩ ⟨⟨z2, hz2⟩, s2⟩ heq
      obtain ⟨q, -, hq⟩ := h (P.pos z1 s1.val)
      have e1 := hq (z1, s1) ⟨hz1, rfl⟩
      have e2 := hq (z2, s2) ⟨hz2, by simpa using heq.symm⟩
      have e := e1.trans e2.symm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
    · intro w
      obtain ⟨q, ⟨hq1, hq2⟩, -⟩ := h w
      exact ⟨(⟨q.1, hq1⟩, q.2), hq2⟩
  have hc := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_coe, ZMod.card] at hc
  exact hc
private theorem exists_rowFamS (hUp : ∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p)
    {Dw : Datum H} {lv : Level H} (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)] :
    AllPts Xo c fun N j l pl a nW ν => N.cls l = PrimeClass.inertClass → Odd (N.ordP l) →
      ∃ (Z : Finset (parOf N j l).Pl) (tau : {z // z ∈ Z} → ZMod (2 * (parOf N j l).d) → (E →+* ℂ))
        (R : RowFamS (parOf N j l) l Z), RF.IsReps (parOf N j l) Z ∧
        Function.Bijective (fun x : {z // z ∈ Z} × ZMod (2 * (parOf N j l).d) => tau x.1 x.2) ∧
        (∀ o s, InPsi H (tau o s) ↔ Even s.val) ∧
        (∀ o s, Even s.val → tau o s = pl (N.pos l o.1 (s.val % N.ordP l))) ∧
        (∀ o s, (R.X o).rkF 0 s = Dw.mult (tau o s)) ∧
        ValBlocksS ((parOf N j l).d : ZMod (2 * (parOf N j l).d)) R.X R.F nW (fun o s => gaT Dw a (tau o s)) ν := by
  intro hstar N j pl a hj1 hjm htie hp hq hdom la hsmall hqq hdd hM hin5 T io e hover y halg C3 nW ν hν hcls hodd
  obtain ⟨C, hF, hCZ, V, ι, hVl, hemb, halgc, hcpl, hMM, hvm, hnu⟩ :=
    GlobalTheory.PlaceClosedField.exists_closed_field_over_place E H Dw lv Xo c la T io e hover
  have hl2 : V.l ≠ 2 := hVl ▸ ne_two_of_not_small hsmall
  have hνC := hnu y C3 lv.M a nW ν hν
  have hvM : V.v (lv.M : C) = 0 := hvm _ hM
  obtain ⟨Y, hY⟩ := GlobalTheory.ChartBaseChange.exists_baseChange E H Dw lv Xo c T io y C3 C V ι hemb halgc hcpl hl2
    (GlobalTheory.QuadTrace.cmHost_idempotent_trace_eq_one E H hstar) lv.M hvM
  rw [← hVl] at hcls hodd ⊢
  haveI : NeZero (N.ordP V.l) := ⟨hodd.pos.ne'⟩
  haveI : NeZero (2 * N.ordP V.l) := ⟨by have := hodd.pos; omega⟩
  obtain ⟨Z, hZ⟩ := GlobalTheory.InertLabelling.exists_reps N V.l
  have hZ' : RF.IsReps (parOf N j V.l) Z := hZ
  obtain ⟨lab, hari, hhd, hn, hj, hj', hbig, htau, hsurj, hdisc⟩ :=
    UpperTheory.exists_orbit_labelling_at_inert_prime_of_odd_order E H lv c N pl htie la T io C V ι hemb hcpl hVl hl2 hMM hcls hodd j Z hZ' (N.R.k - 1) j (N.R.m - j)
  have hinP : ∀ o s, lab.tau o s ↑H.rt = H.rt0 ↔ Even s.val := by
    intro o s
    rw [htau o s]
    split_ifs with he
    · simp only [he, iff_true]
      exact (htie.psi _).2 ⟨_, rfl⟩
    · simp only [he, iff_false]
      exact fun h => (RowLab.inPsi_conj_iff (H := H) _).1 h ((htie.psi _).2 ⟨_, rfl⟩)
  have hmult : ∀ o s, Dw.mult (lab.tau o s) = if Even s.val then Dw.p else Dw.q := by
    intro o s
    simp only [Datum.mult, hinP]
  have h2 : ((N.ordP V.l : ℕ) : ZMod (2 * N.ordP V.l)) + (N.ordP V.l : ℕ) = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have hpar : ∀ s : ZMod (2 * N.ordP V.l), Even (s - ((N.ordP V.l : ℕ) : ZMod (2 * N.ordP V.l))).val ↔ ¬Even s.val := by
    intro s
    have e1 : s - ((N.ordP V.l : ℕ) : ZMod (2 * N.ordP V.l)) = s + (N.ordP V.l : ℕ) := by
      rw [sub_eq_iff_eq_add, add_assoc, h2, add_zero]
    have hlt : N.ordP V.l < 2 * N.ordP V.l := by have := hodd.pos; omega
    rw [e1, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.even_iff, Nat.even_iff,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
    obtain ⟨t, ht⟩ := hodd
    omega
  have hk3 := N.R.m_add_three_le_k
  have hrank : lab.RankOK Dw := by
    intro o
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g s
      rw [hbig, hbig]
      fin_cases g <;> simp
    · intro s hs
      rw [hbig] at hs
      simp only [iff_true] at hs
      rw [hmult, if_pos hs, hn, hj, hp]
      simp only [Ranks.sigW]
      omega
    · intro s hs
      rw [hbig] at hs
      simp only [iff_true] at hs
      rw [hmult, if_neg hs, hj', hq]
      simp only [Ranks.sigW]
    · intro s hs
      rw [hbig] at hs
      simp at hs
      rw [hhd, hmult, if_pos ((hpar s).2 (Nat.not_even_iff_odd.2 hs)), hn, hj, hp]
      simp only [Ranks.sigW]
      omega
    · intro s hs
      rw [hbig] at hs
      simp at hs
      rw [hhd, hmult, if_neg (fun h => (hpar s).1 h hs), hj', hq]
      simp only [Ranks.sigW]
  have hbig0 : ∀ o s, lab.big o 0 s ↔ Even s.val := fun o s => by rw [hbig]; simp
  have hlt : lab.j' < lab.n := by rw [hj', hn]; omega
  have hmono : ∀ τ, ∀ i k, i ≤ k → k < Dw.mult τ → a (τ, k) ≤ a (τ, i) :=
    fun τ i k hik hk => hdom τ ⟨i, by omega⟩ ⟨k, hk⟩ (Fin.mk_le_mk.2 hik)
  have hsupp : ∀ o s k', gaT Dw a (lab.tau o s) k' ≠ 0 → 1 ≤ k' ∧ k' ≤ Dw.mult (lab.tau o s) :=
    fun o s k' h => (GlobalTheory.RowAt.gap_sums _ _ (hmono _)).1 k' h
  have hwt : WtTieS Dw.mult lab.tau (fun o s => gaT Dw a (lab.tau o s)) fun τ i => a (τ, i) := by
    refine ⟨fun o s i hi => ?_, fun σ hσ => ?_⟩
    · exact (((GlobalTheory.RowAt.gap_sums _ _ (hmono _)).2 _ le_rfl).1 i hi).symm
    · obtain ⟨x, hx⟩ := hsurj σ
      exact absurd hx (hσ x.1 x.2)
  obtain ⟨X, F, hX, hval⟩ := UpperTheory.labelSetGeo_of_even_of_rankOK_of_not_dvd_discr hUp E H Dw lv Xo c hstar T io y C3 C V ι hemb lv.M Y hY halg
    {z // z ∈ Z} (2 * N.ordP V.l) lab hari hdisc ⟨N.ordP V.l, by ring⟩ hrank hbig0 hlt a
    (fun o s => gaT Dw a (lab.tau o s)) hsupp hwt nW ν hνC
  have key : ∀ v w : ℕ, v < 2 * N.ordP V.l → w < 2 * N.ordP V.l → (Even v ↔ Even w) →
      v % N.ordP V.l = w % N.ordP V.l → v = w := by
    intro v w hv hw hpw hvw
    have hm := hodd.pos
    have h1 := Nat.div_add_mod v (N.ordP V.l)
    have h2 := Nat.div_add_mod w (N.ordP V.l)
    have h3 : v / N.ordP V.l < 2 := (Nat.div_lt_iff_lt_mul hm).2 hv
    have h4 : w / N.ordP V.l < 2 := (Nat.div_lt_iff_lt_mul hm).2 hw
    rw [Nat.even_iff, Nat.even_iff] at hpw
    obtain ⟨t, ht⟩ := hodd
    generalize v / N.ordP V.l = p1 at *
    generalize w / N.ordP V.l = p2 at *
    generalize v % N.ordP V.l = r1 at *
    generalize w % N.ordP V.l = r2 at *
    interval_cases p1 <;> interval_cases p2 <;> omega
  have hinj : Function.Injective (fun x : {z // z ∈ Z} × ZMod (2 * N.ordP V.l) => lab.tau x.1 x.2) := by
    rintro ⟨o, s⟩ ⟨o', s'⟩ heq
    simp only at heq
    have hps : Even s.val ↔ Even s'.val := by rw [← hinP o s, ← hinP o' s', heq]
    have hpos : N.pos V.l o.1 s.val = N.pos V.l o'.1 s'.val := by
      rw [htau, htau] at heq
      by_cases he : Even s.val
      · rw [if_pos he, if_pos (hps.1 he)] at heq
        exact htie.inj heq
      · rw [if_neg he, if_neg (fun h => he (hps.2 h))] at heq
        exact htie.inj ((ComplexEmbedding.involutive_conjugate E).injective heq)
    obtain ⟨q, -, hq'⟩ := hZ (N.pos V.l o.1 s.val)
    have e1 := hq' (o.1, (s.val : ZMod (N.ordP V.l))) ⟨o.2, by simp only [ZMod.val_natCast, RowLab.pos_mod]⟩
    have e2 := hq' (o'.1, (s'.val : ZMod (N.ordP V.l))) ⟨o'.2, by simp only [ZMod.val_natCast, RowLab.pos_mod, hpos]⟩
    have e3 := e1.trans e2.symm
    simp only [Prod.mk.injEq] at e3
    obtain ⟨ho, hs⟩ := e3
    have hmod : s.val % N.ordP V.l = s'.val % N.ordP V.l := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hs
    have hv := key _ _ (ZMod.val_lt s) (ZMod.val_lt s') hps hmod
    exact Prod.ext (Subtype.ext ho) (ZMod.val_injective _ hv)
  have hnm : lab.j + lab.j' = N.R.m := by rw [hj, hj']; omega
  refine ⟨Z, lab.tau,
    { C := C, V := V, hVl := rfl, I := fun o x ↦ lab.II Dw o, J := fun o ↦ JJ fun x ↦ lab.II Dw o, X := X, F := F,
      hn := fun o => ⟨(hX o).1.trans hn, (hX o).2.1.trans hnm⟩,
      alt := fun o => (hX o).2.2.1 },
    hZ', ⟨hinj, hsurj⟩, fun o s => hinP o s, fun o s he => ?_, fun o s => (hX o).2.2.2 s, ?_⟩
  · exact (htau o s).trans ((if_pos he).trans (congrArg pl (RowLab.pos_mod N V.l o.1 s.val).symm))
  · rw [hhd] at hval
    exact hval
private theorem rest_add (n K : ℕ) (h1 : 1 ≤ n) (hK : n ≤ K) (p : Prop) [Decidable p] (g : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (if p ∧ k = n then (0 : ℝ) else (k : ℝ) * g k) =
      ((∑ k ∈ Finset.Icc 1 K, k * g k : ℕ) : ℝ) - (n : ℝ) * if p then (g n : ℝ) else 0 := by
  push_cast
  by_cases hp : p
  · have hn : n ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨h1, hK⟩
    simp only [hp, true_and, if_true]
    rw [← Finset.add_sum_erase _ _ hn, ← Finset.add_sum_erase (Finset.Icc 1 K) (fun k => (k : ℝ) * (g k : ℝ)) hn]
    rw [if_pos rfl, Finset.sum_congr rfl (fun k hk => if_neg (Finset.ne_of_mem_erase hk))]
    ring
  · simp [hp]
end UpperTheory.OrbitFamilyRestriction
end

set_option autoImplicit false
open scoped BigOperators
open Classical
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth UpperTheory.G2 NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open UpperTheory.OrbitFamilyRestriction
namespace UpperTheory
theorem _root_.solution :
    (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H)
    (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)],
    (AllPts Xo c fun N j l pl a nW ν => N.cls l = PrimeClass.inertClass → Odd (N.ordP l) → ∀ T θ0 C1 : ℝ,
      RF.DegHyp2 (parOf N j l) (gapW N pl a) T θ0 (restOf N Dw pl a) C1 →
      N.R.f * ((RF.i0 N.R.k l + 1) * (N.R.k - 1) + 4 * N.R.r) ≤ nW →
      ∃ Pk : PkgCs (parOf N j l) l C1, Pk.T = T ∧ Pk.ν = ν) ∧
    (AllPts Xo c fun N j l _ a nW ν => N.cls l = PrimeClass.inertClass → Odd (N.ordP l) → (∀ z, 0 ≤ N.w j z) →
      ∀ s : ℕ, (∀ τ, 0 < Dw.mult τ → a (τ, 0) ≤ s * (l - 1)) → 4 * N.R.r * s * N.R.f ≤ nW →
      ∃ Pk : PkgZeroCs (parOf N j l) l, Pk.ν = ν) := by
  intro hUp E _ _ _ H Dw lv Xo c _
  have hR := exists_rowFamS hUp Xo c
  refine ⟨?_, ?_⟩
  · intro hstar N j pl a hj1 hjm htie hp hq hdom la hsmall hqq hdd hM hin5 Tc io e hover y halg C3 nW ν hν hcls hodd
      T θ0 C1 hdeg hrows
    obtain ⟨Z, tau, R, hZ, hbij, hpsi, hev, hrk, hval⟩ :=
      hR hstar N j pl a hj1 hjm htie hp hq hdom la hsmall hqq hdd hM hin5 Tc io e hover y halg C3 nW ν hν hcls hodd
    have hk3 := N.R.m_add_three_le_k
    have hmono : ∀ τ, ∀ i k, i ≤ k → k < Dw.mult τ → a (τ, k) ≤ a (τ, i) :=
      fun τ i k hik hk => hdom τ ⟨i, by omega⟩ ⟨k, hk⟩ (Fin.mk_le_mk.2 hik)
    have hmr : ∀ τ, Dw.mult τ ≤ N.R.r := by
      intro τ
      unfold Datum.mult
      rw [hp, hq]
      simp only [Ranks.sigW, Ranks.r]
      split_ifs <;> omega
    have hmain : ∀ (o : {z // z ∈ Z}) (s : ZMod (2 * (parOf N j (resCharOf la)).d)), Even s.val →
        gaT Dw a (tau o s) (N.R.k - 1) = gapW N pl a (N.pos (resCharOf la) o.1 (s.val % N.ordP (resCharOf la))) := by
      intro o s he
      rw [hev o s he]
      have hin : pl (N.pos (resCharOf la) o.1 (s.val % N.ordP (resCharOf la))) ↑H.rt = H.rt0 :=
        (htie.psi _).2 ⟨_, rfl⟩
      simp only [gaT, GlobalTheory.RowAt.gap, Datum.mult, hin, if_true, hp, Ranks.sigW, gapW]
      split_ifs with hc1 hc2
      · rw [show N.R.k - 1 - 1 = N.R.k - 2 by omega]
      · omega
      · omega
    have hstep : ∀ (o : {z // z ∈ Z}) (s : ZMod (2 * (parOf N j (resCharOf la)).d)),
        (∑ k ∈ Finset.Icc 1 N.R.r, if Even s.val ∧ k = N.R.k - 1 then (0 : ℝ) else (k : ℝ) * (gaT Dw a (tau o s) k : ℝ)) =
          (∑ i : Fin (Dw.mult (tau o s)), (a (tau o s, i) : ℝ)) - ((N.R.k - 1 : ℕ) : ℝ) *
            (if Even s.val then (gapW N pl a (N.pos (resCharOf la) o.1 (s.val % N.ordP (resCharOf la))) : ℝ) else 0) := by
      intro o s
      rw [rest_add (N.R.k - 1) N.R.r (by omega) (by simp only [Ranks.r]; omega) (Even s.val) (gaT Dw a (tau o s))]
      have hg : (∑ k ∈ Finset.Icc 1 N.R.r, k * gaT Dw a (tau o s) k) = ∑ i : Fin (Dw.mult (tau o s)), a (tau o s, i) :=
        ((GlobalTheory.RowAt.gap_sums _ _ (hmono (tau o s))).2 _ (hmr _)).2
      congr 1
      · rw [hg]
        push_cast
        rfl
      · by_cases he : Even s.val
        · rw [if_pos he, if_pos he, hmain o s he]
        · rw [if_neg he, if_neg he]
    have hsumW : ∑ z, (gapW N pl a z : ℝ) = ∑ o : {z // z ∈ Z}, ∑ s : ZMod (2 * (parOf N j (resCharOf la)).d),
        (if Even s.val then (gapW N pl a (N.pos (resCharOf la) o.1 (s.val % N.ordP (resCharOf la))) : ℝ) else 0) := by
      let G : (E →+* ℂ) → ℝ := fun τ => ∑ z, if pl z = τ then (gapW N pl a z : ℝ) else 0
      calc ∑ z, (gapW N pl a z : ℝ) = ∑ τ, G τ := by
            simp only [G]
            rw [Finset.sum_comm]
            simp
        _ = ∑ x : {z // z ∈ Z} × ZMod (2 * (parOf N j (resCharOf la)).d), G (tau x.1 x.2) := (hbij.sum_comp G).symm
        _ = ∑ o, ∑ s, G (tau o s) := Fintype.sum_prod_type' (fun o s => G (tau o s))
        _ = _ := by
            refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun s _ => ?_
            by_cases he : Even s.val
            · rw [if_pos he, hev o s he]
              simp [G, htie.inj.eq_iff]
            · rw [if_neg he]
              refine Finset.sum_eq_zero fun z _ => if_neg ?_
              intro hz
              have h1 : InPsi H (pl z) := (htie.psi _).2 ⟨z, rfl⟩
              rw [hz] at h1
              exact he ((hpsi o s).1 h1)
    have hDF : ((DF Dw a : ℕ) : ℝ) = ∑ o : {z // z ∈ Z}, ∑ s : ZMod (2 * (parOf N j (resCharOf la)).d),
        ∑ i : Fin (Dw.mult (tau o s)), (a (tau o s, i) : ℝ) := by
      let g : (E →+* ℂ) → ℝ := fun τ => ∑ i : Fin (Dw.mult τ), (a (τ, i) : ℝ)
      calc ((DF Dw a : ℕ) : ℝ) = ∑ τ, g τ := by simp only [DF, Nat.cast_sum, g]
        _ = ∑ x : {z // z ∈ Z} × ZMod (2 * (parOf N j (resCharOf la)).d), g (tau x.1 x.2) := (hbij.sum_comp g).symm
        _ = ∑ o, ∑ s, g (tau o s) := Fintype.sum_prod_type' (fun o s => g (tau o s))
    have hrest : restOf N Dw pl a = ∑ o : {z // z ∈ Z}, ∑ s : ZMod (2 * (parOf N j (resCharOf la)).d),
        ∑ k ∈ Finset.Icc 1 N.R.r, if Even s.val ∧ k = N.R.k - 1 then (0 : ℝ) else (k : ℝ) * (gaT Dw a (tau o s) k : ℝ) := by
      rw [Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun s _ => hstep o s]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← hsumW, ← hDF]
      unfold restOf
      rw [Nat.cast_sub (by omega : 1 ≤ N.R.k), Nat.cast_one]
    exact ⟨⟨hodd, Z, hZ, R, fun o s => gaT Dw a (tau o s), gapW N pl a, nW, T, θ0, restOf N Dw pl a, ν,
      fun o s k hk => by rw [hrk]; exact (GlobalTheory.RowAt.gap_sums _ _ (hmono _)).1 k hk,
      fun o s he => hmain o s he, hrest, hrows, hdeg, hval⟩, rfl, rfl⟩
  · intro hstar N j pl a hj1 hjm htie hp hq hdom la hsmall hqq hdd hM hin5 Tc io e hover y halg C3 nW ν hν hcls hodd
      hw s ha hrows
    obtain ⟨Z, tau, R, hZ, hbij, hpsi, hev, hrk, hval⟩ :=
      hR hstar N j pl a hj1 hjm htie hp hq hdom la hsmall hqq hdd hM hin5 Tc io e hover y halg C3 nW ν hν hcls hodd
    have hk3 := N.R.m_add_three_le_k
    have hmono : ∀ τ, ∀ i k, i ≤ k → k < Dw.mult τ → a (τ, k) ≤ a (τ, i) :=
      fun τ i k hik hk => hdom τ ⟨i, by omega⟩ ⟨k, hk⟩ (Fin.mk_le_mk.2 hik)
    have hmr : ∀ τ, Dw.mult τ ≤ N.R.r := by
      intro τ
      unfold Datum.mult
      rw [hp, hq]
      simp only [Ranks.sigW, Ranks.r]
      split_ifs <;> omega
    have hc := card_reps _ Z hZ
    have hf : Fintype.card (parOf N j (resCharOf la)).Pl = N.R.f := by
      show Fintype.card (Bool × N.R.A) = N.R.f
      simp [Fintype.card_prod, Formalism.HC.Frame.card_A, Ranks.f, Ranks.n]
    refine ⟨⟨Z, R, fun o σ => gaT Dw a (tau o σ), N.R.r, s, nW, 1, ν, le_rfl, hw, ?_, ?_, ?_, hval⟩, rfl⟩
    · intro o σ k hk
      have h := (GlobalTheory.RowAt.gap_sums _ _ (hmono (tau o σ))).1 k hk
      rw [hrk]
      exact ⟨h.1, h.2, h.2.trans (hmr _)⟩
    · intro o σ
      by_cases h0 : 0 < Dw.mult (tau o σ)
      · have h := ((GlobalTheory.RowAt.gap_sums _ _ (hmono (tau o σ))).2 _ (hmr _)).1 0 h0
        exact le_of_eq_of_le h (ha _ h0)
      · have hz : ∀ k, gaT Dw a (tau o σ) k = 0 := by
          intro k
          simp only [gaT, GlobalTheory.RowAt.gap]
          split_ifs <;> omega
        simp [hz]
    · show 4 * N.R.r * s * (Z.card * (parOf N j (resCharOf la)).d) ≤ nW
      rw [hc, hf]
      exact hrows
end UpperTheory
