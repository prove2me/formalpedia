-- Prove2me | solution 1 for GlobalTheory.hermForm_norm_comparison_of_periods
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:17:31.1703+00:00
-- url     : https://prove2.me/submissions/1f9ffe1c-737f-486c-b1dc-5bb83d5c7b37

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_d9.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormPeriodsAlternatingNondegRankEqTwoMul
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLagrangianDualPairInCoisotropic
import Definitions.hex_fa.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicDualFamilyLinearIndependentRankEqTwoMul
import Definitions.hex_f8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfRealIndependentIsotropicHermitian
import Definitions.hex_96.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannRelationsPeriodMatrixHermitian
import Definitions.hex_f0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMatrixPolynomialGrowthPuncturedPolydisc
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
import Definitions.hex_3d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImaginaryPeriodLowerBoundLogStatement
import Definitions.hex_49.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicPeriodMatrixStatement
import Definitions.hex_35.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormPeriodLowerBoundStatement
import Definitions.hex_4b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientBoundPeriodBasisStatement
import Definitions.hex_86.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormPositiveLogChart
import Theorems.hex_db.hex_9a.Thm_GlobalTheory_PerCmp_exists_symplectic_basis_coords
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3f.hex_57.Thm_GlobalTheory_BaseChangeComponents_incl_tmul
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a7.hex_01.Thm_GlobalTheory_FlagTan_fst_dir
import Theorems.hex_5c.hex_f0.Thm_GlobalTheory_FlagTan_snd_dir
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_GaloisDescent_twist_id
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_f1.hex_8a.Thm_GlobalTheory_LocM_At_GIso_iso_mk
import Theorems.hex_04.hex_e1.Thm_GlobalTheory_LocM_At_GIso_iso_refl
import Theorems.hex_5a.hex_d3.Thm_GlobalTheory_LocM_At_GIso_iso_symm
import Theorems.hex_80.hex_3f.Thm_GlobalTheory_LocM_At_GIso_iso_trans
import Theorems.hex_3c.hex_7f.Thm_GlobalTheory_LocM_At_GIso_symm_symm
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_a4.hex_01.Thm_GlobalTheory_PointDer_dualHom_fst
import Theorems.hex_a2.hex_4e.Thm_GlobalTheory_PointDer_dualHom_snd
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_f8.hex_50.Thm_GlobalTheory_ProjVar_CxExt_lift_of
import Theorems.hex_a9.hex_97.Thm_GlobalTheory_ProjVar_CxExt_map_of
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
import Theorems.hex_84.hex_85.Thm_GlobalTheory_QuadDeriv_hX0
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_60.hex_50.Thm_GlobalTheory_T_coefficient_bound_period_basis
import Theorems.hex_96.hex_61.Thm_GlobalTheory_T_exists_holomorphic_period_matrix
import Theorems.hex_6d.hex_4b.Thm_GlobalTheory_T_hermitian_form_period_lower_bound
import Theorems.hex_68.hex_fd.Thm_GlobalTheory_T_imaginary_period_lower_bound_log
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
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
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_11.hex_8b.Thm_GlobalTheory_det_ne_zero_of_real_indep_isotropic
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_03.hex_86.Thm_GlobalTheory_gaussAddValFrac_algebraMap
import Theorems.hex_24.hex_5c.Thm_GlobalTheory_hermForm_periods_alternating_nondeg
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_period_matrix_polynomial_growth
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_powerSeriesPrimeX_asIdeal
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_d4.hex_48.Thm_GlobalTheory_riemann_relations_period_matrix
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_83.hex_74.Thm_P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.BaseChangeComponents.incl_tmul
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.FlagTan.fst_dir
attribute [local simp] GlobalTheory.FlagTan.snd_dir
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GaloisDescent.twist_id
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.LocM.At.GIso.iso_mk
attribute [local simp] GlobalTheory.LocM.At.GIso.iso_refl
attribute [local simp] GlobalTheory.LocM.At.GIso.iso_symm
attribute [local simp] GlobalTheory.LocM.At.GIso.iso_trans
attribute [local simp] GlobalTheory.LocM.At.GIso.symm_symm
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.PointDer.dualHom_fst
attribute [local simp] GlobalTheory.PointDer.dualHom_snd
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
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
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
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
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.gaussAddValFrac_algebraMap
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powerSeriesPrimeX_asIdeal
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.spanCovol_bot
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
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
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
set_option maxHeartbeats 1000000
open GlobalTheory.PerCmp
namespace GlobalTheory
theorem _root_.solution : ∀ (n a g r : ℕ) (lam : (Fin n → ℂ) → Fin r → Fin g → ℂ) (ρ : Fin g → Fin r → ℂ) (M : Matrix (Fin r) (Fin r) ℝ) (Hm : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ), DifferentiableOn ℂ lam (logDom n a) → (∀ t ∈ logDom n a, LinearIndependent ℝ (lam t) ∧ Submodule.span ℝ (Set.range (lam t)) = ⊤ ∧ (Hm t).IsHermitian ∧ (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm t) z z).re) ∧ (∀ i i', (ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm t) (lam t i) (lam t i')).im = M i i') ∧ ∀ i, ∑ m, ρ i m • lam t m = Pi.single i 1) → (∃ (C : ℝ) (k : ℕ), ∀ t ∈ logDom n a, ‖logExp a t‖ ≤ 1 / 2 → (∀ i : Fin n, (i : ℕ) < a → |(t i).im| ≤ Real.pi) → ‖lam t‖ ≤ C * (1 + ‖t‖) ^ k) → ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ t ∈ logDom n a, ‖logExp a t‖ ≤ 1 / 2 → (∀ i : Fin n, (i : ℕ) < a → |(t i).im| ≤ Real.pi) → ∀ w : Fin g → ℂ, (ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm t) w w).re ≤ C * (1 + ‖t‖) ^ k * ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ C * (1 + ‖t‖) ^ k * (ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm (Hm t) w w).re := by
  intro n a g r lam ρ M Hm hlam hpt hgrow
  set s₀ : Fin n → ℂ := fun k => if (k : ℕ) < a then -1 else 0 with hs₀def
  have hs₀ : s₀ ∈ logDom n a := by
    simp only [logDom, Set.mem_setOf_eq, hs₀def]
    intro k; split_ifs <;> norm_num
  obtain ⟨hli₀, hsp₀, hH₀, hpos₀, hM₀, -⟩ := hpt s₀ hs₀
  obtain ⟨hanti, hdet, hr⟩ := hermForm_periods_alternating_nondeg g r (lam s₀) M (Hm s₀) hli₀ hsp₀ hH₀ hpos₀ hM₀
  obtain ⟨e, f, P, Q, hee, hfe, heli, hPQ⟩ := exists_symplectic_basis_coords g r M hanti hdet hr

  have hImExp : ∀ t ∈ logDom n a, ∀ x y : Fin r → ℝ,
      (hermForm (Hm t) (∑ m, (x m : ℂ) • lam t m) (∑ m, (y m : ℂ) • lam t m)).im = x ⬝ᵥ M *ᵥ y := by
    intro t ht x y
    obtain ⟨-, -, -, -, hM, -⟩ := hpt t ht
    have hc : ∀ (z : Fin r → ℝ), (∑ m, (z m : ℂ) • lam t m) = ∑ m, z m • lam t m := fun z =>
      Finset.sum_congr rfl fun m _ => (Complex.coe_smul _ _)
    rw [hc, hc]
    show hermFormImBilin (Hm t) _ _ = _
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hb : ∀ u w, hermFormImBilin (Hm t) u w = (hermForm (Hm t) u w).im := fun _ _ => rfl
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
    simp only [hb, hM]; ring

  set E : (Fin n → ℂ) → Fin g → Fin g → ℂ := fun t i => ∑ m, ((e i m : ℝ) : ℂ) • lam t m with hEdef
  set F : (Fin n → ℂ) → Fin g → Fin g → ℂ := fun t i => ∑ m, ((f i m : ℝ) : ℂ) • lam t m with hFdef
  have hlm : ∀ m, DifferentiableOn ℂ (fun t => lam t m) (logDom n a) := fun m => differentiableOn_pi.1 hlam m
  have hEd : DifferentiableOn ℂ E (logDom n a) :=
    differentiableOn_pi.2 fun i => DifferentiableOn.fun_sum fun m _ => by have := hlm m; fun_prop
  have hFd : DifferentiableOn ℂ F (logDom n a) :=
    differentiableOn_pi.2 fun i => DifferentiableOn.fun_sum fun m _ => by have := hlm m; fun_prop
  have hEE : ∀ t ∈ logDom n a, ∀ i j, (hermForm (Hm t) (E t i) (E t j)).im = 0 := fun t ht i j => by
    rw [hImExp t ht]; exact hee i j
  have hFE : ∀ t ∈ logDom n a, ∀ i j, (hermForm (Hm t) (F t i) (E t j)).im = if i = j then 1 else 0 :=
    fun t ht i j => by rw [hImExp t ht]; exact hfe i j
  have hFF : ∀ t ∈ logDom n a, ∀ i j, (hermForm (Hm t) (F t i) (F t j)).im = f i ⬝ᵥ M *ᵥ f j :=
    fun t ht i j => hImExp t ht _ _
  have hEli : ∀ t ∈ logDom n a, LinearIndependent ℝ (E t) := by
    intro t ht
    obtain ⟨hli, -⟩ := hpt t ht
    rw [Fintype.linearIndependent_iff] at hli heli ⊢
    intro c hc
    have h1 : ∑ m, (∑ i, c i * e i m) • lam t m = 0 := by
      rw [← hc]
      simp only [hEdef, Finset.smul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.coe_smul, smul_smul]
    have h2 := hli _ h1
    apply heli c
    funext m
    simpa [Finset.sum_apply] using h2 m
  have hdetE : ∀ t ∈ logDom n a, (Matrix.of fun k i => E t i k).det ≠ 0 := fun t ht =>
    det_ne_zero_of_real_indep_isotropic g (Hm t) (E t) (hpt t ht).2.2.2.1 (hEli t ht) (hEE t ht)
  obtain ⟨τ, hτd, hτ⟩ := GlobalTheory.T.exists_holomorphic_period_matrix n g (logDom n a) E F hEd hFd hdetE
  have hRR : ∀ t ∈ logDom n a, _ := fun t ht =>
    riemann_relations_period_matrix g g (Hm t) (E t) (F t) (τ t) (hpt t ht).2.2.1 (hpt t ht).2.2.2.1
      (hτ t ht) (hEE t ht) (hFE t ht)
  obtain ⟨Cτ, kτ, hCτ⟩ := period_matrix_polynomial_growth n a g τ (fun i j => ((f i ⬝ᵥ M *ᵥ f j : ℝ) : ℂ)) hτd
    (fun t ht => (hRR t ht).1) (fun t ht i j => by rw [(hRR t ht).2 i j, hFF t ht])
  obtain ⟨c₁, k₁, hc₁, hlow⟩ := GlobalTheory.T.imaginary_period_lower_bound_log n a g τ hτd (fun t ht => (hRR t ht).1)
  obtain ⟨Cl, kl, hCl⟩ := hgrow
  have hlamPQ : ∀ t, ∀ m, lam t m = ∑ k, (P m k : ℂ) • E t k + ∑ k, (Q m k : ℂ) • F t k := by
    intro t m
    have h := fun m' => congrFun (hPQ m) m'
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [hEdef, hFdef, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k m' => ((Q m k : ℂ) * (f k m' : ℂ)) • lam t m'), ← Finset.sum_add_distrib]
    simp only [← Finset.sum_smul, ← add_smul]
    have h' : ∀ m', (∑ k, (P m k : ℂ) * (e k m' : ℂ) + ∑ k, (Q m k : ℂ) * (f k m' : ℂ)) = ((Pi.single m (1:ℝ) : Fin r → ℝ) m' : ℂ) := by
      intro m'; rw [h m']; push_cast; rfl
    simp only [h']
    simp [Pi.single_apply]

  set Cτ' := max Cτ 0 with hCτ'
  set Cl' := max Cl 0 with hCl'
  have hEn : ∀ t k, ‖E t k‖ ≤ r * ‖e‖ * ‖lam t‖ := by
    intro t k
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Finset.univ, ‖((e k m : ℝ) : ℂ) • lam t m‖ ≤ ‖e‖ * ‖lam t‖ := by
      intro m _
      rw [norm_smul, Complex.norm_real]
      exact mul_le_mul ((norm_le_pi_norm (e k) m).trans (norm_le_pi_norm e k)) (norm_le_pi_norm (lam t) m)
        (norm_nonneg _) (norm_nonneg _)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp [mul_assoc]
  set X : ℝ := (g : ℝ) * ((r : ℝ) * ‖ρ‖ * (‖P‖ + (g : ℝ) * ‖Q‖ * Cτ')) with hX
  set B : ℝ := (r : ℝ) * ‖e‖ * Cl' with hB
  have hX0 : 0 ≤ X := by positivity
  have hB0 : 0 ≤ B := by positivity
  set KU : ℝ := 2 * (g : ℝ) ^ 2 * X ^ 2 / c₁ with hKU
  set KL : ℝ := ((g : ℝ) * B) ^ 2 * ((g : ℝ) * Cτ') ^ 2 / c₁ with hKL
  have hKU0 : 0 ≤ KU := by positivity
  have hKL0 : 0 ≤ KL := by positivity
  refine ⟨KU + KL, k₁ + 2 * kτ + 2 * kl, by positivity, ?_⟩
  intro t ht hle him w
  set p : ℝ := 1 + ‖t‖ with hp
  have hp1 : 1 ≤ p := by have := norm_nonneg t; linarith
  have hp0 : 0 ≤ p := by linarith
  have hpk : ∀ j, j ≤ k₁ + 2 * kτ + 2 * kl → p ^ j ≤ p ^ (k₁ + 2 * kτ + 2 * kl) :=
    fun j hj => pow_le_pow_right₀ hp1 hj
  have hτt : ‖τ t‖ ≤ Cτ' * p ^ kτ :=
    (hCτ t ht hle him).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hlt : ‖lam t‖ ≤ Cl' * p ^ kl :=
    (hCl t ht hle him).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hCτ0 : 0 ≤ Cτ' := le_max_right _ _
  have hCl0 : 0 ≤ Cl' := le_max_right _ _
  obtain ⟨av, hw, ha⟩ := GlobalTheory.T.coefficient_bound_period_basis g r (lam t) ρ (E t) (F t) (τ t) P Q (hlamPQ t) (hτ t ht) (hpt t ht).2.2.2.2.2 w
  obtain ⟨h1, h2⟩ := GlobalTheory.T.hermitian_form_period_lower_bound g (Hm t) (E t) (F t) (τ t) c₁ (p ^ k₁) (Cτ' * p ^ kτ) (hpt t ht).2.2.1 (hpt t ht).2.2.2.1
    (hτ t ht) (hEE t ht) (hFE t ht) hc₁ (fun v => hlow t ht hle v) hτt av
  rw [← hw] at h1 h2
  set H := (hermForm (Hm t) w w).re with hH
  have hH0 : 0 ≤ H := by
    by_cases hw0 : w = 0
    · simp [hH, hw0, hermForm]
    · exact ((hpt t ht).2.2.2.1 w hw0).le
  have hA : ‖av‖ ≤ X * p ^ kτ * ‖w‖ := by
    refine ha.trans ?_
    have hin : ‖P‖ + (g : ℝ) * ‖Q‖ * ‖τ t‖ ≤ (‖P‖ + (g : ℝ) * ‖Q‖ * Cτ') * p ^ kτ := by
      have hp' : 1 ≤ p ^ kτ := one_le_pow₀ hp1
      have e1 : ‖P‖ ≤ ‖P‖ * p ^ kτ := le_mul_of_one_le_right (norm_nonneg _) hp'
      have e2 : (g : ℝ) * ‖Q‖ * ‖τ t‖ ≤ (g : ℝ) * ‖Q‖ * (Cτ' * p ^ kτ) :=
        mul_le_mul_of_nonneg_left hτt (by positivity)
      nlinarith
    have hw0 := norm_nonneg w
    calc (g : ℝ) * ((r : ℝ) * ‖ρ‖ * (‖P‖ + (g : ℝ) * ‖Q‖ * ‖τ t‖)) * ‖w‖
        ≤ (g : ℝ) * ((r : ℝ) * ‖ρ‖ * ((‖P‖ + (g : ℝ) * ‖Q‖ * Cτ') * p ^ kτ)) * ‖w‖ := by gcongr
      _ = X * p ^ kτ * ‖w‖ := by rw [hX]; ring
  have hW : ‖w‖ ≤ g * ‖av‖ * (B * p ^ kl) := by
    rw [hw]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ Finset.univ, ‖av k • E t k‖ ≤ ‖av‖ * (B * p ^ kl) := by
      intro k _
      rw [norm_smul]
      refine mul_le_mul (norm_le_pi_norm av k) ((hEn t k).trans ?_) (norm_nonneg _) (norm_nonneg _)
      have h3 : (r : ℝ) * ‖e‖ * ‖lam t‖ ≤ (r : ℝ) * ‖e‖ * (Cl' * p ^ kl) :=
        mul_le_mul_of_nonneg_left hlt (by positivity)
      calc (r : ℝ) * ‖e‖ * ‖lam t‖ ≤ (r : ℝ) * ‖e‖ * (Cl' * p ^ kl) := h3
        _ = B * p ^ kl := by rw [hB]; ring
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  constructor
  ·
    have hc : c₁ * KU = 2 * (g : ℝ) ^ 2 * X ^ 2 := by rw [hKU]; field_simp
    have hA2 : ‖av‖ ^ 2 ≤ X ^ 2 * p ^ (2 * kτ) * ‖w‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hA 2
      calc ‖av‖ ^ 2 ≤ (X * p ^ kτ * ‖w‖) ^ 2 := this
        _ = X ^ 2 * p ^ (2 * kτ) * ‖w‖ ^ 2 := by ring
    have hmain : c₁ * H ≤ c₁ * (KU * p ^ (k₁ + 2 * kτ + 2 * kl) * ‖w‖ ^ 2) := by
      calc c₁ * H ≤ 2 * (g : ℝ) ^ 2 * p ^ k₁ * ‖av‖ ^ 2 := h2
        _ ≤ 2 * (g : ℝ) ^ 2 * p ^ k₁ * (X ^ 2 * p ^ (2 * kτ) * ‖w‖ ^ 2) := by gcongr
        _ = 2 * (g : ℝ) ^ 2 * X ^ 2 * p ^ (k₁ + 2 * kτ) * ‖w‖ ^ 2 := by ring
        _ ≤ 2 * (g : ℝ) ^ 2 * X ^ 2 * p ^ (k₁ + 2 * kτ + 2 * kl) * ‖w‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpk _ (by omega)) (by positivity)) (by positivity)
        _ = c₁ * (KU * p ^ (k₁ + 2 * kτ + 2 * kl) * ‖w‖ ^ 2) := by rw [← hc]; ring
    have := le_of_mul_le_mul_left hmain hc₁
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  ·
    have hc : c₁ * KL = ((g : ℝ) * B) ^ 2 * ((g : ℝ) * Cτ') ^ 2 := by rw [hKL]; field_simp
    have hW2 : ‖w‖ ^ 2 ≤ ((g : ℝ) * B) ^ 2 * p ^ (2 * kl) * ‖av‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hW 2
      calc ‖w‖ ^ 2 ≤ (g * ‖av‖ * (B * p ^ kl)) ^ 2 := this
        _ = ((g : ℝ) * B) ^ 2 * p ^ (2 * kl) * ‖av‖ ^ 2 := by ring
    have hmain : c₁ * ‖w‖ ^ 2 ≤ c₁ * (KL * p ^ (k₁ + 2 * kτ + 2 * kl) * H) := by
      calc c₁ * ‖w‖ ^ 2 ≤ ((g : ℝ) * B) ^ 2 * p ^ (2 * kl) * (c₁ * ‖av‖ ^ 2) := by
            nlinarith [hW2, hc₁]
        _ ≤ ((g : ℝ) * B) ^ 2 * p ^ (2 * kl) * (p ^ k₁ * ((g : ℝ) * (Cτ' * p ^ kτ)) ^ 2 * H) := by gcongr
        _ = ((g : ℝ) * B) ^ 2 * ((g : ℝ) * Cτ') ^ 2 * p ^ (k₁ + 2 * kτ + 2 * kl) * H := by ring
        _ = c₁ * (KL * p ^ (k₁ + 2 * kτ + 2 * kl) * H) := by rw [← hc]; ring
    have := le_of_mul_le_mul_left hmain hc₁
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
end GlobalTheory
