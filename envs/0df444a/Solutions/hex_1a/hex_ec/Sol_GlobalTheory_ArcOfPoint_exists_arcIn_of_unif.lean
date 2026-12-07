-- Prove2me | solution 1 for GlobalTheory.ArcOfPoint.exists_arcIn_of_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:53:28.030539+00:00
-- url     : https://prove2.me/submissions/3c42b2dc-1594-4864-94ec-d1c8b721514f

import Mathlib
import Definitions.hex_ef.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalPair
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_1e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QValPullbackMulRamificationCompleteDvrStatement
import Definitions.hex_f3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCdvrExtensionQkPointsRationalStatement
import Definitions.hex_56.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroupStatement
import Definitions.hex_54.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsGrpPullbackGenericFibre
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PsiUnitOnRescaleUniformizerOfQValStatement
import Definitions.hex_92.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialOfNotRangeSubsetAbLocusStatement
import Definitions.hex_08.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsArcDataOfBadReductionFiniteExtension
import Theorems.hex_33.hex_d5.Thm_GlobalTheory_ArcOfPoint_maps_rig_id
import Theorems.hex_bd.hex_8c.Thm_GlobalTheory_ArcOfPoint_algebra_eq
import Theorems.hex_e1.hex_15.Thm_GlobalTheory_ArcOfPoint_genRel_psi
import Theorems.hex_96.hex_1f.Thm_GlobalTheory_ArcOfPoint_gtRel_of_genRel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c0.hex_7a.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_be_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_de.hex_64.Thm_GlobalTheory_ArcOfPoint_exists_rational_pair
import Theorems.hex_95.hex_58.Thm_GlobalTheory_ArcOfPoint_exists_root_form
import Theorems.hex_93.hex_08.Thm_GlobalTheory_ArcOfPoint_exists_tateIsoQ
import Theorems.hex_06.hex_f1.Thm_GlobalTheory_ArcPointDescent_mono_j
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_25.hex_9d.Thm_GlobalTheory_FlatTors_torsionIso_holds
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_GaloisDescent_twist_id
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_80.hex_d2.Thm_GlobalTheory_GenericFibreUnif_exists_isGrpPullback_genericFibre
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_c8.hex_bd.Thm_GlobalTheory_LiePull_exists_pushEquiv
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_LiePull_lieMult_pull
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_ed.hex_3c.Thm_GlobalTheory_T_generic_lie_multiplicities_uniformised_group
import Theorems.hex_24.hex_e7.Thm_GlobalTheory_T_psiUnitOn_rescale_uniformizer_of_qVal
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_81.hex_af.Thm_GlobalTheory_TauTwist_psiEven_twist
import Theorems.hex_51.hex_7b.Thm_GlobalTheory_TauTwist_psiRel_rescale
import Theorems.hex_fc.hex_d9.Thm_GlobalTheory_TauTwist_psi_weight_zero_twist
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_TauTwist_qkRel_qkScaleEquiv
import Theorems.hex_40.hex_dc.Thm_GlobalTheory_TauTwist_tauBimult_twist
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_6b.hex_48.Thm_GlobalTheory_TorusModel_exists_pushEquiv
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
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
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_03.hex_86.Thm_GlobalTheory_gaussAddValFrac_algebraMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_83.hex_74.Thm_P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_17.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_pos
import Theorems.hex_ba.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_bOf_balance
import Theorems.hex_cd.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_two_Q_eq
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_87.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_idIso_isGen
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_b1.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isoPullId_pgen
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d7.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hBv
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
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
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GaloisDescent.twist_id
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
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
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
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.gaussAddValFrac_algebraMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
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
noncomputable section
open GlobalTheory GlobalTheory.ArcOfPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.QForm (QVal IsQ bOf)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TauTwist Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
set_option maxHeartbeats 400000
namespace GlobalTheory.ArcOfPoint
theorem _root_.solution {V : ValuationSubring c.F} (Y : Model Xo c V.subtype) (T : CDVR) (io : c.F →+* T.Fr)
    (b : V →+* T.V) (χ : Sp T.V ⟶ Y.X) (z : Sp T.Fr ⟶ Xo.XF c)
    (hb : (algebraMap T.V T.Fr).comp b = io.comp V.subtype) (hz : z ≫ pullback.snd _ _ = spMap io)
    (hj : z ≫ Y.j = jK T.V ≫ χ) (t : SAB H (Sp T.V)) (m : SABMap t Y.t χ)
    (P : PELUnif (IsLocalRing.maximalIdeal T.V) t) (hX : Nontrivial P.D.toPre.X) {ϖ : T.V} (hϖ : Irreducible ϖ)
    {Q : P.D.toPre.X → ℤ} (hQ : IsQ P.D.toPre ϖ Q) (dvd : ∀ y, (2 * l.M' : ℤ) ∣ Q y)
    (rat : ∀ k, k ∣ l.M' → ∀ q : QkPt P.D.toPre (AlgebraicClosure (FractionRing T.V)) k,
      ∃ p : QkPt P.D.toPre (FractionRing T.V) k,
        QkExt (algebraMap (FractionRing T.V) (AlgebraicClosure (FractionRing T.V))) p q) :
    ∃ a : ArcIn Dw l V.subtype T.V b, Y.HasArcData a (IsLocalRing.maximalIdeal T.V) (RingHom.id T.V) ϖ χ := by
  letI := H.starRing
  have hL := GlobalTheory.firstFiveLaws
  have hA : AdmBase T.V (IsLocalRing.maximalIdeal T.V) := ⟨inferInstance, inferInstance, inferInstance, T.cpl⟩
  have hT := GlobalTheory.FlatTors.torsionIso_holds E H T.V _ hA t P
  have hw := halfUnit_add_star H
  have hB := P.D.tau_bimult
  have hM0 : 0 < l.M := lt_of_lt_of_le (by decide) l.three_le
  have dM : l.M ∣ l.M' := Nat.dvd_lcm_left _ _
  have dA : l.A ∣ l.M' := Nat.dvd_lcm_right _ _

  let Bh := DVR.QForm.bHom hϖ P.D hQ
  let be : LinearMap.BilinForm ℤ P.D.toPre.X :=
    LinearMap.mk₂ ℤ (fun y x => Bh y x) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp)
  have hbe : ∀ y x, be y x = bOf P.D.toPre Q y x := fun _ _ => rfl
  have symm : ∀ y x, be y x = be x y := fun y x => DVR.QForm.bOf_comm P.D y x
  have bal : ∀ (a : 𝓞 E) y x, be (a • y) x = be y (star a • x) := fun a y x =>
    DVR.QForm.bOf_balance hϖ P.D hL.1 P.oD hQ a y x
  have two : ∀ y, 2 * Q y = be y y := DVR.QForm.two_Q_eq hϖ P.D hQ
  have bdvd : ∀ y x, (2 * l.M' : ℤ) ∣ be y x := fun y x => dvd_sub (dvd_sub (dvd _) (dvd _)) (dvd _)
  have half : ∀ y, be y (H.w0 • y) = Q y := fun y => by
    have e₁ : be y (H.w0 • y) + be y (star H.w0 • y) = be y y := by rw [← map_add, ← add_smul, hw, one_smul]
    rw [← bal, symm (H.w0 • y), ← two] at e₁
    omega
  let u : (FractionRing T.V)ˣ := Units.mk0 (algebraMap T.V _ ϖ)
    ((map_ne_zero_iff _ (IsFractionRing.injective T.V _)).2 hϖ.ne_zero)
  obtain ⟨s, hs, hsk⟩ := exists_root_form (O := 𝓞 E) u (fun y x => be y x) (fun y x x' => map_add _ _ _) symm bal
    (N := l.M') fun y x => (dvd_mul_left _ _).trans (bdvd y x)
  let tf : P.D.toPre.X → P.D.toPre.X → (FractionRing T.V)ˣ := fun y x => s y x ^ l.M'
  have ht : IsScalarForm (𝓞 E) tf := hs.pow _
  have htf : ∀ y, tf y (H.w0 • y) = (u ^ Q y)⁻¹ := fun y => by
    have e := hsk 1 one_pos (one_dvd _) y (H.w0 • y)
    rwa [Nat.div_one, Nat.cast_one, Int.ediv_one, half] at e
  have hr : ∀ {k : ℕ}, k ∣ l.M' → IsRootForm (𝓞 E) k tf fun y x => s y x ^ (l.M' / k) := fun hd =>
    ⟨hs.pow _, fun y x => by rw [← pow_mul, Nat.div_mul_cancel hd]; exact Units.ext rfl⟩
  have hq := psiRel_rescale P.D.toPre fun y => tf y (H.w0 • y)

  obtain ⟨ψ, gψ, lψ, aψ, eψ⟩ := GlobalTheory.GenericFibreUnif.exists_isGrpPullback_genericFibre E H Dw l Xo c _ _ Y T.V _ χ t m P z hj
  have pw : ∀ (et : Dw.La → (𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G)), (∀ a a', et (a + a') = et a * et a') → ∀ (n : ℕ) a,
      et ((n + 1) • a) = et a ^ (n + 1) := fun et h n a => by
    induction n with
    | zero => rw [zero_add, one_smul, pow_one]
    | succ n ih => rw [succ_nsmul, h, ih, pow_succ _ (n + 1)]
  have tA : ∀ v, Y.oF.etaA v ^ l.A = 1 := fun v => by
    have e := pw _ Y.oF.etaA_add (l.A - 1) v
    rw [Nat.sub_add_cancel l.A_pos] at e
    rw [← e, Y.oF.etaA_ker]
  have tM : ∀ v, Y.oF.eta v ^ l.M = 1 := fun v => by
    have e := pw _ Y.oF.eta_add (l.M - 1) v
    rw [Nat.sub_add_cancel hM0] at e
    rw [← e]
    refine Y.oF.eta_ker _ ?_
    rw [← Nat.cast_smul_eq_nsmul (𝓞 E)]
    have hm : (l.M : 𝓞 E) ∈ l.Mb * l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := by
      rw [l.prod]; exact Ideal.mem_span_singleton_self _
    exact Submodule.smul_mem_smul ((Ideal.mul_le_inf hm).1) Submodule.mem_top
  choose pM hpM using fun v => exists_rational_pair hA P hT Y.oF.t z ψ gψ hM0 (rat _ dM) _ (tM v)
  choose pA hpA using fun v => exists_rational_pair hA P hT Y.oF.t z ψ gψ l.A_pos (rat _ dA) _ (tA v)
  refine ⟨{ D₀ := twist P.D.toPre H.w0 tf
            mod := P.mod
            oa := twistAct hw ht P.oD
            nontriv := hX
            even := psiEven_twist ht _ P.D.psi_even
            bimult := tauBimult_twist hw ht hB
            gen := fun y => GlobalTheory.T.psiUnitOn_rescale_uniformizer_of_qVal T P.D.toPre ϖ hϖ y _ (hQ y) _ (by
              beta_reduce; rw [htf, ← zpow_neg, Units.val_zpow_eq_zpow_val]; rfl)
            w0 := psi_weight_zero_twist hw ht P.w0
            be := be
            be_symm := symm
            be_pos := fun y hy => by have := DVR.QForm.Q_pos hϖ P.D hQ hy; have := two y; omega
            be_adj := bal
            be_dvd := bdvd
            eta := fun v => qkScale hw ht hq (hr dM) _ (pM v)
            etaA := fun v => qkScale hw ht hq (hr dA) _ (pA v)
            geom := fun F _ _ _ r zz hr₀ hzz f hf => ?_ }, ?_⟩
  · let B : KA l →+* F := (algebraMap T.Fr F).comp (io.comp (IntermediateField.inclusion c.le).toRingHom)
    have hBv : ∀ (x : KA l) (y : V), ((V.subtype y : c.F) : ℂ) = x → B x = f (b y) := fun x y h => by
      have e : (IntermediateField.inclusion c.le).toRingHom x = V.subtype y := Subtype.ext h.symm
      rw [hf]
      exact congrArg (algebraMap T.Fr F) ((congrArg io e).trans (RingHom.congr_fun hb y).symm)
    obtain ⟨det, J, hζ, jA, jM⟩ := Y.oF.geom F (jFK (R := T.V) F ≫ z) B (by
      rw [pullback.condition, Category.assoc, ← Category.assoc z, hz, spMap_comp, spMap_comp])
    have finj : Function.Injective f := by
      rw [hf]; exact (algebraMap T.Fr F).injective.comp (IsFractionRing.injective T.V T.Fr)
    refine ⟨fun τ => GlobalTheory.T.generic_lie_multiplicities_uniformised_group E H T t P F f finj τ _ ?_, ?_⟩
    · rw [LiePull.lieMult_pull _ _ _ _ _ _ _ _ _ m.cart m.act]
      have e : spMap f ≫ χ = (jFK (R := T.V) F ≫ z) ≫ Y.j := by
        rw [Category.assoc, hj, hf, spMap_comp]; exact Category.assoc _ _ _
      rw [e]
      refine (LiePull.lieMult_pull _ _ _ _ _ _ _ _ _ Y.m.cart Y.m.act F _ _ _).1 ?_
      rw [← hBv (baseKA l).ρ r hr₀]
      split_ifs with h
      exacts [(det τ).1 h, (det τ).2 h]
    obtain ⟨I, hI, eI⟩ := exists_tateIsoQ Dw hA P hT Y.oF.t z ψ gψ lψ aψ F J
    obtain ⟨e, he⟩ : ∃ e : (TFK (R := T.V) F ⟶ P.A.A) ≃* (Over.mk (jFK (R := T.V) F ≫ z) ⟶ Y.oF.t.G),
      ∀ x, (e x).left = x.left ≫ ψ := LiePull.exists_pushEquiv gψ (TFK (R := T.V) F) _ rfl
    obtain ⟨s', I', s₁, -, s₃, s₄, s₅⟩ := exists_tateIsoQ_twist hB hw ht P.oD l.M'
      (fun y x => Units.map (algebraMap (FractionRing T.V) F).toMonoidHom (s y x))
      ⟨hs.map _, fun y x => by rw [← map_pow]⟩ I
    have lev : ∀ {k : ℕ} (hk : 0 < k) (hd : k ∣ l.M') (p : QkPt P.D.toPre (FractionRing T.V) k) (v : Dw.La)
        (σ : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G), toUnit _ ≫ σ = J.ev k v →
        (∀ (q : QkPt P.D.toPre F k) (x : TFK (R := T.V) F ⟶ P.A.A), QkExt (algebraMap _ F) p q →
          x.left ≫ ψ = jFK (R := T.V) F ≫ z ≫ σ.left → P.ToA F k q x) → ∀ q',
        QkExt (algebraMap _ F) (qkScale hw ht hq (hr hd) _ p) q' →
        QkPt.Equiv (twist P.D.toPre H.w0 tf) F q' (I'.ev k v) := by
      intro k hk hd p v σ hσ hp q' hq'
      obtain ⟨q, rfl⟩ := (qkScaleEquiv hw ht hq (s₁ k hk) _).surjective q'
      have e₁ := qkRel_qkScaleEquiv (D := P.D.toPre) (hψ := (twist P.D.toPre H.w0 tf).psi_gen)
        hw ht hq (s₁ k hk) q
      have e₂ : (e.symm (J.ev k v)).left ≫ ψ = (J.ev k v).left := by rw [← he, MulEquiv.apply_symm_apply]
      refine e₁.equiv hw ht hq (s₁ k hk) (s₅ k hk v) (eI k hk v q _ e₂ (hp q _ (QkRel.qkExt_of (fun y x => ?_)
        (qkRel_qkScale hw ht hq (hr hd) p) e₁ hq') ?_))
      · rw [s₃ k hk hd, ← map_pow]
      · rw [e₂, ← hσ]; exact Category.assoc _ _ _
    exact ⟨I', by rw [s₄, hI, hζ]; exact hBv _ zz hzz, fun v => lev l.A_pos dA _ v _ (jA v) (hpA v F),
      fun v hv => lev hM0 dM _ v _ (jM v hv) (hpM v F)⟩
  have hid : spMap (RingHom.id T.V) = 𝟙 _ := Spec.map_id _
  have hLB := P.D.toPre.P.isLB
  have he : eSec P.D.toPre.P.A ≫ 𝟙 _ = spMap (RingHom.id T.V) ≫ eSec P.D.toPre.P.A := by
    rw [hid, Category.comp_id]; exact (Category.id_comp _).symm
  refine ⟨t, m, P, 𝟙 _, he, idW _, LinearEquiv.refl _ _, ?_, ?_, ?_, fun x => ?_, fun y => ?_,
    fun F _ _ i₁ i₂ uF hi hu => ?_⟩
  · have : IsMonHom (Iso.refl P.D.toPre.P.A).hom := inferInstanceAs (IsMonHom (𝟙 P.D.toPre.P.A))
    exact (isGrpPullback_of_iso (Iso.refl P.D.toPre.P.A)).congr hid.symm rfl
  · exact (isGen_iff _).2 (isoPullId_pgen (idIso_isGen hLB) rfl)
  · exact maps_rig_id P.D.toPre he
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans ((Category.id_comp (P.D.toPre.c y).left).symm.trans (congrArg (· ≫ _) hid.symm))
  have hi' := algebra_eq i₁ i₂ hi
  subst hi'
  let uu : Fˣ := Units.map (algebraMap (FractionRing T.V) F).toMonoidHom u
  have huu : ∀ n : ℤ, uF ^ n = ((uu ^ n : Fˣ) : F) := fun n => by rw [hu, Units.val_zpow_eq_zpow_val]; rfl
  have eψ' : ∀ y : P.D.toPre.X, uF ^ (be y y / 2) =
      ((Units.map (algebraMap (FractionRing T.V) F).toMonoidHom (tf y (H.w0 • y)))⁻¹ : Fˣ) := fun y => by
    rw [← two, Int.mul_ediv_cancel_left _ two_ne_zero, huu, htf, map_inv, inv_inv, map_zpow]
  have eq' : ∀ k : ℕ, 0 < k → k ∣ l.M' → ∀ y z' : P.D.toPre.X, uF ^ (be y z' / k) =
      ((Units.map (algebraMap (FractionRing T.V) F).toMonoidHom (s y z' ^ (l.M' / k)))⁻¹ : Fˣ) := fun k hk hd y z' => by
    rw [huu, hsk k hk hd, map_inv, inv_inv, map_zpow]
  refine ⟨fun y => genRel_psi (D := P.D.toPre) (fun y => tf y (H.w0 • y)) y (eψ' y),
    fun yF hyF k p₀ σ hσ q₀ q x e₁ e₂ e₃ e₄ => ?_⟩
  have := ArcPointDescent.mono_j Y
  obtain rfl : yF = jFK (R := T.V) F ≫ z := by
    rw [← cancel_mono Y.j, hyF, Category.assoc, hj]
  have hx : x.left ≫ ψ = jFK (R := T.V) F ≫ z ≫ σ.left := by
    refine Y.m.cart.1.hom_ext ?_ ?_
    · rw [Category.assoc, eψ, e₄]; simp only [Category.assoc]
    · rw [Category.assoc, gψ.1.w, ← Category.assoc, Over.w, Category.assoc, Category.assoc, Over.w]
      exact congrArg _ (Category.comp_id _).symm
  have rel : ∀ (hk : 0 < k) (hd : k ∣ l.M') (p : QkPt P.D.toPre (FractionRing T.V) k),
      p₀ = qkScale hw ht hq (hr hd) _ p → QkExt (algebraMap _ F) p q := by
    rintro hk hd p rfl
    refine QkRel.qkExt_of (r' := fun y x => Units.map (algebraMap (FractionRing T.V) F).toMonoidHom (s y x ^ (l.M' / k)))
      (fun _ _ => rfl) (qkRel_qkScale hw ht hq (hr hd) p) ⟨e₂.symm, ?_⟩ e₁
    refine gtRel_of_genRel _ _ _ fun z' => ?_
    have e₅ : GenRel (idW P.D.toPre.P.L) (q.g.s z') (q₀.g.s z') (uF ^ (be q₀.y z' / k)) := e₃ z'
    have e₆ := (congrArg (fun y : P.D.toPre.X => uF ^ (be y z' / k)) e₂).symm.trans (eq' k hk hd q.y z')
    exact (congrArg (GenRel (idW P.D.toPre.P.L) (q.g.s z') (q₀.g.s z')) e₆).mp e₅
  rcases hσ with ⟨rfl, v, h₁, rfl⟩ | ⟨rfl, v, -, h₁, rfl⟩
  · exact hpA v F q x (rel l.A_pos dA _ (eq_of_heq h₁)) hx
  · exact hpM v F q x (rel hM0 dM _ (eq_of_heq h₁)) hx
end GlobalTheory.ArcOfPoint
