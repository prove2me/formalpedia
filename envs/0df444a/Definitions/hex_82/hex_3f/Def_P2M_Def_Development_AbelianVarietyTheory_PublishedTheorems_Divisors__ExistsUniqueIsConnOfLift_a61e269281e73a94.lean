-- Prove2me | Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T19:57:29.253171+00:00
-- url     : https://prove2.me/theorems/823fa828-5262-547f-9824-69d7253c2d0a
-- title:
--   Exists Unique Is Conn Of Lift
-- statement:
--   Definitions and structural lemmas for Exists Unique Is Conn Of Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsUniqueIsConnOfLift.lean

import Mathlib
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_a4.hex_78.Thm_GlobalTheory_ArcLieCompare_spMap_comp
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_b8.hex_ab.Thm_GlobalTheory_DPLoc_isDPMorphism
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a7.hex_01.Thm_GlobalTheory_FlagTan_fst_dir
import Theorems.hex_d5.hex_3f.Thm_GlobalTheory_FlagTan_fst_dualExt
import Theorems.hex_5c.hex_f0.Thm_GlobalTheory_FlagTan_snd_dir
import Theorems.hex_04.hex_41.Thm_GlobalTheory_FlagTan_snd_dualExt
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_c9.hex_ce.Thm_GlobalTheory_Frames_ChgBC_spMap_id
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ed.hex_0f.Thm_GlobalTheory_SecAff_pull_pull
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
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
attribute [local simp] GlobalTheory.FlagTan.fst_dir
attribute [local simp] GlobalTheory.FlagTan.fst_dualExt
attribute [local simp] GlobalTheory.FlagTan.snd_dir
attribute [local simp] GlobalTheory.FlagTan.snd_dualExt
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen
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
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
open CategoryTheory AlgebraicGeometry DividedPowers TensorProduct TrivSqZeroExt
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CrysConn
variable {R R' : Type} [CommRing R] [CommRing R'] {I : Ideal R} {I' : Ideal R'}
def dpPred (κ : DividedPowers I) : ℕ → R → R
  | 0, _ => 0
  | n + 1, a => κ.dpow n a
section Pred
variable (κ : DividedPowers I) {a b : R}
theorem sum_dpow_mul_dpPred (ha : a ∈ I) (hb : b ∈ I) (n : ℕ) :
    ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, κ.dpow k.1 a * dpPred κ k.2 b = dpPred κ n (a + b) := by
  cases n with
  | zero => simp [dpPred]
  | succ n => simp [Finset.Nat.sum_antidiagonal_succ', dpPred, κ.dpow_add ha hb]
theorem sum_dpow_mul_dpPred' (ha : a ∈ I) (hb : b ∈ I) (n : ℕ) :
    ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, κ.dpow k.2 b * dpPred κ k.1 a = dpPred κ n (a + b) := by
  rw [← Finset.Nat.sum_antidiagonal_swap, add_comm a b, ← sum_dpow_mul_dpPred κ hb ha]
  rfl
theorem dpPred_mul_self (ha : a ∈ I) (n : ℕ) : dpPred κ n a * a = n * κ.dpow n a := by
  cases n with
  | zero => simp [dpPred]
  | succ n =>
    have := κ.mul_dpow (m := n) (n := 1) ha
    rwa [κ.dpow_one ha, Nat.choose_succ_self_right] at this
theorem dpow_mul_dpPred (ha : a ∈ I) (m n : ℕ) :
    κ.dpow m a * dpPred κ n a + κ.dpow n a * dpPred κ m a = (m + n).choose m * dpPred κ (m + n) a := by
  rcases m with _ | m
  · simp [dpPred, κ.dpow_zero ha]
  rcases n with _ | n
  · simp [dpPred, κ.dpow_zero ha]
  change κ.dpow _ a * κ.dpow n a + κ.dpow _ a * κ.dpow m a = _ * κ.dpow (m + 1 + n) a
  rw [κ.mul_dpow ha, κ.mul_dpow ha, ← add_assoc, Nat.choose_succ_succ' (m + 1 + n) m,
    show n + 1 + m = m + 1 + n by omega, Nat.choose_symm_of_eq_add (show m + 1 + n = n + 1 + m by omega)]
  push_cast
  ring
theorem dpPred_dpow (ha : a ∈ I) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    dpPred κ m (κ.dpow n a) * dpPred κ n a = m.uniformBell n * dpPred κ (m * n) a := by
  rcases m with _ | m
  · simp [dpPred]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [show (m + 1) * n.succ = m * n.succ + n + 1 by simp only [Nat.succ_eq_add_one]; ring]
  change κ.dpow m _ * κ.dpow n a = _ * κ.dpow _ a
  rw [κ.dpow_comp hn ha, mul_assoc, κ.mul_dpow ha, Nat.uniformBell_succ_left, Nat.choose_symm_add]
  push_cast
  simp only [Nat.succ_eq_add_one, ← add_assoc, Nat.add_sub_cancel]
  ring
end Pred
variable (M : Type) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  {M' : Type} [AddCommGroup M'] [Module R' M'] [Module R'ᵐᵒᵖ M'] [IsCentralScalar R' M']
variable (R) in

abbrev pr : TrivSqZeroExt R M →+* R := (fstHom R R M).toRingHom
def extDP (κ : DividedPowers I) : DividedPowers (I.comap (pr R M)) where
  dpow n x := inl (κ.dpow n x.fst) + inr (dpPred κ n x.fst • x.snd)
  dpow_null {n x} hx := by
    have hx' : x.fst ∉ I := hx
    cases n <;> simp [dpPred, κ.dpow_null hx']
  dpow_zero {x} hx := by
    have hx' : x.fst ∈ I := hx
    simp [dpPred, κ.dpow_zero hx']
  dpow_one {x} hx := by
    have hx' : x.fst ∈ I := hx
    simp [dpPred, κ.dpow_zero hx', κ.dpow_one hx', inl_fst_add_inr_snd_eq]
  dpow_mem {n x} hn hx := by
    have := κ.dpow_mem hn (show x.fst ∈ I from hx)
    simpa using this
  dpow_add {n x y} hx hy := by
    ext
    · simp [fst_sum, κ.dpow_add (show x.fst ∈ I from hx) (show y.fst ∈ I from hy)]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_sum, snd_mul, fst_add, fst_inl, fst_inr, add_zero,
        op_smul_eq_smul, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
        sum_dpow_mul_dpPred κ (show x.fst ∈ I from hx) (show y.fst ∈ I from hy),
        sum_dpow_mul_dpPred' κ (show x.fst ∈ I from hx) (show y.fst ∈ I from hy), smul_add]
      exact add_comm _ _
  dpow_mul {n a x} hx := by
    have hx' : x.fst ∈ I := hx
    ext
    · simp [κ.dpow_mul hx']
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr, add_zero, fst_mul,
        op_smul_eq_smul, smul_smul, smul_add, fst_pow, snd_pow, ← Nat.cast_smul_eq_nsmul R]
      have e := dpPred_mul_self κ hx' n
      cases n with
      | zero => simp [dpPred]
      | succ n =>
        simp only [dpPred, κ.dpow_mul hx', Nat.pred_succ] at e ⊢
        congr 2
        · ring
        · rw [mul_assoc, e]
          ring
  mul_dpow {m n x} hx := by
    have hx' : x.fst ∈ I := hx
    ext
    · simp [κ.mul_dpow hx']
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr, add_zero,
        op_smul_eq_smul, smul_smul, ← add_smul, dpow_mul_dpPred κ hx', fst_natCast, snd_natCast, smul_zero]
  dpow_comp {m n x} hn hx := by
    have hx' : x.fst ∈ I := hx
    ext
    · simp [κ.dpow_comp hn hx']
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr, add_zero,
        op_smul_eq_smul, smul_smul, dpPred_dpow κ hx' m hn, fst_natCast, snd_natCast, smul_zero]
variable {M}
theorem fst_extDP (κ : DividedPowers I) (n : ℕ) (x : TrivSqZeroExt R M) :
    ((extDP M κ).dpow n x).fst = κ.dpow n x.fst := add_zero _
theorem snd_extDP (κ : DividedPowers I) (n : ℕ) (x : TrivSqZeroExt R M) :
    ((extDP M κ).dpow n x).snd = dpPred κ n x.fst • x.snd := zero_add _
def extMap (σ : R →+* R') (u : M →ₛₗ[σ] M') : TrivSqZeroExt R M →+* TrivSqZeroExt R' M' where
  toFun x := inl (σ x.fst) + inr (u x.snd)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [u.map_smulₛₗ]
theorem isDPMorphism_extMap {κ : DividedPowers I} {κ' : DividedPowers I'} {σ : R →+* R'}
    (h : IsDPMorphism κ κ' σ) (u : M →ₛₗ[σ] M') : IsDPMorphism (extDP M κ) (extDP M' κ') (extMap σ u) := by
  have f : ∀ x, (extMap σ u x).fst = σ x.fst := fun _ ↦ add_zero _
  have s : ∀ x, (extMap σ u x).snd = u x.snd := fun _ ↦ zero_add _
  refine ⟨Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_, fun {n} x hx ↦ TrivSqZeroExt.ext ?_ ?_⟩
  · change (extMap σ u x).fst ∈ I'
    rw [f]
    exact h.1 (Ideal.mem_map_of_mem _ hx)
  · rw [fst_extDP, f, f, fst_extDP, h.2 x.fst hx]
  · rw [snd_extDP, f, s, s, snd_extDP, u.map_smulₛₗ]
    cases n with
    | zero => simp [dpPred]
    | succ n => rw [dpPred, dpPred, h.2 x.fst hx]
variable {T T' : Type} [CommRing T] [Algebra T R] [Module T M] [IsScalarTower T R M]
  [CommRing T'] [Algebra T' R'] [Module T' M'] [IsScalarTower T' R' M']
def IsDPDer (κ : DividedPowers I) (D : Derivation T R M) : Prop :=
  ∀ (n : ℕ), ∀ a ∈ I, D (κ.dpow (n + 1) a) = κ.dpow n a • D a
theorem isDPDerivation_zero_ideal (D : Derivation T R M) : IsDPDer (dp0 R) D := fun n a ha ↦ by
  rw [Ideal.mem_bot.1 ha, dpow_eval_zero _ n.succ_ne_zero, map_zero, smul_zero]
theorem IsDPDer.isDPMorphism {κ : DividedPowers I} {D : Derivation T R M} (h : IsDPDer κ D) :
    IsDPMorphism κ (extDP M κ) (derSec D : R →+* TrivSqZeroExt R M) := by
  refine ⟨Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_, fun {n} a ha ↦ TrivSqZeroExt.ext ?_ ?_⟩
  · change (derSec D a).fst ∈ I
    rwa [fst_derSec]
  · exact (fst_extDP _ _ _).trans (by rw [RingHom.coe_coe, fst_derSec, fst_derSec])
  · rw [snd_extDP, RingHom.coe_coe, fst_derSec, snd_derSec, snd_derSec]
    cases n with
    | zero => simp [dpPred, κ.dpow_zero ha]
    | succ n => exact (h n a ha).symm
variable (M) in

theorem isDPMorphism_inl (κ : DividedPowers I) :
    IsDPMorphism κ (extDP M κ) (algebraMap R (TrivSqZeroExt R M)) := by
  refine ⟨Ideal.map_le_iff_le_comap.2 fun a ha ↦ ha, fun {n} a _ ↦ TrivSqZeroExt.ext (fst_extDP _ _ _) ?_⟩
  exact (snd_extDP _ _ _).trans (smul_zero _)
section Conn
variable {S S' : Scheme.{0}} (κ : DividedPowers I) (t : S ⟶ Sp R) (A : Over S) [GrpObj A]
theorem secMor {σ : R →+* TrivSqZeroExt R M} (hσ : IsDPMorphism κ (extDP M κ) σ) (e : ∀ r, (σ r).fst = r) :
    GrpMor κ t A (extDP M κ) (t ≫ spMap (pr R M)) A σ (𝟙 S) (Over.Hom.left (𝟙 A)) :=
  GrpMor.of_hom hσ (by
    rw [Category.assoc, ← Cris.spMap_comp, show (pr R M).comp σ = RingHom.id R from RingHom.ext e, Cris.spMap_id,
      Category.comp_id]) (𝟙 A)
variable (M) in

theorem inlMor : GrpMor κ t A (extDP M κ) (t ≫ spMap (pr R M)) A (algebraMap R (TrivSqZeroExt R M)) (𝟙 S)
    (Over.Hom.left (𝟙 A)) := secMor κ t A (isDPMorphism_inl M κ) fun _ ↦ rfl
def inrPull (ω : M ⊗[R] prim κ t A) : prim (extDP M κ) (t ≫ spMap (pr R M)) A :=
  liftSemi (inlMor M κ t A).pull ((inrHom R M).rTensor _ ω)
variable {κ}
def IsConn {D : Derivation T R M} (hD : IsDPDer κ D) (c : prim κ t A) (ω : M ⊗[R] prim κ t A) : Prop :=
  (secMor κ t A hD.isDPMorphism (fst_derSec D)).pull c = (inlMor M κ t A).pull c + inrPull κ t A ω
variable {t A} {D : Derivation T R M} {hD : IsDPDer κ D} {c c' : prim κ t A} {ω ω' : M ⊗[R] prim κ t A}
theorem inrPull_tmul (m : M) (c : prim κ t A) :
    inrPull κ t A (m ⊗ₜ c) = (inr m : TrivSqZeroExt R M) • (inlMor M κ t A).pull c := rfl
theorem inrPull_add (ω ω' : M ⊗[R] prim κ t A) : inrPull κ t A (ω + ω') = inrPull κ t A ω + inrPull κ t A ω' := by
  simp only [inrPull, map_add]
theorem inrPull_zero : inrPull κ t A (0 : M ⊗[R] prim κ t A) = 0 := by
  simp only [inrPull, map_zero]
theorem IsConn.add (h : IsConn t A hD c ω) (h' : IsConn t A hD c' ω') : IsConn t A hD (c + c') (ω + ω') := by
  rw [IsConn, map_add, map_add, inrPull_add, h, h']
  abel
theorem IsConn.pull (h : IsConn t A hD c ω) {κ' : DividedPowers I'} {t' : S' ⟶ Sp R'} {A' : Over S'} [GrpObj A']
    {σ : R →+* R'} {b : S' ⟶ S} {φ : A'.left ⟶ A.left} (m : GrpMor κ t A κ' t' A' σ b φ)
    {D' : Derivation T' R' M'} (hD' : IsDPDer κ' D') (u : M →ₛₗ[σ] M') (e : ∀ r, D' (σ r) = u (D r)) :
    IsConn t' A' hD' (m.pull c) (TensorProduct.map u m.pull ω) := by
  have k : GrpMor (extDP M κ) (t ≫ spMap (pr R M)) A (extDP M' κ') (t' ≫ spMap (pr R' M')) A' (extMap σ u) b φ :=
    ⟨isDPMorphism_extMap m.dp u, by
      rw [← Category.assoc, m.base, Category.assoc, Category.assoc, ← Cris.spMap_comp, ← Cris.spMap_comp]
      exact congrArg (fun q ↦ t' ≫ spMap q) (RingHom.ext fun x ↦ (add_zero _).symm), m.w, m.mul⟩
  have k₀ : ∀ c, k.pull ((inlMor M κ t A).pull c) = (inlMor M' κ' t' A').pull (m.pull c) := fun c ↦
    (GrpMor.pull_pull _ k (m.comp (inlMor M' κ' t' A'))
      (fun r ↦ by ext <;> simp [extMap, algebraMap_eq_inl]) (by simp) c).trans
      (GrpMor.pull_pull _ _ _ (fun _ ↦ rfl) rfl c).symm
  have k₁ : k.pull ((secMor κ t A hD.isDPMorphism (fst_derSec D)).pull c) =
      (secMor κ' t' A' hD'.isDPMorphism (fst_derSec D')).pull (m.pull c) :=
    (GrpMor.pull_pull _ k (m.comp (secMor κ' t' A' hD'.isDPMorphism (fst_derSec D')))
      (fun r ↦ by ext <;> simp [extMap, e]) (by simp) c).trans (GrpMor.pull_pull _ _ _ (fun _ ↦ rfl) rfl c).symm
  have k₂ : ∀ ω, k.pull (inrPull κ t A ω) = inrPull κ' t' A' (TensorProduct.map u m.pull ω) := fun ω ↦ by
    induction ω with
    | zero => simp only [map_zero, inrPull_zero]
    | add a b ha hb => simp only [map_add, inrPull_add, ha, hb]
    | tmul x c =>
      rw [map_tmul, inrPull_tmul, inrPull_tmul, LinearMap.map_smulₛₗ, k₀]
      congr 1
      ext <;> simp [extMap]
  rw [IsConn, ← k₁, h, map_add, k₀, k₂]
end Conn
section Abelian
open GlobalTheory.Published
variable {R₀ R₀' : Type} [CommRing R₀] [CommRing R₀'] {κ : DividedPowers I} {κ' : DividedPowers I'}
  {π : R →+* R₀} {π' : R' →+* R₀'} {A₀ : Over (Sp R₀)} [GrpObj A₀] {A₀' : Over (Sp R₀')} [GrpObj A₀']
  {A : Over (Sp R)} [GrpObj A] {i : A₀.left ⟶ A.left} {g : ℕ}
end Abelian
end GlobalTheory.CrysConn


