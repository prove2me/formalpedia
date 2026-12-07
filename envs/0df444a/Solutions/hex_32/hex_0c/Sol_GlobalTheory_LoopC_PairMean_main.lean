-- Prove2me | solution 1 for GlobalTheory.LoopC.PairMean.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:27:20.177691+00:00
-- url     : https://prove2.me/submissions/8163bf49-e50a-4479-8626-8880a642fb75

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_5b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMass
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_17.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopCountExponentBound
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_54.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMeanStatement
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthTransversalFlagsInfIsotropicEqBotStatement
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LiftedFlagLatticeChainSpansStatement
import Definitions.hex_ff.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairLatticeLeLiftedPairLatticeSupIsotropicStatement
import Definitions.hex_03.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCommonSublatticeSmallDetStatement
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardSublatticesBoundedDetLeSumStatement
import Definitions.hex_dd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XLamLeSmulSupXLamAdmissibleFlagStatement
import Definitions.hex_a3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormPosOnOrthLiftedFlagStatement
import Definitions.hex_c6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsometryUniqueOnOrthModIsotropicStatement
import Definitions.hex_32.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPairMoveByIntegralUnipotentStatement
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSeenInDefiniteSpaceDetRankIndexStatement
import Definitions.hex_ba.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CntPrimLatticeImageIsometryStatement
import Definitions.hex_26.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeSizeZ
import Theorems.hex_8a.hex_cf.Thm_GlobalTheory_LoopC_PairMean_cnt_triples
import Theorems.hex_49.hex_d1.Thm_GlobalTheory_LoopC_PairMean_pair_sub
import Theorems.hex_8e.hex_8e.Thm_GlobalTheory_LoopC_PairMean_pEqv_iff
import Theorems.hex_05.hex_f9.Thm_GlobalTheory_LoopC_PairMean_mean_le
import Theorems.hex_47.hex_f7.Thm_GlobalTheory_LoopC_PairMean_sum_bound
import Theorems.hex_df.hex_5d.Thm_GlobalTheory_LoopC_PairMean_K_bound
import Theorems.hex_b1.hex_f4.Thm_GlobalTheory_LoopC_PairMean_Xi_mono
import Theorems.hex_6b.hex_14.Thm_GlobalTheory_LoopC_PairMean_rpow_le_HHZ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b8.hex_8d.Thm_Formalism_HermitianLatticesTheory_final_massBasic
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_dc.hex_e2.Thm_GlobalTheory_ClearingDenominatorsInOrder_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_13.hex_27.Thm_GlobalTheory_LoopC_Base_main
import Theorems.hex_df.hex_4a.Thm_GlobalTheory_LoopC_BetaUniq_main
import Theorems.hex_29.hex_4c.Thm_GlobalTheory_LoopC_CommonSub_main
import Theorems.hex_b4.hex_d7.Thm_GlobalTheory_LoopC_DetCard_main
import Theorems.hex_43.hex_31.Thm_GlobalTheory_LoopC_FrCount_main
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_LoopC_FrEqv_TEqv_equivalence
import Theorems.hex_1b.hex_4d.Thm_GlobalTheory_LoopC_GlueCount_main
import Theorems.hex_0b.hex_72.Thm_GlobalTheory_LoopC_GramSize_main
import Theorems.hex_4b.hex_b5.Thm_GlobalTheory_LoopC_Lifts_main
import Theorems.hex_9f.hex_6e.Thm_GlobalTheory_LoopC_PerpDisc_main
import Theorems.hex_ac.hex_62.Thm_GlobalTheory_LoopC_PerpFlags_main
import Theorems.hex_2f.hex_50.Thm_GlobalTheory_LoopC_RowGlue_main
import Theorems.hex_79.hex_99.Thm_GlobalTheory_LoopC_RowSplit_main
import Theorems.hex_27.hex_3d.Thm_GlobalTheory_LoopC_RowsGenus_main
import Theorems.hex_37.hex_2b.Thm_GlobalTheory_LoopC_SeenIso_main
import Theorems.hex_2d.hex_3f.Thm_GlobalTheory_LoopC_SubCount_main
import Theorems.hex_b9.hex_c4.Thm_GlobalTheory_LoopC_TermsOver_main
import Theorems.hex_2b.hex_53.Thm_GlobalTheory_LoopC_WMem_main
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_Mass_CyclicGenus_main
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_Mass_DetAgree_main
import Theorems.hex_70.hex_4e.Thm_GlobalTheory_Mass_DetNat_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_43.hex_de.Thm_GlobalTheory_Mass_GenusOrb_main
import Theorems.hex_af.hex_bb.Thm_GlobalTheory_Mass_GenusOrb_trace_pos_of_PD
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_Mass_Hyperplane_main
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_83.Thm_GlobalTheory_SpanInfEq_main
import Theorems.hex_ce.hex_f6.Thm_GlobalTheory_T_cntPrim_latticeImage_isometry
import Theorems.hex_4c.hex_56.Thm_GlobalTheory_T_count_terms_gramClass_over_sublattice
import Theorems.hex_dd.hex_9a.Thm_GlobalTheory_T_encard_sublattices_bounded_det_le_sum
import Theorems.hex_0e.hex_ea.Thm_GlobalTheory_T_rowLattices_mean_eq_genus_mean
import Theorems.hex_5d.hex_44.Thm_GlobalTheory_T_standardBaseFlag_complement_integralLattice
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_cf.hex_f6.Thm_GlobalTheory_loop_count_exponent_bound
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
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
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.PairMean
namespace GlobalTheory.LoopC.PairMean
theorem _root_.solution : ∀ Cg cb Cu cT CT C0 A Ad C₁ : ℝ, 0 ≤ C₁ → ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl : ℝ), 1 ≤ Cl → Formalism.MainNotions.S.UnitaryVolumeMass.stLem3L0 D u → Formalism.MainNotions.S.UnitaryVolumeMass.congruence_at_split_frobenius_holds D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C₁ → Formalism.MainNotions.S.UnitaryVolumeMass.MeanFlagPairCount D large₂ u u' C' Cl Cg cb Cu cT CT C0 A Ad C := by
  intro Cg cb Cu cT CT C0 A Ad C₁ hC₁
  obtain ⟨C₂, hC₂⟩ := GlobalTheory.T.count_terms_gramClass_over_sublattice Cg cb Cu cT CT C0 A
  obtain ⟨C₃, -, hC₃⟩ := GlobalTheory.loop_count_exponent_bound (max C₁ 1) (max Ad 1 * 8) (le_max_right _ _)
  refine ⟨max (max C₂ C₃) (max (max C₁ 1) |CT|), ?_⟩
  intro C hC D large₂ u u' C' Cl hCl _ H1 hyp F0 he hz what₂ hrows Z' Z'' r1 r2 s s2 sk De d1 d2
  simp only [ge_iff_le, max_le_iff] at hC
  obtain ⟨⟨c2, c3⟩, ⟨c1, c0⟩, cT'⟩ := hC
  rcases what₂.eq_empty_or_nonempty with rfl | ⟨Λ₀, hΛ₀⟩
  · simp [MeanLe]
  have hst : Stand D u u' := hyp.2.1
  have hbase : IsBase D u F0 := ⟨he, hz⟩
  obtain ⟨-, p1, p2, p3, p4, p5, -, g1, g2, -⟩ := id hst
  have hg : 3 ≤ gS D := by
    have := g1.two_le
    have := g2.two_le
    unfold gS
    nlinarith
  have hb : 1 ≤ large₂.sc.b := Real.one_le_exp (Real.rpow_nonneg (by linarith [large₂.sc.one_lt_alt]) _)
  have hT : Tr D u ≤ large₂.sc.b ^ (CT * D.R.m) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hyp.1.1
    exact (h u).2
  have hf : 1 ≤ D.R.f := by
    have : 0 < D.R.f := by unfold Ranks.f Ranks.n; positivity
    exact this
  have hm1 : (1 : ℝ) ≤ D.R.m := by have := D.R.two_le_m; exact_mod_cast (by omega : 1 ≤ D.R.m)
  have hm : (D.R.m : ℝ) = 2 * D.R.rS + 2 := by exact_mod_cast (GlobalTheory.real_places_facts D).2.2.2.1
  have hN1 : 1 ≤ NT D u := one_le_pow₀ (by exact_mod_cast (show 1 ≤ Tu D u by omega))
  have o1 : 1 ≤ HHZ D large₂.sc.b C Z' := by simpa using rpow_le_HHZ D _ C 0 hb c0 (by positivity) Z'
  have o2 : 1 ≤ HHZ D large₂.sc.b C Z'' := by simpa using rpow_le_HHZ D _ C 0 hb c0 (by positivity) Z''
  have hN : NT D u ≤ HHZ D large₂.sc.b C Z' := by
    refine le_trans ?_ (rpow_le_HHZ D _ C (CT * D.R.m * (D.R.f : ℕ)) hb c0 ?_ Z')
    · rw [Real.rpow_mul_natCast (by linarith), NT]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hT _
    · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have := le_abs_self CT
      nlinarith [mul_le_mul_of_nonneg_right (this.trans cT') (by linarith : (0 : ℝ) ≤ D.R.m),
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C) (by linarith : (0 : ℝ) ≤ D.R.m))
          (by linarith : (0 : ℝ) ≤ D.R.m - 1)]
  have hHb : Hb large₂.sc.b C₁ D.R.m D.R.f ≤ HHZ D large₂.sc.b C Z' := rpow_le_HHZ D _ C _ hb c0 (by gcongr) Z'
  have q1 : HHZ D large₂.sc.b C Z' ≤ HHZ D large₂.sc.b C Z' * HHZ D large₂.sc.b C Z'' := le_mul_of_one_le_right (by linarith) o2
  have q2 : HHZ D large₂.sc.b C Z'' ≤ HHZ D large₂.sc.b C Z' * HHZ D large₂.sc.b C Z'' := le_mul_of_one_le_left (by linarith) o1
  generalize HHZ D large₂.sc.b C Z' * HHZ D large₂.sc.b C Z'' = HH at q1 q2 d2 ⊢
  have hH : 1 ≤ HH := o1.trans q1
  have e1 : HH ≤ HH ^ max Ad 1 := Real.self_le_rpow_of_one_le hH (le_max_right _ _)
  have e2 : De ≤ HH ^ max Ad 1 := d2.trans (Real.rpow_le_rpow_of_exponent_le hH (le_max_left _ _))
  have e3 : (HH ^ max Ad 1) ^ 8 = HH ^ (max Ad 1 * 8) := by
    rw [← Real.rpow_mul_natCast (by linarith)]; norm_num
  have e4 : max (max Ad 1 * 8) 3 = max Ad 1 * 8 := max_eq_left (by linarith [le_max_right Ad 1])
  have e5 : 1 ≤ HH ^ max Ad 1 := hH.trans e1
  have e6 : De ≤ (HH ^ max Ad 1) ^ 3 := e2.trans (le_self_pow₀ e5 (by norm_num))
  have fin := hC₃ C c3 s D.R.rS D.R.f De (NT D u) HH (by omega) hf d1 hN1 hH
    (by rw [← e3]; exact e2.trans (le_self_pow₀ e5 (by norm_num))) (hN.trans q1)
  rw [e4, ← e3, ← hm] at fin
  have kb := K_bound s D.R.rS D.R.f De (NT D u) _ (by linarith) (by linarith) e5 e2 ((hN.trans q1).trans e1)
  have s23 := fun Λ hΛ Z hZ P hP hr hd hh => hC₂ C c2 D large₂ u u' C' Cl hCl hyp F0 he hz Λ hΛ Z hZ s (by omega) sk P hP hr
    De (HH ^ max Ad 1) d1 hd hh e6
  have k0 : 0 < NT D u ^ (2 * D.R.rS) * De ^ D.R.rS * 9 ^ (s * D.R.f) *
    (HH ^ max Ad 1) ^ (9 * s + 9 * s * D.R.rS + 16 * D.R.rS ^ 2) := by positivity
  generalize NT D u ^ (2 * D.R.rS) * De ^ D.R.rS * 9 ^ (s * D.R.f) *
    (HH ^ max Ad 1) ^ (9 * s + 9 * s * D.R.rS + 16 * D.R.rS ^ 2) = K at kb s23 k0
  obtain ⟨x0, x1⟩ := Xi_mono D u HH C₁ C s hH hN1 hC₁ c1
  have hf' : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hf
  have lf0 : 0 ≤ Real.log D.R.f := Real.log_nonneg hf'
  have l0 : 0 ≤ lg2f D.R.f := Real.logb_nonneg (by norm_num) (by linarith)
  obtain ⟨-, -, hpos, hlat₀, -⟩ := GlobalTheory.T.standardBaseFlag_complement_integralLattice D u u' F0 Λ₀ hst hbase (hrows.1 Λ₀ hΛ₀)
  obtain ⟨⟨reps, hreps⟩, -, hmass⟩ := Formalism.HermitianLatticesTheory.final_massBasic _ _ (D.sp.X 0).hT (D.sp.X 0).herm
    (GlobalTheory.Mass.GenusOrb.trace_pos_of_PD _ hpos) _ hlat₀
  refine mean_le what₂ _ _ (fun d Λ => (cntPrim (D.sp.X 0).hT (L0X D Λ (lf D F0)) (D.R.k - s) d : ℝ≥0∞))
    (Finset.Icc 1 ⌊De⌋₊) (fun d => (De / (d : ℝ)) ^ ((D.R.k : ℝ) + lg2f D.R.f + 1))
    (fun d => ((d : ℝ) / NT D u) ^ D.R.k * ((d : ℝ) * NT D u) ^ (C₁ * s + C₁ * Real.log D.R.f) * XiS D u HH C₁ s)
    K _ k0.le (fun d _ => by positivity) (fun d _ => by positivity) (fun Λ hΛ => ?_) (fun d hd => ?_) ?_
  · have hR := hrows.1 Λ hΛ
    obtain ⟨hW, -, -, hlat, hint, -⟩ := GlobalTheory.T.standardBaseFlag_complement_integralLattice D u u' F0 Λ hst hbase hR
    refine (cnt_triples (FrEqv.TEqv_equivalence D Λ (lf D F0)) _ _
      (pEqv_iff D (by omega) hg _ Λ hR.2.1 Z' Z'' s De) _ _ _
      (pair_sub D _ Λ hR.2.1 hW hpos hlat.fg hint Z' Z'' s (by omega) De) (ENNReal.ofReal K)
      (ENNReal.ofReal_pos.2 k0).ne' (fun P hP => s23 Λ hR Z' r1 P hP.1 hP.2.1 hP.2.2 (q1.trans e1))
      (fun P hP => s23 Λ hR Z'' r2 P hP.1 hP.2.1 hP.2.2 (q2.trans e1))).trans (mul_le_mul' ?_ le_rfl)
    exact GlobalTheory.T.encard_sublattices_bounded_det_le_sum D _ hpos (GlobalTheory.Mass.RowPerp.main D u F0 he hz).1.2 hlat.fg hint _ De d1
  · have a1 := GlobalTheory.T.rowLattices_mean_eq_genus_mean D u p1 p3 p5 F0 he hz what₂ hrows Λ₀ (hrows.1 Λ₀ hΛ₀) reps hreps
      (fun L => cntPrim (D.sp.X 0).hT L (D.R.k - s) d) (fun γ hγ L => GlobalTheory.T.cntPrim_latticeImage_isometry _ _ _ γ hγ L _ _)
    have a2 := H1 hyp F0 he hz Λ₀ (hrows.1 Λ₀ hΛ₀) reps hreps s s2 sk d (Finset.mem_Icc.1 hd).1 HH (hHb.trans q1)
    rw [ENNReal.ofReal_mul hmass.le] at a2
    refine (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hmass).ne' ENNReal.ofReal_ne_top).1 ?_
    rw [a1, mul_assoc]
    exact mul_le_mul' le_rfl (a2.trans (mul_comm _ _).le)
  · have a1 := sum_bound D.R.k De (NT D u) (C₁ * s + C₁ * Real.log D.R.f)
      (max C₁ 1 * s + max C₁ 1 * Real.log D.R.f) (lg2f D.R.f) _ _ d1 hN1 (by positivity)
      (by have := le_max_left C₁ 1; gcongr) l0 x0 x1
    have x2 := x0.trans x1
    refine (mul_le_mul a1 (pow_le_pow_left₀ k0.le kb 2) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc ((De / NT D u) ^ D.R.k * XiS D u HH C s), mul_assoc ((De / NT D u) ^ D.R.k * XiS D u HH C s)]
    exact mul_le_mul_of_nonneg_left fin (by positivity)
end GlobalTheory.LoopC.PairMean
