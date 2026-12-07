-- Prove2me | solution 1 for GlobalTheory.DegCnt.PairMean.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:57:43.568886+00:00
-- url     : https://prove2.me/submissions/9cebe4a4-2362-4019-b791-72728eff8bc5

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_e7.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanPrimitiveSublatticesGenusDefiniteLatticeStatement
import Definitions.hex_0d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairsIsometryNoFixedVectorCountBoundStatement
import Definitions.hex_8a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountIsometryPairsWithGivenFixedSpaceStatement
import Definitions.hex_20.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMassStatement
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_29.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplex
import Definitions.hex_d0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscNResNeZero
import Theorems.hex_fc.hex_4b.Thm_GlobalTheory_DegCnt_PairMean_genBy_of_genus
import Theorems.hex_ca.hex_dc.Thm_GlobalTheory_DegCnt_PairMean_discN_top
import Theorems.hex_68.hex_bc.Thm_GlobalTheory_DegCnt_PairMean_pd_nondeg
import Theorems.hex_4a.hex_17.Thm_GlobalTheory_DegCnt_PairMean_discN_res_ne_zero
import Theorems.hex_ce.hex_f9.Thm_GlobalTheory_DegCnt_PairMean_of_equiv
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_DegCnt_PairMean_encard_fibres_le
import Theorems.hex_48.hex_21.Thm_GlobalTheory_DegCnt_PairMean_encard_cover_le
import Theorems.hex_59.hex_51.Thm_GlobalTheory_DegCnt_PairMean_orbSum_le_lin
import Theorems.hex_84.hex_be.Thm_GlobalTheory_DegCnt_PairMean_mid_bound
import Theorems.hex_ba.hex_cb.Thm_GlobalTheory_DegCnt_PairMean_top_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_a5.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_dual
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_d1.hex_ac.Thm_GlobalTheory_DegCnt_DatCount_GenBy_trans
import Theorems.hex_62.hex_d8.Thm_GlobalTheory_DegCnt_DatCount_main
import Theorems.hex_30.hex_ac.Thm_GlobalTheory_DegCnt_FixDisc_main
import Theorems.hex_ab.hex_db.Thm_GlobalTheory_DegCnt_FixedSpaceCount_main
import Theorems.hex_b9.hex_d3.Thm_GlobalTheory_DegCnt_PrimGenus_main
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
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5d.hex_8b.Thm_GlobalTheory_MassOrth_main
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_Mass_CyclicDisc_main
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_Mass_CyclicGenus_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_04.hex_82.Thm_GlobalTheory_Mass_FewOrbits_main
import Theorems.hex_9b.hex_ea.Thm_GlobalTheory_Mass_FixedSub_pd_nondeg
import Theorems.hex_43.hex_de.Thm_GlobalTheory_Mass_GenusOrb_main
import Theorems.hex_e1.hex_ac.Thm_GlobalTheory_Mass_Glue_main
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_Mass_Hyperplane_main
import Theorems.hex_05.hex_81.Thm_GlobalTheory_Mass_LocWitt_Rel_trans
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_Mass_LocWitt_main
import Theorems.hex_b9.hex_4a.Thm_GlobalTheory_Mass_MaxExists_main
import Theorems.hex_d5.hex_1a.Thm_GlobalTheory_Mass_MaxGenus_main
import Theorems.hex_4a.hex_47.Thm_GlobalTheory_Mass_OrbMono_main
import Theorems.hex_88.hex_b2.Thm_GlobalTheory_Mass_OrbTransport_main
import Theorems.hex_b8.hex_90.Thm_GlobalTheory_Mass_PrimDisc_main
import Theorems.hex_5d.hex_92.Thm_GlobalTheory_Mass_PrimMean_main
import Theorems.hex_e6.hex_81.Thm_GlobalTheory_Mass_PrimMove_main
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_Mass_SameBad_main
import Theorems.hex_a8.hex_9d.Thm_GlobalTheory_Mass_SpaceMass_main
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_98.hex_4a.Thm_GlobalTheory_Mass_StabSplit_main
import Theorems.hex_c8.hex_17.Thm_GlobalTheory_Mass_StabSplit_res_apply
import Theorems.hex_57.hex_b9.Thm_GlobalTheory_MaxLatDet_main
import Theorems.hex_59.hex_77.Thm_GlobalTheory_MaxLatLam_main
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_MaxLatStruct_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_f8.hex_72.Thm_GlobalTheory_OrthoMass_main
import Theorems.hex_e2.hex_60.Thm_GlobalTheory_PairNoFix_main
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_e1.hex_65.Thm_GlobalTheory_SublatCount_main
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_T_count_isometry_pairs_with_given_fixed_space
import Theorems.hex_20.hex_c7.Thm_GlobalTheory_T_hermitianGenusMass_eq_orbitStabilizerMass
import Theorems.hex_e5.hex_3a.Thm_GlobalTheory_T_mean_primitiveSublattices_genus_definiteLattice
import Theorems.hex_54.hex_6f.Thm_GlobalTheory_T_pairs_isometry_no_fixed_vector_count_bound
import Theorems.hex_1e.hex_26.Thm_GlobalTheory_TraceCount_main
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2c.hex_6d.Thm_GlobalTheory_rootDiscr_ge_three_halves_of_totallyComplex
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_48.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_last
import Theorems.hex_38.hex_bd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_mid
import Theorems.hex_d6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_zero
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
attribute [local simp] GlobalTheory.Mass.StabSplit.res_apply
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
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_last
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_mid
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_zero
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
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PairMean
set_option maxHeartbeats 800000
namespace GlobalTheory.DegCnt.PairMean
theorem _root_.solution : MinkowskiBound → GlobalTheory.Mass.MaxMass → Formalism.HermitianLatticesTheory.SiegelMassRatio → ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → HasOrtho K → 1 ≤ Formalism.HermitianLatticesTheory.vInv K → GlobalTheory.Mass.PD H.B.flip → 3 ≤ (Module.finrank K V) → ∀ (T : ℕ) (L₀ : Submodule (𝓞 K) V) (Mb : ℝ), T.Prime → (∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) → GlobalTheory.Mass.IsIntLat H.B.flip L₀ → Nonempty ((↥(Formalism.HermitianLatticesTheory.dual H.B.flip L₀) ⧸ L₀.comap (Formalism.HermitianLatticesTheory.dual H.B.flip L₀).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})) → Mb = (20 * ((Formalism.HermitianLatticesTheory.fDeg K) : ℝ) * (2 * Formalism.HermitianLatticesTheory.vInv K) ^ 2) ^ (2 * ((Formalism.HermitianLatticesTheory.fDeg K) : ℝ) * (6 + cf K)) → ∀ D₀ : ℝ, D₀ = (T : ℝ) ^ (2 * (Formalism.HermitianLatticesTheory.fDeg K)) → ∀ (g j x x' : ℕ) (Y : ℝ), 2 ≤ g → 1 ≤ x → 1 ≤ x' → Y = (x : ℝ) * x' * D₀ ^ 2 → GlobalTheory.Mass.orbSum (Formalism.HermitianLatticesTheory.isom H.B.flip) (Formalism.HermitianLatticesTheory.genus H.B.flip L₀) (fun L => (((Trip H g L j x x').encard : ℕ∞) : ℝ≥0∞)) ≤ ENNReal.ofReal (Formalism.HermitianLatticesTheory.mass H.B.flip L₀ * ((x : ℝ) * x') ^ (((Module.finrank K V) : ℝ) / 2) * Y ^ (6 * (j : ℝ) + 10 + 4 * cf K) * (1 + Mb * (2 * Formalism.HermitianLatticesTheory.vInv K) ^ (Formalism.HermitianLatticesTheory.fDeg K) * (∑ s ∈ Finset.Ico 1 (Module.finrank K V), ((32 / (g : ℝ)) ^ ((Module.finrank K V) * (Formalism.HermitianLatticesTheory.fDeg K)) * ((4 * (Module.finrank K V) * (Formalism.HermitianLatticesTheory.fDeg K) : ℕ) : ℝ) ^ (4 * (Formalism.HermitianLatticesTheory.fDeg K)) * Y ^ 7) ^ s) + ((2 / (g : ℝ)) ^ ((Module.finrank K V) * (Formalism.HermitianLatticesTheory.fDeg K)) * ((4 * (Module.finrank K V) * (Formalism.HermitianLatticesTheory.fDeg K) : ℕ) : ℝ) ^ (4 * (Formalism.HermitianLatticesTheory.fDeg K)) * D₀ * x * x') ^ (Module.finrank K V))) := by
  intro hMk hMax hSi K V _ _ _ _ _ _ _ _ H hK hO hv hpd hk T L₀ Mb hT hTP hL₀ he hMb D₀ hD₀ g j x x' Y hg hx hx' hY
  have hSC := GlobalTheory.T.mean_primitiveSublattices_genus_definiteLattice hMax hSi K V H hK hO hv hpd hk T L₀ Mb hT hTP hL₀ he hMb D₀ hD₀
  obtain ⟨e⟩ := he
  have hs := flip_isSymm H
  have hnd := pd_nondeg _ hpd
  obtain ⟨hd, t, ht, htM⟩ := of_equiv _ L₀ T e
  rw [(GlobalTheory.rootDiscr_ge_three_halves_of_totallyComplex K hK.1).1] at hd
  obtain ⟨hmass, hm0, -⟩ := GlobalTheory.T.hermitianGenusMass_eq_orbitStabilizerMass K V H.B.flip hK hs hpd L₀ hL₀.1
  have hgen := (GlobalTheory.Mass.DiscOrder.main K V H.B.flip hK hs hnd L₀ hL₀).2.2.2.1
  set k := Module.finrank K V with hkdef
  set f := Formalism.HermitianLatticesTheory.fDeg K with hf
  set m := Formalism.HermitianLatticesTheory.mass H.B.flip L₀ with hm
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = T ^ (2 * f) := ⟨_, rfl⟩
  rw [← hD] at hd
  have hDD : D₀ = D := by rw [hD₀, hD]; push_cast; rfl
  have hD1 : 1 ≤ D := by rw [hD]; exact Nat.one_le_pow _ _ hT.pos
  subst hDD
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hc : 0 ≤ cf K := add_nonneg zero_le_one (Real.logb_nonneg one_lt_two (by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)))
  have hMb0 : 0 ≤ Mb := by rw [hMb]; positivity
  have hA : 0 ≤ Mb * (2 * Formalism.HermitianLatticesTheory.vInv K) ^ f := by positivity
  have hX1 : (1 : ℝ) ≤ (x : ℝ) * x' := by exact_mod_cast Nat.mul_pos hx hx'
  have hY1 : (D : ℝ) * ((x : ℝ) * x') ≤ Y := by rw [hY]; nlinarith [mul_nonneg (sub_nonneg.2 hX1) (sub_nonneg.2 hD1')]
  have hY2 : 1 ≤ Y := le_trans (one_le_mul_of_one_le_of_one_le hD1' hX1) hY1
  have Y0 : 0 < Y := by linarith
  set c := cf K with hcdef
  set Z := ((x : ℝ) * x') ^ ((k : ℝ) / 2) with hZ
  have Z0 : 0 ≤ Z := by positivity
  set Pk := ((2 / (g : ℝ)) ^ (k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * f) * D * x * x') ^ k with hPk
  have Pk0 : 0 ≤ Pk := by positivity
  let I : Finset (ℕ × ℕ) := Finset.Ico 1 k ×ˢ Finset.Icc 1 (D * x * x')
  let B : ℕ × ℕ → ℝ := fun i => ((2 / (g : ℝ)) ^ (2 * i.1 * f) * D * x * x' / i.2) ^ ((k : ℝ) / 2) *
    ((x : ℝ) * x') ^ (2 * (i.1 : ℝ) + 2 * c + 1) * Y ^ (3 * (2 * j + 1)) * ((4 * i.1 * f : ℕ) : ℝ) ^ (4 * i.1 * f)
  have h1 := orbSum_le_lin (G := Formalism.HermitianLatticesTheory.isom H.B.flip) (Formalism.HermitianLatticesTheory.genus H.B.flip L₀)
    (fun L => (((Trip H g L j x x').encard : ℕ∞) : ℝ≥0∞))
    (ENNReal.ofReal (Z * Y ^ (6 * (j : ℝ) + 10 + 4 * c) * (1 + Pk))) I
    (fun i L => (((GlobalTheory.Mass.primSp H.B.flip L (k - i.1) i.2).encard : ℕ∞) : ℝ≥0∞))
    (fun i => ENNReal.ofReal (B i)) (by
      intro L hL
      obtain ⟨hLi, hLd⟩ := hgen L hL
      rw [hd] at hLd
      have hG : GenBy (Formalism.HermitianLatticesTheory.dual H.B.flip L) L 1 := genBy_of_genus _ hs hL₀.1 hL
        (fun x hx => (Formalism.HermitianLatticesTheory.isomAct_mem_dual _ L x).2 fun y hy => hLi.2 y hy x hx)
        (by rw [hLd]; omega) t ht htM
      have ps := fun s n U => GlobalTheory.T.count_isometry_pairs_with_given_fixed_space hMk K V H hK hpd L g j D hLi hLd hG hg x x' s n U hx hx'
      have pk := GlobalTheory.T.pairs_isometry_no_fixed_vector_count_bound hMk K V H hK hpd L g j D hLi hLd hG hg x x' hx hx'
      rw [← hY] at ps pk
      refine (encard_cover_le _ {p ∈ Trip H g L j x x' | fixSp p.2.2 = ⊤}
        {p ∈ Trip H g L j x x' | fixSp p.2.2 = ⊥} I
        (fun i => {p ∈ Trip H g L j x x' | fixSp p.2.2 ∈ GlobalTheory.Mass.primSp H.B.flip L (k - i.1) i.2}) ?_).trans ?_
      · intro p hp
        by_cases h1 : fixSp p.2.2 = ⊤
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        by_cases h2 : fixSp p.2.2 = ⊥
        · exact Or.inl (Or.inr ⟨hp, h2⟩)
        have l1 : Module.finrank K (fixSp p.2.2) < k := Submodule.finrank_lt h1
        have l2 : Module.finrank K (fixSp p.2.2) ≠ 0 := fun e => h2 (Submodule.finrank_eq_zero.1 e)
        have l3 := Nat.one_le_iff_ne_zero.2 (discN_res_ne_zero hK _ hs hpd hLi (fixSp p.2.2))
        have l4 := ps (k - Module.finrank K (fixSp p.2.2)) _ (fixSp p.2.2) l3 (by omega) rfl
        refine Or.inr (Set.mem_biUnion (x := (k - Module.finrank K (fixSp p.2.2),
          GlobalTheory.Mass.discN (GlobalTheory.Mass.hRes H.B.flip (fixSp p.2.2)) (GlobalTheory.Mass.latIn (fixSp p.2.2) L))) ?_
          ⟨hp, by simp only; omega, rfl⟩)
        simp only [I, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico, Finset.mem_Icc]
        refine ⟨by omega, l3, ?_⟩
        by_contra hn
        rw [if_neg (fun a => hn (by exact_mod_cast a))] at l4
        have : ({q ∈ Trip H g L j x x' | fixSp q.2.2 = fixSp p.2.2}).encard = 0 := by simpa using l4
        exact (Set.eq_empty_iff_forall_notMem.1 (Set.encard_eq_zero.1 this)) p ⟨hp, rfl⟩
      · refine add_le_add ?_ (Finset.sum_le_sum fun i hi => encard_fibres_le _ _ _ _ fun U hU => ?_)
        · have p0 := ps 0 D ⊤ hD1 (by simp) ((discN_top _ _).trans hLd)
          rw [if_pos (by nlinarith)] at p0
          rw [mul_add, mul_one, ENNReal.ofReal_add (by positivity) (by positivity)]
          refine add_le_add (p0.trans (ENNReal.ofReal_le_ofReal
            (top_bound c D _ Y g k f j x x' hc hD1' rfl hX1 hY))) (pk.trans (ENNReal.ofReal_le_ofReal ?_))
          have : Y ^ (c + 3 * (2 * (j : ℝ) + 1)) ≤ Y ^ (6 * (j : ℝ) + 10 + 4 * c) :=
            Real.rpow_le_rpow_of_exponent_le hY2 (by linarith)
          change Z * _ * Pk ≤ _
          gcongr
        · simp only [I, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hi
          have p1 := ps i.1 i.2 U hi.2.1 (by rw [hU.1]; omega) hU.2
          rw [if_pos (by exact_mod_cast hi.2.2)] at p1
          exact p1)
  refine h1.trans ?_
  rw [← hmass, ← ENNReal.ofReal_mul hm0.le]
  set C : ℕ → ℝ := fun s => ((32 / (g : ℝ)) ^ (k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * f) * Y ^ 7) ^ s with hC
  have C0 : ∀ s, 0 ≤ C s := fun s => pow_nonneg (by positivity) _
  set A := Mb * (2 * Formalism.HermitianLatticesTheory.vInv K) ^ f with hAdef
  have h2 : ∑ i ∈ I, GlobalTheory.Mass.orbSum (Formalism.HermitianLatticesTheory.isom H.B.flip) (Formalism.HermitianLatticesTheory.genus H.B.flip L₀)
      (fun L => (((GlobalTheory.Mass.primSp H.B.flip L (k - i.1) i.2).encard : ℕ∞) : ℝ≥0∞)) * ENNReal.ofReal (B i) ≤
      ∑ i ∈ I, ENNReal.ofReal (m * Z * Y ^ (6 * (j : ℝ) + 9 + 4 * c) * A * C i.1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [I, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hi
    refine (mul_le_mul_left (hSC i.1 i.2 hi.1.1 hi.1.2 hi.2.1) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mid_bound m A c D _ Y g i.2 i.1 k f j x x' hm0.le hA hc hD1' rfl hX1 hY hg
      hi.2.1 (by rw [← mul_assoc]; exact_mod_cast hi.2.2) hi.1.2.le)
  refine (add_le_add_right h2 _).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := C0 i.1; positivity),
    ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ => by have := C0 i.1; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ∑ i ∈ I, m * Z * Y ^ (6 * (j : ℝ) + 9 + 4 * c) * A * C i.1 =
      (D * ((x : ℝ) * x')) * (m * Z * Y ^ (6 * (j : ℝ) + 9 + 4 * c) * A * ∑ s ∈ Finset.Ico 1 k, C s) := by
    rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [mul_assoc]
  have e2 : Y ^ (6 * (j : ℝ) + 10 + 4 * c) = Y * Y ^ (6 * (j : ℝ) + 9 + 4 * c) := by
    rw [← Real.rpow_one_add' Y0.le (by positivity)]
    congr 1
    ring
  have S0 : 0 ≤ ∑ s ∈ Finset.Ico 1 k, C s := Finset.sum_nonneg fun s _ => C0 s
  have b := mul_le_mul_of_nonneg_right hY1
    (show 0 ≤ m * Z * Y ^ (6 * (j : ℝ) + 9 + 4 * c) * A * ∑ s ∈ Finset.Ico 1 k, C s by positivity)
  rw [e1, e2]
  refine (add_le_add_right b _).trans (le_of_eq ?_)
  ring
end GlobalTheory.DegCnt.PairMean
