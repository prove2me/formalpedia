-- Prove2me | solution 1 for P2M_Formalism_L2_S_Pv_Mom_BM_besselSchur__of_dec_c481284759bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:43:36.627618+00:00
-- url     : https://prove2.me/submissions/de7b8b0d-6f11-4f90-ad8e-26fbb20a8d1c

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_c0.hex_bc.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs
import Definitions.hex_5b.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurD
import Definitions.hex_52.hex_15.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSplitLargeGapOfBesselBranching
import Definitions.hex_cc.hex_63.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_SmoothIrreducibility_SmoothVectorsIrreducible
import Definitions.hex_43.hex_86.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSchurOfDec
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_62.hex_73.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_congr
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_e1.hex_c5.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_smooth_zero
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_42.hex_47.Thm_Formalism_FourierDecayAlt_P_Mx4_prod_zero
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_c5.hex_52.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_90.hex_84.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_smooth_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_ad.Thm_Formalism_L2_SG_AmpOrbPf_psiGen_const
import Theorems.hex_6e.hex_39.Thm_Formalism_L2_SG_Pf_admitted_c1
import Theorems.hex_26.hex_13.Thm_Formalism_L2_S_Pv_Mom_psiGenPI_const
import Theorems.hex_69.hex_63.Thm_Formalism_L2_S_Pv_Mom_psiGen_const
import Theorems.hex_66.hex_9e.Thm_Formalism_L2_S_Pv_PeriodG_exponent_ok
import Theorems.hex_cd.hex_ed.Thm_Formalism_L2_S_Pv_PeriodG_periodContG_at
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_f0.hex_f1.Thm_Formalism_MainNotions_BesselShellMomentBounds_ofReal_norm_sq
import Theorems.hex_d2.hex_03.Thm_Formalism_MainNotions_BesselShellMomentBounds_quot_conc
import Theorems.hex_a1.hex_94.Thm_Formalism_MainNotions_BridgeCS3d_isBesselMapSm_iff
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN
import Theorems.hex_02.hex_12.Thm_Formalism_MainNotions_BridgeCSB_muSHaar_of
import Theorems.hex_4b.hex_14.Thm_Formalism_MainNotions_DiscreteSeriesInnerProducts_fdegH_eq
import Theorems.hex_2c.hex_0a.Thm_Formalism_MainNotions_DiscreteSeriesInnerProducts_schurH
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_b9.hex_c3.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kstable_Hpk
import Theorems.hex_9d.hex_67.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth_zero
import Theorems.hex_b1.hex_dd.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_urep_of_DS
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_20.hex_75.Thm_P2M_Formalism_L2_S_Pv_Mom_trans__69472c209b8d
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_d1.hex_09.Thm_PI_WBL_FSW_fdegH_eq
import Theorems.hex_70.hex_3c.Thm_PI_WBL_NIS_schurH
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_24.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_IsPolyN_congr
import Theorems.hex_08.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Fdeg_fdegH_eq
import Theorems.hex_81.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_first_index_val
import Theorems.hex_84.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_first_ne_last_index
import Theorems.hex_92.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_first_ne_middle_index
import Theorems.hex_84.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_iL_ne_iM
import Theorems.hex_ad.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_iL_val
import Theorems.hex_a8.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_iM_inj
import Theorems.hex_55.hex_6b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_iM_ne_iL
import Theorems.hex_35.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_iM_val
import Theorems.hex_e8.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_last_ne_first_index
import Theorems.hex_88.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_lift_iL
import Theorems.hex_8d.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_lift_iM
import Theorems.hex_22.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_lifted_vector_first
import Theorems.hex_3f.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_OB_middle_ne_first_index
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] PI.QnWCellW.cN_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.first_index_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.first_ne_last_index
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.first_ne_middle_index
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.iL_ne_iM
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.iL_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.iM_inj
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.iM_ne_iL
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.iM_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.last_ne_first_index
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.lift_iL
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.lift_iM
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.lifted_vector_first
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Mult1.S0.OB.middle_ne_first_index
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.S.Pv.Mom.BM
namespace Formalism.L2.S.Pv.Mom.BM
theorem _root_.solution (hJ : CompanionTheory.Lime.BM.UniqGap) (hI : CompanionTheory.D.Upq.BesselFunctionalConstruction.Inputs) (hAt : CompanionTheory.Lime.BM.AtFormAdmOne)
    (hBP : CompanionTheory.Lime.BM.BesselSplitLargeGap) (hSI : Formalism.L2.SG.BesselSplit.SmoothIrred)
    (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn : ℝ)
    (hT : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → ParamTieG D Cn) :
    Formalism.MainNotions.S.Pv.Mom.BesselSchur' D large₂ C' Cl Cg cb Cu cT CT C0 Cn := by
  intro hH τ w w' θ W hW lam' hl A hA hTw v hv
  obtain ⟨hka, hG0⟩ := hT hH
  obtain ⟨h, hgap, hok⟩ := hG0 τ lam' hl hA.1
  have hW' := hW
  obtain ⟨hc1, -, hz, -, hTz, -, hG, hUW, -, -, -, hN, hq, -⟩ := hW'
  have hTpos : 0 < Tz D.R.k D.R.rS W.z := by rw [hTz]; exact hTw
  have hA' := hA
  obtain ⟨hHC, hDSH, hB, -, hv0s, hv0ne, -, hcN, hl2, -, -⟩ := hA'

  have hκtop : kapN D θ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hκ0 : kapN D θ ≠ 0 := by
    intro h0
    have hμN : W.μN = 0 := by rw [hN, h0]; unfold haarLie; rw [zero_smul]
    have hS0 : muS W.μW W.μN = 0 := by unfold muS; rw [hμN, Measure.prod_zero, Measure.map_zero]
    have h1 := hq (fun _ => 1) measurable_const
    rw [hS0] at h1
    simp at h1
    exact hG.2.1 h1
  have hNH : IsHaarOn (Nset D.R.k D.R.rS) W.μN := by
    rw [hN]; exact Formalism.MainNotions.BridgeCSB.haarLieN _ _ _ hκ0 hκtop

  set c1 : ℂ := ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) with hc1def
  have hc1ne : c1 ≠ 0 := by
    have e : (2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) = 2 * kaS D := by
      unfold kaS gg; ring
    rw [hc1def, e]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hB1 : IsBesselMapSm W.z (psi D.R.k D.R.rS W.z c1) A.σ W.π A.B := hB
  have hσ : IsURepOn (UH (Hpk D.R.k D.R.rS)) A.σ := Formalism.MainNotions.LowestKTypeMultiplicity.urep_of_DS hDSH

  have hDSH2 := hDSH
  obtain ⟨PD, hPD, hDSd⟩ := hDSH2
  obtain ⟨S, hS⟩ := hDSd.2.2.2.2.2.1
  obtain ⟨v1, hv1S, hv10, -⟩ := hS.2.2.2.1
  set w0 : A.H := ((‖v1‖⁻¹ : ℝ) : ℂ) • v1 with hw0def
  have hw0 : IsLowUnitH D.R.k D.R.rS (epsSH D.R) lam' A.σ w0 := by
    refine ⟨PD, hPD, ?_, ?_⟩
    · rw [hw0def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv10)
    · exact (le_sSup (show S ∈ {S | IsKTypeOf (epsSH D.R) _ (lowK (epsSH D.R) lam') S} from hS)) (S.smul_mem _ hv1S)
  have hw0sm : IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ w0 :=
    hI.2.2.1 _ _ (epsSH D.R) lam' A.H A.σ hHC hDSH w0
      ⟨S, hS.1, S.smul_mem _ hv1S, Formalism.MainNotions.LowestKTypeMultiplicity.kstable_Hpk hPD hS.2.1⟩
  have hsmx : ∀ x ∈ UH (Hpk D.R.k D.R.rS), IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ (A.σ x w0) :=
    fun x hx => Formalism.MainNotions.LowestKTypeMultiplicity.smooth_orbit hσ hw0sm hx

  have hSide : Formalism.FourierDecayAlt.ThreeDimData.Side D.R.k D.R.rS (epsSH D.R) lam' h A.σ w0 W.z c1 (fun i => ((D.hcW w τ).u i : ℝ))
      W.π W.μW W.μN W.μG W.νS :=
    ⟨hHC, hDSH, hgap, hok, hw0, hz, hTpos, hc1ne, hc1, hUW, hNH, hG, hq⟩
  obtain ⟨l, hlB, hla, hlb⟩ := hAt hI _ _ _ _ h A.H A.σ w0 W.Wp W.z c1 _ W.π W.μW W.μN W.μG W.νS hSide

  have hS'0 := Formalism.MainNotions.BridgeCSB.muSHaar_of D τ w w' θ W hW
  have hae0 : ∀ᵐ y ∂W.νS, Matrix.of y ∈ UH (Hpk D.R.k D.R.rS) := by
    rw [ae_iff]; exact Formalism.MainNotions.BesselShellMomentBounds.quot_conc W.z W.μG _ W.νS hG hS'0 hq

  have hNt : Nontrivial W.Wp := by obtain ⟨g, -, hU⟩ := hc1; exact hU.1
  have hBnz : ∃ x ∈ smoothVecs (k := D.R.k) (r := D.R.rS) A.σ, A.B x ≠ 0 := by
    by_contra hc
    push_neg at hc
    have hz0 : l2SG W.νS A.Φ = 0 := by
      unfold l2SG
      refine (lintegral_congr_ae ?_).trans (lintegral_zero)
      filter_upwards [hae0] with y hy
      show (‖A.B (A.σ (Matrix.of y) A.v0)‖₊ : ℝ≥0∞) ^ 2 = 0
      rw [hc _ (Formalism.MainNotions.LowestKTypeMultiplicity.smooth_orbit hσ hv0s hy)]
      simp
    rw [hl2] at hz0
    have hm0 : 0 < A.cN * (Module.finrank ℂ W.Wp : ℝ) := mul_pos hcN (by exact_mod_cast Module.finrank_pos)
    exact (ENNReal.ofReal_pos.2 hm0).ne' hz0
  obtain ⟨v1', hv1', v2', hv2', hne0⟩ := hBP _ _ (epsSH D.R) lam' h A.H A.σ W.z (fun _ => c1) _ W.Wp W.π W.μW W.μN
    hok.1 hgap hok.2.1 hHC hDSH hz hTpos (fun _ => hc1ne) hc1 hUW hNH ⟨A.B, by rw [psiGen_const]; exact hB1, hBnz⟩
  have hw0ne : w0 ≠ 0 := by
    intro h0; obtain ⟨-, -, hn, -⟩ := hw0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  obtain ⟨mm, hmA, hmm⟩ := Formalism.L2.S.Pv.PeriodG.exponent_ok _ _ hok (epsSH D.R)
  obtain ⟨hI', hC1, hC2⟩ := Formalism.L2.S.Pv.PeriodG.periodContG_at (fun _ => c1) mm hHC hDSH hz hTpos hc1 hUW hNH hG hq
    hgap hmm hmA
  obtain ⟨x, hx, x₀, hx₀, hne⟩ := trans' hSI hHC hDSH hw0sm hw0ne hsmx hv1' hv2' hI' hC1 hC2 hne0
  unfold Formalism.L2.SG.BesselSplit.beOp Formalism.L2.SG.BesselSplit.beInt at hne
  rw [psiGen_const] at hne
  have hadm : Formalism.FourierDecayAlt.ThreeDimData.IsAdm A.σ w0 (A.σ x₀ w0) := Or.inl (Submodule.subset_span ⟨x₀, hx₀, rfl⟩)
  obtain ⟨-, heq⟩ := hla (A.σ x w0) (hsmx x hx) (A.σ x₀ w0) hadm
  have hlv : l (A.σ x₀ w0) ≠ 0 := by
    intro h0
    apply hne
    rw [heq, h0]
    ext y
    simp

  obtain ⟨d, hd, hSch⟩ := Formalism.MainNotions.DiscreteSeriesInnerProducts.schurH A.σ hDSH hG
  have hfd : ∀ u : A.H, u ≠ 0 → fdegH W.μG A.σ u = d :=
    fun u hu => Formalism.MainNotions.DiscreteSeriesInnerProducts.fdegH_eq hd (fun v w v' w' => (hSch v w v' w').2) hu
  have hl0 : l 0 = 0 := by
    have := hlB.2.1 0 0 (Formalism.MainNotions.LowestKTypeMultiplicity.smooth_zero)
    simpa using this
  have hlp : 0 < ‖l (A.σ x₀ w0)‖ ^ 2 := by positivity
  have hl2l : ∀ u, IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ u →
      l2SG W.νS (fun g => l (A.σ g u)) = ENNReal.ofReal (‖u‖ ^ 2 / d) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      unfold l2SG
      simp [hl0]
    · have e := hlb u hu hu0 _ hadm
      have e2 : ENNReal.ofReal (‖u‖ ^ 2 * ‖l (A.σ x₀ w0)‖ ^ 2 / fdegH W.μG A.σ u) =
          ENNReal.ofReal (‖l (A.σ x₀ w0)‖ ^ 2) * ENNReal.ofReal (‖u‖ ^ 2 / d) := by
        rw [hfd u hu0, ← ENNReal.ofReal_mul hlp.le]
        congr 1
        ring
      erw [e2] at e
      exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hlp).ne' ENNReal.ofReal_ne_top).1 e

  obtain ⟨α, β, hαβ, hrel⟩ := hJ _ _ (epsSH D.R) lam' h A.H A.σ W.z (fun _ => c1) _ W.Wp W.π hok.1 hgap hok.2.1 hHC hDSH hz hTpos
    (fun _ => hc1ne) hc1 A.B l (by rw [psiGenPI_const]; exact (Formalism.MainNotions.BridgeCS3d.isBesselMapSm_iff _ _ _ _ _).mp hB1)
    (by rw [psiGenPI_const]; exact hlB)
  have hα : α ≠ 0 := by
    intro h0
    rcases hαβ with h1 | h1
    · exact h1 h0
    · have e := hrel _ (hsmx x₀ hx₀)
      rw [h0, zero_smul, zero_add] at e
      exact hlv ((smul_eq_zero.1 e).resolve_left h1)
  have hBl : ∀ u, IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ u → A.B u = (-(β / α)) • l u := by
    intro u hu
    have e := hrel u hu
    have e2 : α • A.B u = -(β • l u) := eq_neg_of_add_eq_zero_left e
    calc A.B u = α⁻¹ • (α • A.B u) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
      _ = α⁻¹ • (-(β • l u)) := by rw [e2]
      _ = (-(β / α)) • l u := by rw [smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]

  have hS' := Formalism.MainNotions.BridgeCSB.muSHaar_of D τ w w' θ W hW
  have hae : ∀ᵐ y ∂W.νS, Matrix.of y ∈ UH (Hpk D.R.k D.R.rS) := by
    rw [ae_iff]; exact Formalism.MainNotions.BesselShellMomentBounds.quot_conc W.z W.μG _ W.νS hG hS' hq
  have hl2B : ∀ u, IsSmoothVec (k := D.R.k) (r := D.R.rS) A.σ u →
      l2SG W.νS (fun g => A.B (A.σ g u)) = ENNReal.ofReal (‖-(β / α)‖ ^ 2) * ENNReal.ofReal (‖u‖ ^ 2 / d) := by
    intro u hu
    rw [← hl2l u hu]
    unfold l2SG
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hBl _ (Formalism.MainNotions.LowestKTypeMultiplicity.smooth_orbit hσ hu hy), nnnorm_smul, ENNReal.coe_mul, mul_pow,
      Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq]
  have hΦ : l2SG W.νS A.Φ = l2SG W.νS (fun g => A.B (A.σ g A.v0)) := rfl
  rw [hΦ, hl2B v hv, hl2B A.v0 hv0s, ← Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq A.v0, ← Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq v,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring
end Formalism.L2.S.Pv.Mom.BM
