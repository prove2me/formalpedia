-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocF.exists_const_l2SG_transport_eq_mul_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:22.091571+00:00
-- url     : https://prove2.me/submissions/62a28d24-2356-4d02-8531-6dadd5844532

import Mathlib
import Definitions.hex_c1.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorCR
import Definitions.hex_d5.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalL2AllOfDictionary
import Theorems.hex_d2.hex_f2.Thm_Formalism_L2_SG_Pf_LocF_weil_bruhat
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
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_23.hex_d9.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_uh_mul
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_2e.hex_86.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uh_inv
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_bc.hex_50.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_uh_mul
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8c.hex_1d.Thm_Formalism_L2_SG_Pf_Choice_qiHqi
import Theorems.hex_ae.hex_05.Thm_Formalism_L2_SG_Pf_LocF_cond_tr
import Theorems.hex_b7.hex_70.Thm_Formalism_L2_SG_Pf_LocF_wTg_eq
import Theorems.hex_f4.hex_18.Thm_Formalism_L2_SG_Pf_WFL_cM_measEmb
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_53.hex_6d.Thm_P2M_Formalism_L2_SG_WuDecayPf_uMat_mul__3b8edb87d747
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_9a.hex_39.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_inv
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
import Theorems.hex_e6.hex_46.Thm_PI_ScPiBuildW_Rv_locFrame_e
import Theorems.hex_1a.hex_0b.Thm_PI_ScPiBuildW_Rv_locFrame_f
import Theorems.hex_ce.hex_54.Thm_PI_ScPiBuildW_Rv_locFrame_w
import Theorems.hex_62.hex_93.Thm_PI_ScPiBuildW_Rv_locFrame_z
import Theorems.hex_68.hex_bd.Thm_PI_UnitaryGroupMassFormula_MeasWCore_Memb_mapV_apply
import Theorems.hex_9b.hex_06.Thm_PI_WBL_Cv_uh_inv
import Theorems.hex_d4.hex_f9.Thm_PI_WBL_Cv_uh_mul
import Theorems.hex_17.hex_4a.Thm_QPK_haar_measure_uniqueness
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_2c.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_key
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_65.hex_eb.Thm_WlocSk_HM_lmul_meas
import Theorems.hex_19.hex_99.Thm_WlocSk_HM_mulP_meas
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
import Theorems.hex_a8.hex_8c.Thm_WlocSk_UnitaryGroupBasics_isUnit_of_uh
import Theorems.hex_f6.hex_b7.Thm_WlocSk_UnitaryGroupBasics_uh_inv
import Theorems.hex_30.hex_2e.Thm_WlocSk_UnitaryGroupBasics_uh_mul
import Theorems.hex_33.hex_81.Thm_WlocSk_UnitaryRepLocal_uh_inv
import Theorems.hex_2e.hex_3e.Thm_WlocSk_UnitaryRepLocal_uh_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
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
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_e
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_f
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_w
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_z
attribute [local simp] PI.UnitaryGroupMassFormula.MeasWCore.Memb.mapV_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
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
attribute [local simp] WlocSk.NB.mk_ee
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_ss
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_ww



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocF
open Classical Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.LocF
theorem _root_.solution {n : ℕ} (hn : n = 2 * r + k + 1) (ε : Fin n → Bool) {Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ}
    {Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} (h1 : Qi * Q = 1) (h2 : Q * Qi = 1)
    (hg : Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.QuantumDeterminants.Hpk k r) {z : Fin (2 * r + k + 1) → ℂ}
    (K : Set (Formalism.REAL.UJ ε)) (hKc : IsClosed K) (hKg : QPK.IsGrp K)
    (hd : ∀ γ : Formalism.REAL.UJ ε, Formalism.L2.SG.RealObj.trG Q Qi γ ∈ Formalism.QuantumDeterminants.Sset k r z ↔ γ ∈ K)
    (hSsub : Formalism.QuantumDeterminants.Sset k r z ⊆ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r))
    {μSB νB : Measure (Formalism.QuantumDeterminants.Mt k r)} (hSB : IsHaarOn (Formalism.QuantumDeterminants.Sset k r z) μSB)
    (hQB : IsQuotMeas ((Formalism.REAL.muG ε).map (fun γ => Matrix.of.symm (Formalism.L2.SG.RealObj.trG Q Qi γ))) μSB νB)
    {μS νl : Measure (Formalism.REAL.UJ ε)} (hS : QPK.InvOn μS K)
    (hWl : ∀ F : Formalism.REAL.UJ ε → ℝ≥0∞, Measurable F →
      ∫⁻ x, F x ∂(Formalism.REAL.muG ε) = ∫⁻ x, ∫⁻ s, F (s * x) ∂μS ∂νl)
    {β : Formalism.REAL.UJ ε → ℝ≥0∞} (hβm : Measurable β) (hβ1 : ∀ x, ∫⁻ s, β (s * x) ∂μS = 1)
    {V : Type} [NormedAddCommGroup V] (f : Formalism.REAL.UJ ε → V) (hf : Continuous f)
    (hfK : ∀ s ∈ K, ∀ x, ‖f (s * x)‖ = ‖f x‖) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ l2SG νB (wTg Q Qi f) = c * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂νl := by
  subst hn
  have hmapG : (fun γ : Formalism.REAL.UJ ε => Matrix.of.symm (Formalism.L2.SG.RealObj.trG Q Qi γ)) = cM Qi Q := rfl
  rw [hmapG] at hQB
  set e : Formalism.REAL.UJ ε → Formalism.QuantumDeterminants.Mt k r := cM Qi Q with he_def
  have he : MeasurableEmbedding e := cM_measEmb (ε := ε) (A := Qi) (B := Q) (A' := Q) (B' := Qi) h2 h2
  have hqi := qiHqi ε h2 hg

  have emul : ∀ a b : Formalism.REAL.UJ ε, (Matrix.of (e (a * b)) : Matrix _ _ ℂ) =
      (Matrix.of (e a) : Matrix _ _ ℂ) * Matrix.of (e b) := by
    intro a b
    show Qi * uMat (a * b) * Q = (Qi * uMat a * Q) * (Qi * uMat b * Q)
    rw [Formalism.L2.SG.WuDecayPf.uMat_mul']
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (Qi * uMat a) Q Qi, h2, Matrix.mul_one]
  have eUH : ∀ x : Formalism.REAL.UJ ε, (Matrix.of (e x) : Matrix _ _ ℂ) ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) := by
    intro x
    show (Qi * uMat x * Q)ᴴ * Formalism.QuantumDeterminants.Hpk k r * (Qi * uMat x * Q) = Formalism.QuantumDeterminants.Hpk k r
    have hx : (uMat x)ᴴ * Formalism.REAL.Jm ε * uMat x = Formalism.REAL.Jm ε := x.2
    calc (Qi * uMat x * Q)ᴴ * Formalism.QuantumDeterminants.Hpk k r * (Qi * uMat x * Q)
        = Qᴴ * ((uMat x)ᴴ * (Qiᴴ * Formalism.QuantumDeterminants.Hpk k r * Qi) * uMat x) * Q := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Formalism.QuantumDeterminants.Hpk k r := by rw [hqi, hx, hg]
  have hrange : ∀ y : Formalism.QuantumDeterminants.Mt k r, y ∈ Set.range e ↔ (Matrix.of y : Matrix _ _ ℂ) ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) := by
    intro y
    constructor
    · rintro ⟨x, rfl⟩; exact eUH x
    · intro hy
      refine ⟨toUJn (Q * Matrix.of y * Qi) (cond_tr h2 hg hy), ?_⟩
      show Qi * (Q * Matrix.of y * Qi) * Q = y
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]; rfl
  have hlm : ∀ a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ,
      Measurable (Formalism.QuantumDeterminants.lmulM (k := k) (r := r) a) := fun a => WlocSk.HM.lmul_meas a
  have hmulP : Measurable (WlocSk.mulP (k := k) (r := r)) := WlocSk.HM.mulP_meas
  haveI := hSB.1

  have lint_range : ∀ (ν : Measure (Formalism.QuantumDeterminants.Mt k r)) (g : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞), Measurable g →
      (∀ y, y ∉ Set.range e → g y = 0) → ∫⁻ y, g y ∂ν = ∫⁻ x, g (e x) ∂(ν.comap e) := by
    intro ν g hg hg0
    have h3 : g = (Set.range e).indicator g := by
      funext y
      by_cases hy : y ∈ Set.range e
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hg0 y hy]
    rw [h3, lintegral_indicator he.measurableSet_range, ← he.map_comap, he.lintegral_map]
    refine lintegral_congr fun x => ?_
    rw [Set.indicator_of_mem (Set.mem_range_self x)]
  set μSU := μSB.comap e with hμSU
  set νU := νB.comap e with hνU
  have hmapS : μSU.map e = μSB := by
    rw [hμSU, he.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    have h0 : μSB {x | (Matrix.of x : Matrix _ _ ℂ) ∉ Formalism.QuantumDeterminants.Sset k r z} = 0 := hSB.2.2.1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
    rw [hrange]
    simp only [Set.mem_setOf_eq, not_not] at hy
    exact hSsub hy
  have hInvU : QPK.InvOn μSU K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · haveI := hSB.1
      exact SigmaFinite.of_map μSU he.measurable.aemeasurable (by rw [hmapS]; infer_instance)
    · intro h0; apply hSB.2.1; rw [← hmapS, h0, Measure.map_zero]
    · rw [hμSU, he.comap_apply]
      refine measure_mono_null ?_ hSB.2.2.1
      rintro _ ⟨x, hx, rfl⟩
      intro hxS
      exact hx ((hd x).1 hxS)
    · intro s hs
      have key : (μSU.map (fun x => s * x)).map e = μSU.map e := by
        rw [Measure.map_map he.measurable (measurable_const_mul s)]
        have hc : e ∘ (fun x => s * x) = Formalism.QuantumDeterminants.lmulM (Matrix.of (e s)) ∘ e := by
          funext x
          simp only [Function.comp_apply, Formalism.QuantumDeterminants.lmulM]
          exact emul s x
        have hsS : (Matrix.of (e s) : Matrix _ _ ℂ) ∈ Formalism.QuantumDeterminants.Sset k r z := (hd s).2 hs
        rw [hc, ← Measure.map_map (hlm _) he.measurable, hmapS, hSB.2.2.2 _ hsS]
      have := congrArg (Measure.comap e) key
      rwa [he.comap_map, he.comap_map] at this

  have hWU : ∀ F : Formalism.REAL.UJ ε → ℝ≥0∞, Measurable F →
      ∫⁻ x, F x ∂(Formalism.REAL.muG ε) = ∫⁻ x, ∫⁻ s, F (s * x) ∂μSU ∂νU := by
    intro F hF
    set Ft := Function.extend e F 0 with hFtdef
    have hFt : Measurable Ft := he.measurable_extend hF measurable_const
    have hFte : ∀ x, Ft (e x) = F x := fun x => he.injective.extend_apply F 0 x
    have hFt0 : ∀ y, y ∉ Set.range e → Ft y = 0 := fun y hy => by
      rw [hFtdef, Function.extend_apply' F (0 : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞) y (by simpa using hy)]; rfl
    have e1 : ∫⁻ x, F x ∂(Formalism.REAL.muG ε) = ∫⁻ y, Ft y ∂((Formalism.REAL.muG ε).map e) := by
      rw [he.lintegral_map]; simp only [hFte]
    rw [e1, hQB Ft hFt]
    set I : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞ := fun y => ∫⁻ s, Ft (fun i j => (Matrix.of s * Matrix.of y) i j) ∂μSB with hIdef
    have hIm : Measurable I := by
      show Measurable fun y => ∫⁻ s, (fun p : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r => Ft (WlocSk.mulP p)) (s, y) ∂μSB
      exact Measurable.lintegral_prod_left' (hFt.comp hmulP)
    have hI0 : ∀ y, y ∉ Set.range e → I y = 0 := by
      intro y hy
      apply (lintegral_eq_zero_iff' ((hFt.comp hmulP).comp (measurable_id.prodMk measurable_const)).aemeasurable).2
      have h0 : μSB {x | (Matrix.of x : Matrix _ _ ℂ) ∉ Formalism.QuantumDeterminants.Sset k r z} = 0 := hSB.2.2.1
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs
      simp only [Set.mem_setOf_eq, not_not] at hs
      apply hFt0
      intro hmem
      apply hy
      rw [hrange] at hmem ⊢
      have hsU := hSsub hs
      have hu := WlocSk.HM.isUnit_of_uh hsU
      have : (Matrix.of y : Matrix _ _ ℂ) = (Matrix.of s)⁻¹ * ((Matrix.of s) * Matrix.of y) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      rw [this]
      exact WlocSk.HM.uh_mul (WlocSk.HM.uh_inv hsU) hmem
    have hIe : ∀ x, I (e x) = ∫⁻ s, F (s * x) ∂μSU := by
      intro x
      rw [hIdef]
      simp only []
      rw [← hmapS, he.lintegral_map]
      · refine lintegral_congr fun s => ?_
        have : (fun i j => ((Matrix.of (e s) : Matrix _ _ ℂ) * Matrix.of (e x)) i j) = e (s * x) := by
          rw [← emul]; rfl
        rw [this, hFte]
    rw [lint_range νB I hIm hI0]
    simp only [hIe]
    rfl
  obtain ⟨c, hc0, hct, hμ⟩ := QPK.haar_measure_uniqueness (Formalism.REAL.UJ ε) K hKc hKg μSU μS hInvU hS
  have hWc : ∀ F : Formalism.REAL.UJ ε → ℝ≥0∞, Measurable F →
      ∫⁻ x, F x ∂(Formalism.REAL.muG ε) = ∫⁻ x, ∫⁻ s, F (s * x) ∂μS ∂(c • νU) := by
    intro F hF
    rw [hWU F hF, hμ, lintegral_smul_measure]
    simp only [lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_const_mul' _ _ hct]
  set F0 : Formalism.REAL.UJ ε → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ 2 with hF0
  have hF0m : Measurable F0 := hf.enorm.measurable.pow_const 2
  have hF0K : ∀ s ∈ K, ∀ x, F0 (s * x) = F0 x := by
    intro s hs x
    simp only [hF0]
    rw [← enorm_norm (f (s * x)), hfK s hs x, enorm_norm]
  have h_l := weil_bruhat K hS.2.2.1 hWl hβm hβ1 F0 hF0m hF0K
  have h_u := weil_bruhat K hS.2.2.1 hWc hβm hβ1 F0 hF0m hF0K
  rw [← h_l, lintegral_smul_measure, smul_eq_mul] at h_u

  have hwT : ∀ y : Formalism.QuantumDeterminants.Mt k r, ((‖wTg Q Qi f (Matrix.of y)‖₊ : ℝ≥0∞)) ^ 2 = Function.extend e F0 0 y := by
    intro y
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hy
      rw [he.injective.extend_apply F0 0 x]
      have : wTg Q Qi f (Matrix.of (e x)) = f x := by
        refine wTg_eq f x ?_
        show uMat x = Q * (Qi * uMat x * Q) * Qi
        simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
        rw [Matrix.mul_assoc, h2, Matrix.mul_one]
      rw [this]; rfl
    · rw [Function.extend_apply' F0 (0 : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞) y (by simpa using hy)]
      have : wTg Q Qi f (Matrix.of y) = 0 := by
        unfold wTg
        rw [dif_neg]
        rintro ⟨γ, hγ⟩
        apply hy
        refine ⟨γ, ?_⟩
        show Qi * uMat γ * Q = y
        rw [hγ]
        simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
        rw [Matrix.mul_assoc, h1, Matrix.mul_one]; rfl
      rw [this]; simp
  refine ⟨c⁻¹, ENNReal.inv_ne_zero.2 hct, ENNReal.inv_ne_top.2 hc0, ?_⟩
  unfold l2SG
  simp only [hwT]
  have hz0 : ∀ y, y ∉ Set.range e → Function.extend e F0 (0 : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞) y = 0 := fun y hy => by
    rw [Function.extend_apply' F0 (0 : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞) y (by simpa using hy)]; rfl
  rw [lint_range νB (Function.extend e F0 (0 : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞)) (he.measurable_extend hF0m measurable_const) hz0]
  have hext : ∀ x, Function.extend e F0 (0 : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞) (e x) = F0 x :=
    fun x => he.injective.extend_apply F0 0 x
  simp only [hext]
  show ∫⁻ x, F0 x ∂νU = c⁻¹ * ∫⁻ x, F0 x ∂νl
  rw [← h_u, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
end Formalism.L2.SG.Pf.LocF
