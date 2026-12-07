-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.iotaB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:11:39.584134+00:00
-- url     : https://prove2.me/submissions/3a63274f-3492-4824-a4bc-f3135dbc45e1

import Mathlib
import Definitions.hex_19.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIotaB
import Definitions.hex_c0.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIota
import Theorems.hex_c7.hex_75.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_isLattice_NgX
import Theorems.hex_c8.hex_5d.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_NgX_dec
import Theorems.hex_95.hex_ee.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_representative_admissible_one
import Theorems.hex_90.hex_42.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_fwd_typed
import Theorems.hex_60.hex_27.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_bwd_typed
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f1.hex_92.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_frame_csG
import Theorems.hex_7c.hex_5a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_Xsp_of_frame
import Theorems.hex_f2.hex_85.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_X_le_orth
import Theorems.hex_7c.hex_cb.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNP_baseChange_mem_localLattice
import Theorems.hex_4f.hex_ca.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNP_frame_cs
import Theorems.hex_a6.hex_18.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNP_memX
import Theorems.hex_20.hex_50.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNP_mem_of_bcP
import Theorems.hex_1d.hex_5b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNP_tf
import Theorems.hex_34.hex_69.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNP_unit_of_frame
import Theorems.hex_34.hex_6a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_Xle_tLoc
import Theorems.hex_1b.hex_65.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_l1
import Theorems.hex_fc.hex_e5.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_untyped_mem
import Theorems.hex_9c.hex_c2.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_hT_X_X
import Theorems.hex_c0.hex_aa.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_frame_cs
import Theorems.hex_2f.hex_6e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_genXi_holds
import Theorems.hex_52.hex_83.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_sgnP_mem
import Theorems.hex_3a.hex_e4.Thm_Formalism_L2_SG_Pf_LocalDenominators_hO
import Theorems.hex_b3.hex_f7.Thm_Formalism_L2_SG_Pf_ScalarFramePf_hT_X_X
import Theorems.hex_22.hex_48.Thm_Formalism_L2_SG_Pf_gmap_apply_mem
import Theorems.hex_82.hex_72.Thm_Formalism_L2_SG_Pf_orth_map_sat
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_ce.hex_04.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_locF__eq_e3f835c0bb49
import Theorems.hex_81.hex_fb.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locF__eq_b16dfa8f538c
import Theorems.hex_dd.hex_78.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_sgnP__mem_37a3554ab72a
import Theorems.hex_0e.hex_8b.Thm_PI_FRS_hT_X_X
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_59.hex_fb.Thm_PI_NRL_X_le_orth
import Theorems.hex_ff.hex_4e.Thm_PI_NRL_coe_cj
import Theorems.hex_39.hex_2d.Thm_PI_SRW_X_le_orth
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
attribute [local simp] PI.NRL.coe_cj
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open BwdCut BwdBetaCut BwdNP BetaI IotaBP
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
set_option maxHeartbeats 1000000
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution (hP : PinB Zd u u' F0 what₂) : IotaB Zd u u' F0 what₂ := by
  intro γ Z F'₂ φ φ' Λ₂ hB β₀ hiso hfr hW hO v hv hvf hvX hgm
  have hB0 := hB
  obtain ⟨hC, hZ, hS, hΛ₂, -, hT, hPD, -⟩ := hB
  obtain ⟨hΛ₂lat, hloc₂⟩ := hΛ₂
  obtain ⟨-, hT2, hφ⟩ := hS
  have hrow := hC.2.1.1 γ.lam γ.mem
  have hfix := hrow.2.1
  have hΛlat : Submodule.IsLattice D.host.E γ.lam := hfix.1
  have hXS1 : XLam γ.lam (lf D F0) = XS D F0 := hrow.2.2
  have hXSx : XLam γ.lam (repF γ) = XS D (repF γ).fl := hPD.2.2.2
  have hXS2' : XLam Λ₂ (liftF F'₂) = XS D (liftF F'₂).fl := hT.2.2.2.2

  have hpr1 : ∀ p, (locH Zd p).Prim (lattice₂ D Zd.M p γ.lam) (tLoc Zd p γ).f := fun p => (hT2 p).1.1.2.1.1
  have hpr2 : ∀ p, (locH Zd p).Prim (lattice₂ D Zd.M p Λ₂) (tLoc Zd p γ).f := fun p => (hloc₂ p).1.1.2.1.1
  have hpr2' : ∀ p, (locH Zd p).Prim (lattice₂ D Zd.M p Λ₂) (locF' Zd p F'₂) := fun p => (hloc₂ p).1.1.2.2.1.1
  have hadm1 := IotaBP.representative_admissible_one hC hZ
  have hpr1' : ∀ p, (locH Zd p).Prim (lattice₂ D Zd.M p γ.lam) (locF' Zd p (repF γ)) := fun p =>
    (genXi_holds Zd hC.2.1 γ (repF γ) p hadm1 hPD.1 (hT2 p).1).1.2.2.1.1
  have hu : ∀ p a, IsUnit (TermLoc.sgnP D p a * frFac Zd.δ p a) := fun p a =>
    unit_of_frame Zd p γ (hT2 p).1.1.2.1 a
  have hXS2 : XLam Λ₂ (lf D F0) = XS D F0 := by
    rw [← hXS1]
    ext x
    simp only [XLam, Submodule.mem_inf]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨memX Zd γ hpr2 hpr1 hΛlat hu h2 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨memX Zd γ hpr1 hpr2 hΛ₂lat hu h2 h1, h2⟩

  have hXmap : (Xsp (repF γ)).map (β₀ : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp (liftF F'₂) :=
    BwdBetaCut.Xsp_of_frame β₀ _ _ hfr
  have hvXX : ∀ y ∈ Xsp (liftF F'₂), v y ∈ Xsp (liftF F'₂) := fun y hy => by
    rw [← BwdBetaCut.Xsp_of_frame v (liftF F'₂) (liftF F'₂) hvf]; exact Submodule.mem_map_of_mem hy
  have hβ₀o : ∀ m ∈ orth (VS D) (Xsp (repF γ)), β₀ m ∈ orth (VS D) (Xsp (liftF F'₂)) := fun m hm => by
    rw [← hXmap, Formalism.L2.SG.Pf.orth_map_sat β₀ hiso]; exact Submodule.mem_map_of_mem hm
  have hβX : ∀ y ∈ Xsp (repF γ), (v * β₀) y ∈ Xsp (liftF F'₂) := fun y hy =>
    hvXX _ (by rw [← hXmap]; exact Submodule.mem_map_of_mem hy)
  have hβΛ : ∀ y ∈ γ.lam, (v * β₀) y ∈ Λ₂ := fun y hy => by
    rw [← hgm]; exact (gmap_apply_mem (v * β₀) γ.lam y).2 hy
  have hβo : ∀ m ∈ orth (VS D) (Xsp (repF γ)), (v * β₀) m ∈ orth (VS D) (Xsp (liftF F'₂)) := fun m hm => by
    have h1 := hβ₀o m hm
    have h2 := hvX _ h1
    have e : (v * β₀) m = (v (β₀ m) - β₀ m) + β₀ m := by show v (β₀ m) = _; abel
    rw [e]
    exact add_mem (BwdNA.X_le_orth (VS D) (Xsp (liftF F'₂)) (fun x hx y hy => NMoveP.hT_X_X F'₂.fl hx hy) h2) h1
  have hXo : Xsp (lf D F0) ≤ orth (VS D) (Xsp (lf D F0)) :=
    BwdNA.X_le_orth (VS D) (Xsp (lf D F0)) (fun x hx y hy => NMoveP.hT_X_X F0 hx hy)
  have hXo' : Xsp (repF γ) ≤ orth (VS D) (Xsp (repF γ)) :=
    BwdNA.X_le_orth (VS D) (Xsp (repF γ)) (fun x hx y hy => NMoveP.hT_X_X (repF γ).fl hx hy)

  have hA1 : ∀ p, ∀ w ∈ lattice₂ D Zd.M p γ.lam, w ∈ (locH Zd p).X (tLoc Zd p γ).f →
      w ∈ lattice₂ D Zd.M p (XLam γ.lam (lf D F0)) := fun p w hw hwX =>
    l1 Zd p (lf D F0) _ (TermLoc.sgnP D p) (sgnP_mem p) (fun i => by rw [tf, frame_cs]) (hpr1 p) hXS1 hw hwX
  have hA2 : ∀ p, ∀ w ∈ lattice₂ D Zd.M p Λ₂, w ∈ (locH Zd p).X (tLoc Zd p γ).f →
      w ∈ lattice₂ D Zd.M p (XLam Λ₂ (lf D F0)) := fun p w hw hwX =>
    l1 Zd p (lf D F0) _ (TermLoc.sgnP D p) (sgnP_mem p) (fun i => by rw [tf, frame_cs]) (hpr2 p) hXS2 hw hwX
  have hB1 : ∀ p, ∀ w ∈ lattice₂ D Zd.M p γ.lam, w ∈ (locH Zd p).X (tLoc Zd p γ).f' →
      w ∈ lattice₂ D Zd.M p (XLam γ.lam (repF γ)) := fun p w hw hwX =>
    l1 Zd p (repF γ) _ (sgnP' D p) (sgnP'_mem p) (fun i => by rw [BetaI.locF'_eq, frame_csG]; rfl) (hpr1' p) hXSx hw
      (Xle_tLoc Zd p γ hwX)
  have hB2 : ∀ p, ∀ w ∈ lattice₂ D Zd.M p Λ₂, w ∈ (locH Zd p).X (locF' Zd p F'₂) →
      w ∈ lattice₂ D Zd.M p (XLam Λ₂ (liftF F'₂)) := fun p w hw hwX =>
    l1 Zd p (liftF F'₂) _ (sgnP' D p) (sgnP'_mem p) (fun i => by rw [BetaI.locF'_eq, frame_csG]; rfl) (hpr2' p) hXS2'
      hw hwX
  intro x' hx' l hl l₂ hl₂ hll₂
  have hx'Λ := (Submodule.mem_inf.1 hx').1
  have hx'o : x' ∈ orth (VS D) (Xsp (repF γ)) := (Submodule.mem_inf.1 hx').2
  have hlΛ := (Submodule.mem_inf.1 hl).1
  have hlo : l ∈ orth (VS D) (Xsp (lf D F0)) := (Submodule.mem_inf.1 hl).2
  have hl₂Λ := (Submodule.mem_inf.1 hl₂).1
  have hl₂o : l₂ ∈ orth (VS D) (Xsp (lf D F0)) := (Submodule.mem_inf.1 hl₂).2
  have hβd : ∀ m ∈ orth (VS D) (Xsp (repF γ)), β₀ m - (v * β₀) m ∈ Xsp (liftF F'₂) := fun m hm => by
    have h := hvX _ (hβ₀o _ hm)
    have e : β₀ m - (v * β₀) m = -(v (β₀ m) - β₀ m) := by show _ - v _ = _; abel
    rw [e]; exact neg_mem h
  have hXo₂ : Xsp (liftF F'₂) ≤ orth (VS D) (Xsp (liftF F'₂)) :=
    BwdNA.X_le_orth (VS D) (Xsp (liftF F'₂)) (fun x hx y hy => NMoveP.hT_X_X F'₂.fl hx hy)
  have hRp : ∀ p (g : Loc.SplitG (Zd.M p).L), (Zd.M p).split = some g →
      Prod.map (φ' p) (LinearEquiv.refl (D.s.atP p).Ep ((locH Zd p).Wb (tLoc Zd p γ).f)) ''
        (locH Zd p).iotaGraph g (tLoc Zd p γ) = (locH Zd p).iotaGraph g (IotaBP.t2 Zd p γ F'₂ Λ₂) := fun p g hsp => by
    have := (hloc₂ p).2.2.2.2.2 g hsp
    rw [hφ p] at this
    exact this
  constructor
  · intro hmem
    obtain ⟨μ, hμ, ξ, hξ, ξ', hξ', heq⟩ := NgX_dec hmem
    refine mem_of_bcP Zd (IotaBP.isLattice_NgX hΛ₂lat _ _) fun p => ?_
    rcases hsp : (Zd.M p).split with _ | g
    · exact untyped_mem Zd p hsp _ _ (BwdNP.baseChange_mem_localLattice Zd (sub_mem hl₂Λ (hβΛ _ hx'Λ)) p)
    · exact IotaBP.fwd_typed Zd p g hsp γ F'₂ Λ₂ (φ' p) (hRp p g hsp) β₀ (v * β₀)
        (hP γ Z F'₂ φ φ' Λ₂ hB0 β₀ hiso hfr hW hO p) hβ₀o hβo hβd hβX hβΛ (hu p) hXo hXo' (hA2 p) (hB2 p)
        hx'Λ hx'o hlΛ hlo hl₂Λ hl₂o hll₂ hμ hξ hξ' heq
  · intro hmem
    obtain ⟨μ, hμ, ξ, hξ, ξ', hξ', heq⟩ := NgX_dec hmem
    refine mem_of_bcP Zd (IotaBP.isLattice_NgX hΛlat _ _) fun p => ?_
    rcases hsp : (Zd.M p).split with _ | g
    · exact untyped_mem Zd p hsp _ _ (BwdNP.baseChange_mem_localLattice Zd (sub_mem hlΛ hx'Λ) p)
    · exact IotaBP.bwd_typed Zd p g hsp γ F'₂ Λ₂ (φ' p) (hRp p g hsp) β₀ (v * β₀)
        (hP γ Z F'₂ φ φ' Λ₂ hB0 β₀ hiso hfr hW hO p) hβ₀o hβo hβd hβΛ (hu p) hXo hXo₂ (hA1 p) (hB1 p)
        hx'Λ hx'o hlΛ hlo hl₂Λ hl₂o hll₂ hμ hξ hξ' heq
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
