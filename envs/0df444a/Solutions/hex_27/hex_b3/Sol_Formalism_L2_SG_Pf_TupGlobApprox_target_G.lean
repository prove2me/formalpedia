-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupGlobApprox.target_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:47:05.910487+00:00
-- url     : https://prove2.me/submissions/f79ca4e7-cc6f-4ec7-b450-ef826fd8436f

import Definitions.hex_87.hex_a6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsLoOfIntLow
import Definitions.hex_4a.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_P2MemZ2OfMemZ2
import Theorems.hex_e7.hex_cc.Thm_Formalism_L2_SG_Pf_TupGlobApprox_split_R
import Theorems.hex_d0.hex_2d.Thm_Formalism_L2_SG_Pf_TupGlobApprox_firstProj_mem_integers
import Theorems.hex_3d.hex_2f.Thm_Formalism_L2_SG_Pf_TupGlobApprox_p2_mem_Z2_of_mem_Z2
import Theorems.hex_ae.hex_f3.Thm_Formalism_L2_SG_Pf_TupGlobApprox_map_stab
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_69.hex_34.Thm_Formalism_L2_SG_Pf_AtPt_cf_cfi
import Theorems.hex_25.hex_54.Thm_Formalism_L2_SG_Pf_AtPt_fst_proj_algebraMap
import Theorems.hex_ee.hex_5a.Thm_Formalism_L2_SG_Pf_AtPt_fst_proj_symm
import Theorems.hex_10.hex_57.Thm_Formalism_L2_SG_Pf_AtPt_isLo_map
import Theorems.hex_c7.hex_66.Thm_Formalism_L2_SG_Pf_AtPt_isLo_mul
import Theorems.hex_b7.hex_28.Thm_Formalism_L2_SG_Pf_AtPt_isUp_map
import Theorems.hex_9b.hex_bf.Thm_Formalism_L2_SG_Pf_AtPt_isUp_mul
import Theorems.hex_3a.hex_90.Thm_Formalism_L2_SG_Pf_AtPt_sg_map
import Theorems.hex_ad.hex_e3.Thm_Formalism_L2_SG_Pf_AtPt_snd_proj_algebraMap
import Theorems.hex_20.hex_14.Thm_Formalism_L2_SG_Pf_AtPt_snd_proj_symm
import Theorems.hex_a7.hex_4b.Thm_Formalism_L2_SG_Pf_PCount_intLow_mul
import Theorems.hex_6d.hex_9d.Thm_Formalism_L2_SG_Pf_PCount_intUp_mul
import Theorems.hex_0c.hex_56.Thm_Formalism_L2_SG_Pf_ProdEApprox_bounded_Fp
import Theorems.hex_e0.hex_6c.Thm_Formalism_L2_SG_Pf_TupGlobApprox_bnd_mats
import Theorems.hex_b7.hex_ad.Thm_Formalism_L2_SG_Pf_TupGlobApprox_comp_main
import Theorems.hex_d4.hex_1c.Thm_Formalism_L2_SG_Pf_TupGlobApprox_comp_target
import Theorems.hex_0c.hex_40.Thm_Formalism_L2_SG_Pf_TupGlobApprox_corr_move
import Theorems.hex_98.hex_a0.Thm_Formalism_L2_SG_Pf_TupGlobApprox_diag_one
import Theorems.hex_4f.hex_11.Thm_Formalism_L2_SG_Pf_TupGlobApprox_ent_free
import Theorems.hex_2e.hex_80.Thm_Formalism_L2_SG_Pf_TupGlobApprox_ent_theta
import Theorems.hex_94.hex_7a.Thm_Formalism_L2_SG_Pf_TupGlobApprox_glob_stab
import Theorems.hex_ee.hex_56.Thm_Formalism_L2_SG_Pf_TupGlobApprox_isLo_of_intLow
import Theorems.hex_4c.hex_9e.Thm_Formalism_L2_SG_Pf_TupGlobApprox_isUp_of_intUp
import Theorems.hex_1b.hex_49.Thm_Formalism_L2_SG_Pf_TupGlobApprox_key_stab
import Theorems.hex_71.hex_13.Thm_Formalism_L2_SG_Pf_TupGlobApprox_leftLocal_firstProj
import Theorems.hex_d2.hex_d8.Thm_Formalism_L2_SG_Pf_TupGlobApprox_locL_lo
import Theorems.hex_69.hex_4a.Thm_Formalism_L2_SG_Pf_TupGlobApprox_locR_up
import Theorems.hex_47.hex_a9.Thm_Formalism_L2_SG_Pf_TupGlobApprox_mem_R_of
import Theorems.hex_b3.hex_e8.Thm_Formalism_L2_SG_Pf_TupGlobApprox_rightLocal_secondProj
import Theorems.hex_23.hex_88.Thm_Formalism_L2_SG_Pf_TupGlobApprox_sign_transpose_twisted
import Theorems.hex_0f.hex_96.Thm_Formalism_L2_SG_Pf_TupGlobApprox_theta_lo
import Theorems.hex_e5.hex_fe.Thm_Formalism_L2_SG_Pf_TupGlobApprox_theta_move
import Theorems.hex_3e.hex_3d.Thm_Formalism_L2_SG_Pf_TupGlobApprox_theta_mul
import Theorems.hex_06.hex_b8.Thm_Formalism_L2_SG_Pf_TupGlobApprox_theta_stab
import Theorems.hex_4c.hex_ed.Thm_Formalism_L2_SG_Pf_TupGlobApprox_theta_sub_one
import Theorems.hex_fd.hex_d0.Thm_Formalism_L2_SG_Pf_TupGlobApprox_theta_theta
import Theorems.hex_29.hex_92.Thm_Formalism_L2_SG_Pf_TupGlobApprox_theta_up
import Theorems.hex_b1.hex_39.Thm_Formalism_L2_SG_Pf_ZsVolGrp_intLow_inv
import Theorems.hex_83.hex_28.Thm_Formalism_L2_SG_Pf_ZsVolGrp_intLow_mul
import Theorems.hex_88.hex_81.Thm_Formalism_L2_SG_Pf_ZsVolGrp_intUp_inv
import Theorems.hex_26.hex_3e.Thm_Formalism_L2_SG_Pf_ZsVolGrp_intUp_mul
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6d.hex_b5.Thm_GlobalTheory_LowerIntegralMul_intLow_mul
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
import Theorems.hex_0a.hex_09.Thm_P2M_Formalism_L2_SG_Pf_PCount_zz1__634f5047cfc8
import Theorems.hex_1c.hex_15.Thm_P2M_Formalism_L2_SG_Pf_PCount_zz2__df25d8625e6f
import Theorems.hex_f0.hex_0d.Thm_P2M_Formalism_L2_SG_Pf_TupGlobApprox_hcv__of_c989a190862c
import Theorems.hex_38.hex_b9.Thm_P2M_Formalism_L2_SG_Pf_TupGlobApprox_ptMat_mono__53cec7204af5
import Theorems.hex_45.hex_58.Thm_P2M_Formalism_L2_SG_Pf_f__f__7b5b3b4a69a3
import Theorems.hex_25.hex_9f.Thm_P2M_Formalism_L2_SG_Pf_pv_ne__b6c2a3989f77
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount ValuativeRel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.TupGlob
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
set_option maxHeartbeats 1000000
namespace Formalism.L2.SG.Pf.TupGlobApprox
theorem _root_.solution (u u' : D.what₂.Word) (p : PlF D) {g : Loc.SplitG (Zd.M p).L} (hM : (Zd.M p).split = some g)
    (w : Point D.host.E (D.R.rS + 1)) {Z₁ L₁ U₁ A₀ B₀ : PairVal.MatR D} (hL₁ : IsLo L₁) (hU₁ : IsUp U₁)
    (hZ : Z₁ * Sg D.host.E D.R.rS = L₁ * ptMat w * U₁) (hA₀ : IsLo A₀) (hB₀ : IsUp B₀) {l ρ : MatP D p}
    (hl : TieN.IntLow (Zd.M p) l) (hρ : TieN.IntUp (Zd.M p) ρ)
    (h : locL Zd p A₀ B₀ * (CntLocal.ZZP (M := Zd.M) Zd.δ u u' p Z₁ * LsDatumB.sgnP p) * locR Zd p A₀ B₀ =
      l * (CntLocal.ZZP (M := Zd.M) Zd.δ u u' p Z₁ * LsDatumB.sgnP p) * ρ) :
    LocTarget Zd p w L₁ U₁ A₀ B₀ := by
  have hAg := (Zd.agree p).2.2.2.2.2
  rcases hR : (D.s.atP p).split with _ | sg <;> simp only [hM, hR] at hAg
  obtain ⟨hge, hgq⟩ := hAg
  have hσ : ∀ a, fσ w (fσ w a) = a := fσ_fσ w
  have hν : ∀ a : Fin (D.R.rS + 1), pv w.1 a ≠ 0 := fun a => pv_ne' w a
  have hq0 : (sg.q : (D.s.atP p).Fp) ≠ 0 := by
    have := sg.q_irr.ne_zero
    exact_mod_cast this
  have hqO : (sg.q : (D.s.atP p).Fp) ∈ 𝒪[(D.s.atP p).Fp] := sg.q.2
  have hcv := cf_cfi Zd p
  obtain ⟨hli, -, hll'⟩ := ZsVolGrp.intLow_inv (Zd.M p) hl
  obtain ⟨hρi, -, hρρ⟩ := ZsVolGrp.intUp_inv (Zd.M p) hρ
  have hkL : IsLo (l⁻¹ * locL Zd p A₀ B₀) := isLo_mul (isLo_of_intLow Zd hli) (locL_lo Zd p hA₀ hB₀)
  have hkR : IsUp (locR Zd p A₀ B₀ * ρ⁻¹) := isUp_mul (locR_up Zd p hA₀ hB₀) (isUp_of_intUp Zd hρi)
  have hk := key_stab Zd p hl hρ h
  have hY1 : (CntLocal.ZZP (M := Zd.M) Zd.δ u u' p Z₁ * LsDatumB.sgnP p).map (p1 sg.e) =
      (sg.q : (D.s.atP p).Fp)⁻¹ • (Matrix.diagonal (cf Zd p) *
        (L₁ * mono (fσ w) (fun a => pv w.1 a) * U₁).map ((p1 sg.e).comp (D.s.atP p).ιE) *
          Matrix.diagonal (cf Zd p)) -
      (-(((D.mem u).A.T : ℕ) : (D.s.atP p).Fp) / (sg.q : (D.s.atP p).Fp)) • Ecorner D.R.rS := by
    rw [zz1' Zd p sg hR g hM hge hgq u u' Z₁, hZ, ptMat_mono']
  have hY2 : Sg (D.s.atP p).Fp D.R.rS * ((CntLocal.ZZP (M := Zd.M) Zd.δ u u' p Z₁ * LsDatumB.sgnP p).map
        (p2 sg.e)).transpose * Sg (D.s.atP p).Fp D.R.rS =
      (-(sg.q : (D.s.atP p).Fp)⁻¹) • (Matrix.diagonal (cf Zd p) *
        (L₁ * mono (fσ w) (fun a => pv w.1 a) * U₁).map ((p2 sg.e).comp (D.s.atP p).ιE) *
          Matrix.diagonal (cf Zd p)) -
      ((((D.mem u').A.T : ℕ) : (D.s.atP p).Fp) / (sg.q : (D.s.atP p).Fp)) • Ecorner D.R.rS := by
    rw [zz2' Zd p sg hR g hM hge hgq u u' Z₁, sign_transpose_twisted, ← sg_map ((p2 sg.e).comp (D.s.atP p).ιE), ← Matrix.map_mul, hZ,
      ptMat_mono']
  have hs1 : IsUnit ((sg.q : (D.s.atP p).Fp)⁻¹) := IsUnit.mk0 _ (inv_ne_zero hq0)
  have hs2 : IsUnit (-(sg.q : (D.s.atP p).Fp)⁻¹) := IsUnit.mk0 _ (neg_ne_zero.2 (inv_ne_zero hq0))
  have hk1 := map_stab (p1 sg.e) hk
  rw [hY1] at hk1
  have hk2 := theta_stab (map_stab (p2 sg.e) hk)
  rw [hY2] at hk2
  obtain ⟨hT1lo, hT1pat, -⟩ := comp_target ((p1 sg.e).comp (D.s.atP p).ιE) hcv hL₁ hU₁ hσ hν hs1
    (isLo_map _ hkL) (isUp_map _ hkR) hk1
  obtain ⟨hT2lo, hT2pat, -⟩ := comp_target ((p2 sg.e).comp (D.s.atP p).ιE) hcv hL₁ hU₁ hσ hν hs2
    (theta_lo (isUp_map _ hkR)) (theta_up (isLo_map _ hkL)) hk2
  obtain ⟨t, ht0, htO, hb⟩ := bnd_mats (K := (D.s.atP p).Fp) 𝒪[(D.s.atP p).Fp] (fun s hs => by simpa using hs)
    (fun x => by
      obtain ⟨s, h0, hO, hx⟩ := bounded_Fp (L := D.s.atP p) x
      exact ⟨s, h0, hO, by simpa using hx⟩)
    ![cP ((p1 sg.e).comp (D.s.atP p).ιE) (cf Zd p) L₁, cP' ((p1 sg.e).comp (D.s.atP p).ιE) (cfi Zd p) L₁,
      cQ ((p1 sg.e).comp (D.s.atP p).ιE) (cf Zd p) U₁, cQ' ((p1 sg.e).comp (D.s.atP p).ιE) (cfi Zd p) U₁,
      Matrix.of fun i _ => ((p1 sg.e).comp (D.s.atP p).ιE) (pv w.1 i),
      Matrix.of fun i _ => ((p1 sg.e).comp (D.s.atP p).ιE) (pv w.1 i)⁻¹,
      cP' ((p1 sg.e).comp (D.s.atP p).ιE) (cfi Zd p) L₁ * (l⁻¹ * locL Zd p A₀ B₀).map (p1 sg.e) *
        cP ((p1 sg.e).comp (D.s.atP p).ιE) (cf Zd p) L₁,
      cP ((p2 sg.e).comp (D.s.atP p).ιE) (cf Zd p) L₁, cP' ((p2 sg.e).comp (D.s.atP p).ιE) (cfi Zd p) L₁,
      cQ ((p2 sg.e).comp (D.s.atP p).ιE) (cf Zd p) U₁, cQ' ((p2 sg.e).comp (D.s.atP p).ιE) (cfi Zd p) U₁,
      Matrix.of fun i _ => ((p2 sg.e).comp (D.s.atP p).ιE) (pv w.1 i),
      Matrix.of fun i _ => ((p2 sg.e).comp (D.s.atP p).ιE) (pv w.1 i)⁻¹,
      cP' ((p2 sg.e).comp (D.s.atP p).ιE) (cfi Zd p) L₁ *
        (Sg (D.s.atP p).Fp D.R.rS * ((locR Zd p A₀ B₀ * ρ⁻¹).map (p2 sg.e)).transpose * Sg (D.s.atP p).Fp D.R.rS) *
        cP ((p2 sg.e).comp (D.s.atP p).ιE) (cf Zd p) L₁]
  refine ⟨glue sg.e
      (cP' ((p1 sg.e).comp (D.s.atP p).ιE) (cfi Zd p) L₁ * (l⁻¹ * locL Zd p A₀ B₀).map (p1 sg.e) *
        cP ((p1 sg.e).comp (D.s.atP p).ιE) (cf Zd p) L₁)⁻¹
      (cP' ((p2 sg.e).comp (D.s.atP p).ιE) (cfi Zd p) L₁ *
        (Sg (D.s.atP p).Fp D.R.rS * ((locR Zd p A₀ B₀ * ρ⁻¹).map (p2 sg.e)).transpose * Sg (D.s.atP p).Fp D.R.rS) *
        cP ((p2 sg.e).comp (D.s.atP p).ιE) (cf Zd p) L₁)⁻¹,
    t * (t * (t * (t * (t * (sg.q : (D.s.atP p).Fp))))), by simp [ht0, hq0], ?_⟩
  intro X' hX' hpat hfree
  obtain ⟨hgX, hgY, hst⟩ := glob_stab w hL₁ hU₁ hZ hX' hpat
  have hab := key_stab Zd p hl hρ ((corr_move Zd u u' p hA₀ hB₀ hgX hgY hst).trans h)
  have ha : IsLo (l⁻¹ * locL Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀)) :=
    isLo_mul (isLo_of_intLow Zd hli) (locL_lo Zd p (isLo_mul hA₀ hgX) (isUp_mul hgY hB₀))
  have hb' : IsUp (locR Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀) * ρ⁻¹) :=
    isUp_mul (locR_up Zd p (isLo_mul hA₀ hgX) (isUp_mul hgY hB₀)) (isUp_of_intUp Zd hρi)
  have hab1 := map_stab (p1 sg.e) hab
  rw [hY1] at hab1
  have hab2 := theta_stab (map_stab (p2 sg.e) hab)
  rw [hY2] at hab2
  have haX1 : (l⁻¹ * locL Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀)).map (p1 sg.e) =
      (l⁻¹ * locL Zd p A₀ B₀).map (p1 sg.e) * (Matrix.diagonal (cf Zd p) *
        (L₁ * X' * L₁⁻¹).map ((p1 sg.e).comp (D.s.atP p).ιE) * Matrix.diagonal (cfi Zd p)) := by
    rw [Matrix.map_mul (L := l⁻¹) (M := locL Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀)),
      Matrix.map_mul (L := l⁻¹) (M := locL Zd p A₀ B₀), leftLocal_firstProj Zd p hM hge, leftLocal_firstProj Zd p hM hge, gX,
      Matrix.map_mul (L := A₀)]
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (Matrix.diagonal (cfi Zd p)) (Matrix.diagonal (cf Zd p)), diag_one (hcv'_of hcv),
      Matrix.one_mul]
  have haX2 : Sg (D.s.atP p).Fp D.R.rS * ((locR Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀) * ρ⁻¹).map
        (p2 sg.e)).transpose * Sg (D.s.atP p).Fp D.R.rS =
      (Sg (D.s.atP p).Fp D.R.rS * ((locR Zd p A₀ B₀ * ρ⁻¹).map (p2 sg.e)).transpose * Sg (D.s.atP p).Fp D.R.rS) *
        (Matrix.diagonal (cf Zd p) * (L₁ * X' * L₁⁻¹).map ((p2 sg.e).comp (D.s.atP p).ιE) *
          Matrix.diagonal (cfi Zd p)) := by
    simp only [Matrix.map_mul (L := locR Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀)),
      Matrix.map_mul (L := locR Zd p A₀ B₀), theta_mul]
    simp only [rightLocal_secondProj Zd p hM hge]
    simp only [theta_move, gX, Matrix.map_mul (L := A₀)]
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (Matrix.diagonal (cfi Zd p)) (Matrix.diagonal (cf Zd p)), diag_one (hcv'_of hcv),
      Matrix.one_mul]
  have hG1 : EntIn (lat 𝒪[(D.s.atP p).Fp] (t * (t * (t * (t * (t * (sg.q : (D.s.atP p).Fp)))))))
      (X'.map ((p1 sg.e).comp (D.s.atP p).ιE) -
        (cP' ((p1 sg.e).comp (D.s.atP p).ιE) (cfi Zd p) L₁ * (l⁻¹ * locL Zd p A₀ B₀).map (p1 sg.e) *
          cP ((p1 sg.e).comp (D.s.atP p).ιE) (cf Zd p) L₁)⁻¹) := by
    refine ent_free _ hσ hX' hpat hT1lo hT1pat fun i j hf => ?_
    refine Exists.elim (hfree i j hf) fun y hye => ?_
    refine ⟨p1 sg.e y, firstProj_mem_integers p sg.e hye.1, ?_⟩
    have e1 := congrArg (p1 sg.e) hye.2
    simp only [map_sub, map_mul, fst_proj_algebraMap, glue, Matrix.of_apply, fst_proj_symm] at e1
    exact e1
  have hG2 : EntIn (lat 𝒪[(D.s.atP p).Fp] (t * (t * (t * (t * (t * (sg.q : (D.s.atP p).Fp)))))))
      (X'.map ((p2 sg.e).comp (D.s.atP p).ιE) -
        (cP' ((p2 sg.e).comp (D.s.atP p).ιE) (cfi Zd p) L₁ *
          (Sg (D.s.atP p).Fp D.R.rS * ((locR Zd p A₀ B₀ * ρ⁻¹).map (p2 sg.e)).transpose *
            Sg (D.s.atP p).Fp D.R.rS) *
          cP ((p2 sg.e).comp (D.s.atP p).ιE) (cf Zd p) L₁)⁻¹) := by
    refine ent_free _ hσ hX' hpat hT2lo hT2pat fun i j hf => ?_
    refine Exists.elim (hfree i j hf) fun y hye => ?_
    refine ⟨p2 sg.e y, p2_mem_Z2_of_mem_Z2 p sg.e hye.1, ?_⟩
    have e1 := congrArg (p2 sg.e) hye.2
    simp only [map_sub, map_mul, snd_proj_algebraMap, glue, Matrix.of_apply, snd_proj_symm] at e1
    exact e1
  have hc1 := comp_main ((p1 sg.e).comp (D.s.atP p).ιE) hcv hL₁ hU₁ hσ hν hs1 (isLo_map _ hkL) (isUp_map _ hkR) hk1
    (isLo_map _ ha) (isUp_map _ hb') hab1 haX1 htO hqO
    (fun a => by simpa using hb 4 a a) (fun a => by simpa using hb 5 a a)
    (fun i j => by simpa using hb 0 i j) (fun i j => by simpa using hb 1 i j)
    (fun i j => by simpa using hb 2 i j) (fun i j => by simpa using hb 3 i j)
    (fun i j => by simpa using hb 6 i j) hG1
  have hc2 := comp_main ((p2 sg.e).comp (D.s.atP p).ιE) hcv hL₁ hU₁ hσ hν hs2 (theta_lo (isUp_map _ hkR))
    (theta_up (isLo_map _ hkL)) hk2 (theta_lo (isUp_map _ hb')) (theta_up (isLo_map _ ha)) hab2 haX2 htO hqO
    (fun a => by simpa using hb 11 a a) (fun a => by simpa using hb 12 a a)
    (fun i j => by simpa using hb 7 i j) (fun i j => by simpa using hb 8 i j)
    (fun i j => by simpa using hb 9 i j) (fun i j => by simpa using hb 10 i j)
    (fun i j => by simpa using hb 13 i j) hG2
  have hA2 : EntIn (lat 𝒪[(D.s.atP p).Fp] (sg.q : (D.s.atP p).Fp))
      ((l⁻¹ * locL Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀)).map (p2 sg.e) - 1) := by
    have := ent_theta hc2.2
    rwa [theta_sub_one, theta_theta] at this
  have hB2 : EntIn (lat 𝒪[(D.s.atP p).Fp] (sg.q : (D.s.atP p).Fp))
      ((locR Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀) * ρ⁻¹).map (p2 sg.e) - 1) := by
    have := ent_theta hc2.1
    rwa [theta_sub_one, theta_theta] at this
  have hmem : ∀ M : MatP D p, EntIn (lat 𝒪[(D.s.atP p).Fp] (sg.q : (D.s.atP p).Fp)) (M.map (p1 sg.e) - 1) →
      EntIn (lat 𝒪[(D.s.atP p).Fp] (sg.q : (D.s.atP p).Fp)) (M.map (p2 sg.e) - 1) → ∀ i j, M i j ∈ (Zd.M p).R := by
    intro M h1 h2 i j
    have hd : (1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Fp) i j ∈ 𝒪[(D.s.atP p).Fp] := by
      rw [Matrix.one_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
    have e1 := h1 i j
    have e2 := h2 i j
    rw [Matrix.sub_apply, Matrix.map_apply] at e1 e2
    obtain ⟨m1, m2, m3⟩ := split_R 𝒪[(D.s.atP p).Fp] hqO hd e1 e2
    refine mem_R_of (Zd.M p) g hM (M i j) (by rw [hge]; exact m1) (by rw [hge]; exact m2) ?_
    rw [hge, hgq]
    exact m3
  refine ⟨?_, ?_⟩
  · have e : locL Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀) =
        l * (l⁻¹ * locL Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀)) := by
      rw [← Matrix.mul_assoc, hll', Matrix.one_mul]
    rw [e]
    exact ZsVolGrp.intLow_mul (Zd.M p) hl ⟨ha.1, ha.2, hmem _ hc1.1 hA2⟩
  · have e : locR Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀) =
        (locR Zd p (A₀ * gX L₁ X') (gY w U₁ X' * B₀) * ρ⁻¹) * ρ := by
      rw [Matrix.mul_assoc, (ZsVolGrp.intUp_inv (Zd.M p) hρ).2.1, Matrix.mul_one]
    rw [e]
    exact ZsVolGrp.intUp_mul (Zd.M p) ⟨hb'.1, fun a b hab => hb'.2 b a hab, hmem _ hc1.2 hB2⟩ hρ
end Formalism.L2.SG.Pf.TupGlobApprox
