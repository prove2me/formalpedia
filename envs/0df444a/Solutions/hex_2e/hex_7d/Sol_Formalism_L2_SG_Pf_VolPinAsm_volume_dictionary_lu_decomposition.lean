-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VolPinAsm.volume_dictionary_lu_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:16:21.50998+00:00
-- url     : https://prove2.me/submissions/19c27b69-e6d1-4c2a-821d-906dcd427c0b

import Mathlib
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
import Definitions.hex_c5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_XflagEqMap
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_58.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolPinAsm
import Definitions.hex_ae.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValG
import Definitions.hex_5a.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCounting
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Theorems.hex_af.hex_59.Thm_Formalism_L2_SG_Pf_VolPinAsm_Phi_inj
import Theorems.hex_ae.hex_01.Thm_Formalism_L2_SG_Pf_VolPinAsm_gmap_bot
import Theorems.hex_8c.hex_ae.Thm_Formalism_L2_SG_Pf_VolPinAsm_nlam_bot_of
import Theorems.hex_cf.hex_dc.Thm_Formalism_L2_SG_Pf_VolPinAsm_tw_nlam
import Theorems.hex_71.hex_76.Thm_Formalism_L2_SG_Pf_VolPinAsm_gen_data
import Theorems.hex_9d.hex_88.Thm_Formalism_L2_SG_Pf_VolPinAsm_tw_inv_eq
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_52.hex_1b.Thm_Formalism_L2_SG_Pf_FibreCounting_frame_apply
import Theorems.hex_07.hex_62.Thm_Formalism_L2_SG_Pf_FibreCounting_frame_eq
import Theorems.hex_8a.hex_f3.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_nlam_conj
import Theorems.hex_8a.hex_63.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tri_exists
import Theorems.hex_21.hex_a0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_det
import Theorems.hex_b4.hex_69.Thm_Formalism_L2_SG_Pf_gmap_mul_sat
import Theorems.hex_f1.hex_b6.Thm_Formalism_L2_SG_Pf_gmap_one_sat
import Theorems.hex_05.hex_a5.Thm_Formalism_L2_SG_Pf_mem_NLam_map
import Theorems.hex_eb.hex_b4.Thm_Formalism_L2_SG_Pf_nLamNinf_holds
import Theorems.hex_1a.hex_82.Thm_Formalism_L2_SG_Pf_nlamPf_inv
import Theorems.hex_b2.hex_49.Thm_Formalism_L2_SG_Pf_nlamPf_mul
import Theorems.hex_d6.hex_f8.Thm_Formalism_L2_SG_Pf_nlam_conj
import Theorems.hex_31.hex_a3.Thm_Formalism_L2_SG_Saturated_frame_mapL
import Theorems.hex_95.hex_31.Thm_Formalism_L2_SG_TermOp_Vanish_roset_conj
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_41.hex_66.Thm_Formalism_MainNotions_BridgeLemma_LocGen_inv
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_52.hex_6d.Thm_PI_GGConvScalarW_IsUTm_mul
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_49.hex_36.Thm_PI_TCS_UT_mul
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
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
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
open Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.Pf.VolPinAsm
theorem _root_.solution (Y : Formalism.L2.SG.Full.Full X) {u u' : D.what₂.Word} (t : TT Y u u')
    {w : Point D.host.E (D.R.rS + 1)} {F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)} {L U : MatR D}
    (hL : IsLoUni L) (hU : IsUpUni U) (hZu : IsUnit (Zhat (X.Fu u) F'.fl).det)
    (hZ1 : Zhat (X.Fu u) F'.fl * sgnM D.R.rS = L * ptMat w * U) (hGr : IsUnit (gramOf (gg (X.Fu u) F'.fl)).det)
    (hT : ((Tu D u : ℕ) : D.host.E) ≠ 0)
    {n0 m0 : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hn0 : n0 ∈ NLam t.lam (lf D (X.Fu u)))
    (hm0 : m0 ∈ NLam t.lam t.frame) (hfr : ∀ a, frame F' a = n0 (m0 (frame t.frame a))) :
    (rpt X n0 hn0.1.1).1 ∈ X.NinfU u ∧ Function.Injective (Phi X (X.Fu u) F'.fl hL hU hZu hZ1 hGr) ∧
      (∀ β, (rpt X n0 hn0.1.1).1⁻¹ * Phi X (X.Fu u) F'.fl hL hU hZu hZ1 hGr β * (rpt X n0 hn0.1.1).1 ∈
        Formalism.L2.SG.TermOp.Vanish.Rset t) ∧
      (∀ y, (∃ β : StG w, (β : GLR D) ∈ stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L ∧
          Phi X (X.Fu u) F'.fl hL hU hZu hZ1 hGr β = y) ↔
        ∃ r ∈ Formalism.L2.SG.TermOp.ROinf t, y = (rpt X n0 hn0.1.1).1 * r * (rpt X n0 hn0.1.1).1⁻¹) := by
  have hγi : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  have hγΛ : Formalism.HermitianLatticesTheory.gmap t.lin t.lam' = t.lam := t.rep.2.2.2.1
  have hγx : RatLink X t.pt t.lin := t.rep.2.1
  have hfe : t.frame = Formalism.L2.SG.Saturated.mapL t.lin hγi (lf D (X.Fu u')) := Formalism.L2.SG.Pf.FibreCounting.frame_eq t
  set xn := rpt X n0 hn0.1.1 with hxn
  have hxnL : RatLink X xn n0 := rpt_spec X _ _
  set Φ := Phi X (X.Fu u) F'.fl hL hU hZu hZ1 hGr with hΦ

  set m0' := t.lin⁻¹ * m0 * t.lin with hm0'def
  have hm0' : m0' ∈ NLam t.lam' (lf D (X.Fu u')) :=
    (Formalism.L2.SG.Pf.mem_NLam_map t.lin hγi t.lam' (lf D (X.Fu u')) m0).1 (by rw [hγΛ, ← hfe]; exact hm0)
  set γ' := n0 * t.lin * m0' with hγ'def
  have hγ'i : γ' ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := mul_mem (mul_mem hn0.1.1 hγi) hm0'.1.1
  have hγ'Λ : Formalism.HermitianLatticesTheory.gmap γ' t.lam' = t.lam := by
    rw [hγ'def, Formalism.L2.SG.Pf.gmap_mul_sat, Formalism.L2.SG.Pf.gmap_mul_sat, hm0'.1.2, hγΛ, hn0.1.2]
  have hNF' : ∀ n, γ'⁻¹ * n * γ' ∈ NLam t.lam' (lf D (X.Fu u')) ↔ n ∈ NLam t.lam F' := by
    intro n
    rw [← Formalism.L2.SG.Pf.mem_NLam_map γ' hγ'i t.lam' (lf D (X.Fu u')) n, hγ'Λ]
    have h1 : IsAutLam (VS D) t.lam (1 : (VS D).V ≃ₗ[D.host.E] (VS D).V) :=
      ⟨(Formalism.HermitianLatticesTheory.isom (VS D).hT).one_mem, Formalism.L2.SG.Pf.gmap_one_sat _⟩
    have hfr1 : ∀ a, frame F' a = (1 : (VS D).V ≃ₗ[D.host.E] (VS D).V)
        (frame (Formalism.L2.SG.Saturated.mapL γ' hγ'i (lf D (X.Fu u'))) a) := by
      intro a
      have h2 : frame F' a = n0 (m0 (frame t.frame a)) := hfr a
      have h3 : frame t.frame a = t.lin ((X.Fu u').fvec a) := Formalism.L2.SG.Pf.FibreCounting.frame_apply t a
      have h4 : frame (Formalism.L2.SG.Saturated.mapL γ' hγ'i (lf D (X.Fu u'))) a = γ' ((X.Fu u').fvec a) :=
        Formalism.L2.SG.Saturated.frame_mapL γ' hγ'i (lf D (X.Fu u')) a
      have h5 : γ' ((X.Fu u').fvec a) = n0 (m0 (t.lin ((X.Fu u').fvec a))) := by
        show n0 (t.lin (t.lin.symm (m0 (t.lin _)))) = _
        rw [LinearEquiv.apply_symm_apply]
      exact h2.trans ((congrArg (fun v => n0 (m0 v)) h3).trans (h5.symm.trans h4.symm))
    have this2 := (Formalism.L2.SG.Pf.RelativeIndexFlags.nlam_conj h1 hfr1 n).symm
    simp only [inv_one, one_mul, mul_one] at this2
    exact this2
  have hRO : ∀ y, (∃ r ∈ Formalism.L2.SG.TermOp.ROinf t, y = xn.1 * r * xn.1⁻¹) ↔
      y ∈ ROset X (X.Fu u) (X.Fu u') t.lam t.lam' γ' := by
    intro y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact (Formalism.L2.SG.TermOp.Vanish.roset_conj X hn0 hm0' hxnL r).1 hr
    · intro hy
      refine ⟨xn.1⁻¹ * y * xn.1, ?_, by group⟩
      refine (Formalism.L2.SG.TermOp.Vanish.roset_conj X hn0 hm0' hxnL _).2 ?_
      have e : xn.1 * (xn.1⁻¹ * y * xn.1) * xn.1⁻¹ = y := by group
      rw [e]; exact hy

  have hgen : ∀ a ∈ stabAutSet D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L,
      a ∈ StSet (ptMat w) ∧ ∃ s ∈ NLam t.lam (lf D (X.Fu u)) ∩ NLam t.lam F',
        tw (X.Fu u) F'.fl L (hLu_of hL) hZu hGr a = s := by
    rintro a ⟨s, ⟨hs1, hs2⟩, uu, hu, ha⟩
    obtain ⟨h1, h2⟩ := gen_data (X.Fu u) F' hL hU hZu hZ1 hGr hT hs1 hs2 hu a ha
    exact ⟨h1, s, ⟨hs1, hs2⟩, h2⟩
  have hsub : stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L ≤ StG w :=
    (Subgroup.closure_le _).2 fun a ha => (hgen a ha).1
  refine ⟨Formalism.L2.SG.Pf.nLamNinf_holds D X u t.lam xn n0 hxnL hn0,
    Phi_inj X (X.Fu u) F'.fl hL hU hZu hZ1 hGr hT, ?_, ?_⟩
  · intro β
    have hsβ := tw_nlam (X.Fu u) F' hL hU hZu hZ1 hGr β⁻¹
    set sβ := tw (X.Fu u) F'.fl L (hLu_of hL) hZu hGr ((β⁻¹ : StG w) : GLR D) with hsβdef
    have hxs : RatLink X (rpt X sβ (tw_isom_st (X.Fu u) F'.fl hL hU hZu hZ1 hGr β⁻¹)) sβ := rpt_spec X _ _
    set y0 := xn⁻¹ * rpt X sβ (tw_isom_st (X.Fu u) F'.fl hL hU hZu hZ1 hGr β⁻¹) * xn with hy0
    have hy0L : RatLink X y0 (n0⁻¹ * sβ * n0) :=
      Formalism.L2.SG.TermOp.Vanish.ratLink_mul X (Formalism.L2.SG.TermOp.Vanish.ratLink_mul X
        (Formalism.L2.SG.TermOp.Vanish.ratLink_inv X hxnL) hxs) hxnL
    have hn0b := nlam_bot_of hn0
    have hm1 : n0⁻¹ * sβ * n0 ∈ NLam ⊥ (lf D (X.Fu u)) :=
      Formalism.L2.SG.Pf.nlamPf_mul (Formalism.L2.SG.Pf.nlamPf_mul (Formalism.L2.SG.Pf.nlamPf_inv hn0b) hsβ.1) hn0b
    have he : xn.1⁻¹ * Φ β * xn.1 = y0.1 := by
      simp only [hy0, Prod.fst_mul, Prod.fst_inv]; rfl
    rw [he]
    refine ⟨Formalism.L2.SG.Pf.nLamNinf_holds D X u ⊥ y0 _ hy0L hm1, ?_⟩
    have hg : IsAutLam (VS D) ⊥ (n0 * m0) := ⟨mul_mem hn0.1.1 hm0.1.1, gmap_bot _⟩
    have hfr' : ∀ a, frame F' a = (n0 * m0) (frame t.frame a) := fun a => hfr a
    have hc1 := (Formalism.L2.SG.Pf.RelativeIndexFlags.nlam_conj hg hfr' sβ).1 hsβ.2
    have hm0b := nlam_bot_of hm0
    have hc2 : n0⁻¹ * sβ * n0 ∈ NLam ⊥ t.frame := by
      have e : n0⁻¹ * sβ * n0 = m0 * ((n0 * m0)⁻¹ * sβ * (n0 * m0)) * m0⁻¹ := by group
      rw [e]
      exact Formalism.L2.SG.Pf.nlamPf_mul (Formalism.L2.SG.Pf.nlamPf_mul hm0b hc1) (Formalism.L2.SG.Pf.nlamPf_inv hm0b)
    have hc3 : t.lin⁻¹ * (n0⁻¹ * sβ * n0) * t.lin ∈ NLam ⊥ (lf D (X.Fu u')) := by
      have := (Formalism.L2.SG.Pf.mem_NLam_map t.lin hγi ⊥ (lf D (X.Fu u')) (n0⁻¹ * sβ * n0)).1
      apply this
      rw [gmap_bot, ← hfe]; exact hc2
    have hz : RatLink X (t.pt⁻¹ * y0 * t.pt) (t.lin⁻¹ * (n0⁻¹ * sβ * n0) * t.lin) :=
      Formalism.L2.SG.TermOp.Vanish.ratLink_mul X (Formalism.L2.SG.TermOp.Vanish.ratLink_mul X
        (Formalism.L2.SG.TermOp.Vanish.ratLink_inv X hγx) hy0L) hγx
    have := Formalism.L2.SG.Pf.nLamNinf_holds D X u' ⊥ _ _ hz hc3
    rwa [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv] at this
  · intro y
    rw [hRO y]
    constructor
    · rintro ⟨β, hβS, rfl⟩
      have key : ∀ a (ha : a ∈ stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L) (hst : a ∈ StG w),
          Φ ⟨a, hst⟩ ∈ ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' γ' := by
        intro a ha
        induction ha using Subgroup.closure_induction with
        | mem a ha =>
          intro hst
          obtain ⟨-, s, ⟨hs1, hs2⟩, hts⟩ := hgen a ha
          have hinv : tw (X.Fu u) F'.fl L (hLu_of hL) hZu hGr ((⟨a, hst⟩⁻¹ : StG w) : GLR D) = s⁻¹ := by
            exact (tw_inv_eq (X.Fu u) F'.fl (hLu_of hL) hZu hGr a).trans (congrArg Inv.inv hts)
          have hxs : RatLink X (rpt X _ (tw_isom_st (X.Fu u) F'.fl hL hU hZu hZ1 hGr ⟨a, hst⟩⁻¹)) s⁻¹ := by
            rw [← hinv]; exact rpt_spec X _ _
          refine ⟨_, s⁻¹, hxs, rfl, Formalism.L2.SG.Pf.nlamPf_inv hs1, (hNF' s⁻¹).2 (Formalism.L2.SG.Pf.nlamPf_inv hs2)⟩
        | one =>
          intro hst
          have : (⟨1, hst⟩ : StG w) = 1 := rfl
          rw [this, map_one]; exact (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' γ').one_mem
        | mul x z hx hz ihx ihz =>
          intro hst
          have hxS := hsub hx
          have hzS := hsub hz
          have : (⟨x * z, hst⟩ : StG w) = ⟨x, hxS⟩ * ⟨z, hzS⟩ := rfl
          rw [this, map_mul]
          exact (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' γ').mul_mem (ihx hxS) (ihz hzS)
        | inv x hx ihx =>
          intro hst
          have hxS := hsub hx
          have : (⟨x⁻¹, hst⟩ : StG w) = (⟨x, hxS⟩ : StG w)⁻¹ := rfl
          rw [this, map_inv]
          exact (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' γ').inv_mem (ihx hxS)
      exact key (β : GLR D) hβS β.2
    · rintro ⟨x, n, hx, rfl, hn1, hn2⟩
      have hn2' := (hNF' n).1 hn2
      have hs1 := Formalism.L2.SG.Pf.nlamPf_inv hn1
      have hs2 := Formalism.L2.SG.Pf.nlamPf_inv hn2'
      obtain ⟨⟨_, _⟩, hf1, hf2⟩ := hs1
      obtain ⟨uu, huu, hu⟩ := tri_exists (X.Fu u) n⁻¹ hf1 hf2
      set M : MatR D := L⁻¹ * uu.conjTranspose * L with hM
      have hMdet : IsUnit M.det := by
        rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, up_det huu, star_one, mul_one,
          ← Matrix.det_mul, Matrix.nonsing_inv_mul _ (hLu_of hL), Matrix.det_one]
        exact isUnit_one
      set a : GLR D := Matrix.nonsingInvUnit M hMdet with ha
      have haM : (a : MatR D) = L⁻¹ * uu.conjTranspose * L := rfl
      obtain ⟨haS, hta⟩ := gen_data (X.Fu u) F' hL hU hZu hZ1 hGr hT (Formalism.L2.SG.Pf.nlamPf_inv hn1)
        (Formalism.L2.SG.Pf.nlamPf_inv hn2') hu a haM
      refine ⟨⟨a, haS⟩, Subgroup.subset_closure ⟨n⁻¹, ⟨Formalism.L2.SG.Pf.nlamPf_inv hn1,
        Formalism.L2.SG.Pf.nlamPf_inv hn2'⟩, uu, hu, haM⟩, ?_⟩
      have hinv : tw (X.Fu u) F'.fl L (hLu_of hL) hZu hGr ((⟨a, haS⟩⁻¹ : StG w) : GLR D) = n := by
        exact (tw_inv_eq (X.Fu u) F'.fl (hLu_of hL) hZu hGr a).trans ((congrArg Inv.inv hta).trans (inv_inv n))
      have hxL : RatLink X x (tw (X.Fu u) F'.fl L (hLu_of hL) hZu hGr ((⟨a, haS⟩⁻¹ : StG w) : GLR D)) := by
        rw [hinv]; exact hx
      exact congrArg Prod.fst (rpt_eq X _ hxL)
end Formalism.L2.SG.Pf.VolPinAsm
