-- Prove2me | Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:46:14.566247+00:00
-- url     : https://prove2.me/theorems/5ba0a823-4d88-51b7-82d7-07dbe5419418
-- title:
--   Term Tie Of
-- statement:
--   Definitions and structural lemmas for Term Tie Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/TermTieOf.lean

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a1.hex_1f.Thm_Formalism_L2_SG_Closed_TermIdIffInS_holds
import Theorems.hex_ce.hex_4a.Thm_Formalism_L2_SG_Closed_TermInSFun_holds
import Theorems.hex_01.hex_ea.Thm_Formalism_L2_SG_Closed_TermInSRel_holds
import Theorems.hex_a4.hex_16.Thm_Formalism_L2_SG_FourParts_inSF_of_isIdF
import Theorems.hex_3b.hex_29.Thm_Formalism_L2_SG_FourParts_isInS_mk
import Theorems.hex_47.hex_76.Thm_Formalism_L2_SG_PairVal_Gpt_junkPoint_eq_zero
import Theorems.hex_96.hex_e9.Thm_Formalism_L2_SG_PairVal_massRows_pos
import Theorems.hex_8b.hex_36.Thm_Formalism_L2_SG_PairVal_wRow_pos
import Theorems.hex_3c.hex_0d.Thm_Formalism_L2_SG_Pf_IsFixedConv_mapL
import Theorems.hex_3e.hex_96.Thm_Formalism_L2_SG_Pf_IsLift_mapL
import Theorems.hex_15.hex_6f.Thm_Formalism_L2_SG_Pf_XLam_mapL
import Theorems.hex_43.hex_80.Thm_Formalism_L2_SG_Pf_Xflag_mapL
import Theorems.hex_a9.hex_db.Thm_Formalism_L2_SG_Pf_Xsp_mapL
import Theorems.hex_0b.hex_60.Thm_Formalism_L2_SG_Pf_conj_mem_NLam
import Theorems.hex_b2.hex_61.Thm_Formalism_L2_SG_Pf_double_coset_isomorphism
import Theorems.hex_98.hex_74.Thm_Formalism_L2_SG_Pf_flag_equivalence_isomorphism
import Theorems.hex_02.hex_33.Thm_Formalism_L2_SG_Pf_generic_isomorphism_holds
import Theorems.hex_84.hex_0a.Thm_Formalism_L2_SG_Pf_gmap_inj
import Theorems.hex_05.hex_a5.Thm_Formalism_L2_SG_Pf_mem_NLam_map
import Theorems.hex_91.hex_dd.Thm_Formalism_L2_SG_Pf_positive_definite_isomorphism
import Theorems.hex_fd.hex_65.Thm_Formalism_L2_SG_Pf_relevant_mapFlag
import Theorems.hex_0c.hex_0e.Thm_Formalism_L2_SG_Pf_termLoc_atPtC
import Theorems.hex_ce.hex_43.Thm_Formalism_L2_SG_Pf_termLoc_gPtC_of
import Theorems.hex_47.hex_a3.Thm_Formalism_L2_SG_Saturated_fvec_mapFlag
import Theorems.hex_15.hex_4b.Thm_Formalism_L2_SG_Saturated_gval_mapL
import Theorems.hex_04.hex_aa.Thm_Formalism_L2_SG_Saturated_zhat_mapL
import Theorems.hex_f0.hex_43.Thm_Formalism_L2_SG_TermDef_atPt_mk
import Theorems.hex_28.hex_7a.Thm_Formalism_L2_SG_TermDef_isFeqF_mk
import Theorems.hex_eb.hex_d7.Thm_Formalism_L2_SG_TermDef_isGen_mk
import Theorems.hex_be.hex_96.Thm_Formalism_L2_SG_TermDef_isRel_mk
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_84.hex_1f.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_eqIffAll_holds
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_56.hex_9b.Thm_PI_InSClassConstW_e_eq
import Theorems.hex_fe.hex_9a.Thm_PI_InSClassConstW_inSFun_all
import Theorems.hex_bf.hex_af.Thm_PI_InSClassConstW_z_eq
import Theorems.hex_79.hex_e2.Thm_PI_ScalarPairDr_W_G_eq
import Theorems.hex_f3.hex_ed.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_cellFun_all
import Theorems.hex_ed.hex_ca.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_feqFFun_all
import Theorems.hex_47.hex_29.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gFun_all
import Theorems.hex_b3.hex_23.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gmap_injective
import Theorems.hex_3e.hex_e1.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_relFun_all
import Theorems.hex_4d.hex_ce.Thm_PI_UnitaryGroupMassFormula_BetaIndep_s0_eq
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_e5.hex_d2.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_e_eq
import Theorems.hex_7b.hex_6a.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_isom_apply
import Theorems.hex_98.hex_a7.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_z_eq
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
import Theorems.hex_0c.hex_4f.Thm_term_function_const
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Saturated
namespace Formalism.L2.SG.TermTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Witt
variable {D : D7} (X : HidaSetting D)
structure WittDat where
  δ : D.what₂.Word → ((VS D).V ≃ₗ[D.host.E] (VS D).V)
  isom : ∀ u, δ u ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT
  e_eq : ∀ u a, δ u (X.eX a) = D.sp.hypE a
  z_eq : ∀ u, δ u (X.zu u) = D.zmOf u
def WittExists : Prop := Nonempty (WittDat X)
variable {X}
variable (W : WittDat X)
def FlagOfWord (u : D.what₂.Word) : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E) :=
  Formalism.L2.SG.Saturated.mapFlag (W.δ u) (W.isom u) (X.Fu u)
theorem F0rec_e (u : D.what₂.Word) : (FlagOfWord W u).e = D.sp.hypE := by
  funext a
  show W.δ u ((X.Fu u).e a) = D.sp.hypE a
  rw [X.Fu_e u]
  exact W.e_eq u a
theorem F0rec_z_eq_zmOf (u : D.what₂.Word) : (FlagOfWord W u).z = D.zmOf u := by
  show W.δ u (X.Fu u).z = D.zmOf u
  rw [X.flagZVector u]
  exact W.z_eq u
def rowsRec (Y : Formalism.L2.SG.Full.Full X) (u : D.what₂.Word) : Finset (Submodule (𝓞 D.host.E) (VS D).V) :=
  (Y.what₂ u).image (Formalism.HermitianLatticesTheory.gmap (W.δ u))
end Witt
section Iso
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
include hβ in
theorem zhat_mapFlag (F : FlagG S r T) (F' : FlagG S r T') :
    Formalism.MainNotions.S.Zhat (Formalism.L2.SG.Saturated.mapFlag β hβ F) (Formalism.L2.SG.Saturated.mapFlag β hβ F') = Formalism.MainNotions.S.Zhat F F' := by
  funext a b
  simp only [Formalism.MainNotions.S.Zhat, Formalism.MainNotions.S.brS, Formalism.L2.SG.Saturated.fvec_mapFlag, Formalism.L2.SG.Saturated.isom_apply hβ]
include hβ in
theorem gflag_mapFlag (F : FlagG S r T) (F' : FlagG S r T') :
    Formalism.MainNotions.S.Gflag (Formalism.L2.SG.Saturated.mapFlag β hβ F) (Formalism.L2.SG.Saturated.mapFlag β hβ F') = Formalism.MainNotions.S.Gflag F F' := by
  simp only [Formalism.MainNotions.S.Gflag, Formalism.MainNotions.S.Dl, zhat_mapFlag β hβ]
include hβ in
theorem gval_mapL (F : LFlag S r T) (F' : LFlag S r T') : Gval (mapL β hβ F) (mapL β hβ F') = Gval F F' := gflag_mapFlag β hβ F.fl F'.fl
include hβ in
theorem inSF_mapL (F : LFlag S r T) (F' : LFlag S r T') :
    Formalism.L2.SG.FourParts.InSF (mapL β hβ F) (mapL β hβ F') ↔ Formalism.L2.SG.FourParts.InSF F F' := by
  unfold Formalism.L2.SG.FourParts.InSF
  rw [Formalism.L2.SG.Pf.Xsp_mapL (β := β) (hβ := hβ)]
  simp only [Formalism.L2.SG.Pf.Xflag_mapL (β := β) (hβ := hβ)]
  simp only [Submodule.mem_map_equiv, Formalism.L2.SG.Saturated.mapL, Formalism.L2.SG.Saturated.mapFlag, map_sub,
    LinearEquiv.symm_apply_apply]
include hβ in
theorem isIdF_mapL (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T') :
    Formalism.L2.SG.FourParts.IsIdF (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ F) (mapL β hβ F') ↔
      Formalism.L2.SG.FourParts.IsIdF Λ F F' := by
  unfold Formalism.L2.SG.FourParts.IsIdF
  rw [Formalism.L2.SG.Pf.Xsp_mapL (β := β) (hβ := hβ)]
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    refine ⟨β⁻¹ * n * β, (Formalism.L2.SG.Pf.mem_NLam_map (β := β) (hβ := hβ) Λ F n).1 hn, fun a => ?_, ?_⟩
    · have h := h1 a
      change n (β (F.fl.e a)) = β (F'.fl.e a) at h
      change β.symm (n (β (F.fl.e a))) = F'.fl.e a
      rw [h, LinearEquiv.symm_apply_apply]
    · rw [Submodule.mem_map_equiv] at h2
      change β.symm (n (β F.fl.z) - β F'.fl.z) ∈ Xsp F at h2
      change β.symm (n (β F.fl.z)) - F'.fl.z ∈ Xsp F
      rwa [map_sub, LinearEquiv.symm_apply_apply] at h2
  · rintro ⟨n, hn, h1, h2⟩
    refine ⟨β * n * β⁻¹, (Formalism.L2.SG.Pf.conj_mem_NLam (β := β) (hβ := hβ) Λ F n).2 hn, fun a => ?_, ?_⟩
    · change β (n (β.symm (β (F.fl.e a)))) = β (F'.fl.e a)
      rw [LinearEquiv.symm_apply_apply, h1 a]
    · rw [Submodule.mem_map_equiv]
      change β.symm (β (n (β.symm (β F.fl.z))) - β F'.fl.z) ∈ Xsp F
      rwa [LinearEquiv.symm_apply_apply, ← map_sub, LinearEquiv.symm_apply_apply]
end Iso
section Terms
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X} {hF : FinX Y}
theorem ex_rep_iff {u u' : D.what₂.Word} (t : RT Y u u')
    (Q : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E) → Prop)
    (hQ : ∀ x y : TermDef.Carrier (TermDef.PD D t.lam (lf D (X.Fu u)) u'),
      TermDef.Rel t.lam (lf D (X.Fu u)) (TermDef.PD D t.lam (lf D (X.Fu u)) u') x y → (Q x.1 ↔ Q y.1)) :
    (∃ F', TermDef.Rep t.lam (lf D (X.Fu u)) (TermDef.PD D t.lam (lf D (X.Fu u)) u') t.cls F' ∧ Q F') ↔
      Q (Quot.out t.cls).1 := by
  constructor
  · rintro ⟨F', ⟨h, hm⟩, hF'⟩
    have key : Q F' = Q (Quot.out t.cls).1 :=
      congrArg (Quot.lift (fun x : TermDef.Carrier (TermDef.PD D t.lam (lf D (X.Fu u)) u') => Q x.1)
        (fun x y hxy => propext (hQ x y hxy))) (hm.trans (Quot.out_eq t.cls).symm)
    exact key.mp hF'
  · intro hq
    exact ⟨(Quot.out t.cls).1, Exists.intro (Quot.out t.cls).2 (Quot.out_eq t.cls), hq⟩
variable (W : WittDat X) (hI : SIso D.s (sOf hF))
def tc {u u' : D.what₂.Word} (t : D.s.Term u u') : RT Y u u' := hI.eT u u' t
def repF {u u' : D.what₂.Word} (t : RT Y u u') : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E) :=
  (Quot.out t.cls).1
def lamOf {u u' : D.what₂.Word} (t : D.s.Term u u') : Submodule (𝓞 D.host.E) (VS D).V :=
  Formalism.HermitianLatticesTheory.gmap (W.δ u) (tc hI t).lam
def fl'Of {u u' : D.what₂.Word} (t : D.s.Term u u') : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E) :=
  mapL (W.δ u) (W.isom u) (repF (tc hI t))
variable (D) in

def LatIso : Prop :=
  ∀ (β : (VS D).V ≃ₗ[D.host.E] (VS D).V), β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT →
    ∀ Λ : Submodule (𝓞 D.host.E) (VS D).V,
      (Λ ∈ Formalism.HermitianLatticesTheory.genus (VS D).hT (VS D).L0 → Formalism.HermitianLatticesTheory.gmap β Λ ∈ Formalism.HermitianLatticesTheory.genus (VS D).hT (VS D).L0) ∧
      (Submodule.IsLattice D.host.E Λ → Submodule.IsLattice D.host.E (Formalism.HermitianLatticesTheory.gmap β Λ)) ∧
      (Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ → Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT (Formalism.HermitianLatticesTheory.gmap β Λ))
theorem rowLat_map (hL : LatIso D) {T : D.host.E} (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hβ : β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (F0 : FlagG (VS D) D.R.rS T) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (h : IsRowLat D F0 Λ) : IsRowLat D (Formalism.L2.SG.Saturated.mapFlag β hβ F0) (Formalism.HermitianLatticesTheory.gmap β Λ) := by
  obtain ⟨hg, ⟨hlat, hun, hlift, hfix⟩, hX⟩ := h
  obtain ⟨h1, h2, h3⟩ := hL β hβ Λ
  refine ⟨h1 hg, ⟨h2 hlat, h3 hun, ?_, ?_⟩, ?_⟩
  · exact (Formalism.L2.SG.Pf.IsLift_mapL (β := β) (hβ := hβ) Λ (lf D F0)).mpr hlift
  · exact (Formalism.L2.SG.Pf.IsFixedConv_mapL (β := β) (hβ := hβ) (gS D) Λ (lf D F0)).mpr hfix
  · show XLam (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ (lf D F0)) = _
    rw [Formalism.L2.SG.Pf.XLam_mapL (β := β) (hβ := hβ) Λ (lf D F0), hX]
    unfold Formalism.MainNotions.S.XS Formalism.HermitianLatticesTheory.gmap
    rw [Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y0, ⟨a, x, hx, rfl⟩, rfl⟩
      exact ⟨a, x, hx, by simp [Formalism.L2.SG.Saturated.mapFlag]⟩
    · rintro ⟨a, x, hx, rfl⟩
      exact ⟨x • F0.e a, ⟨a, x, hx, rfl⟩, by simp [Formalism.L2.SG.Saturated.mapFlag]⟩
theorem rowLat_tc {u u' : D.what₂.Word} (t : D.s.Term u u') : IsRowLat D (X.Fu u) (tc hI t).lam := (Y.rowsOK u).1 _ (tc hI t).mem
theorem fixedC (hL : LatIso D) {u u' : D.what₂.Word} (t : D.s.Term u u') :
    FixedHyp D (lamOf W hI t) (lf D (FlagOfWord W u)) := (rowLat_map hL (W.δ u) (W.isom u) (X.Fu u) _ (rowLat_tc hI t)).2.1
theorem pdC {u u' : D.what₂.Word} (t : D.s.Term u u') :
    TermDef.PD D (lamOf W hI t) (lf D (FlagOfWord W u)) u' (fl'Of W hI t) := (Formalism.L2.SG.Pf.positive_definite_isomorphism D u' (W.δ u) (W.isom u) (tc hI t).lam (lf D (X.Fu u)) (repF (tc hI t))).2
    (Quot.out (tc hI t).cls).2
theorem inS_iffC {u u' : D.what₂.Word} (t : D.s.Term u u') :
    D.s.inS t ↔ Formalism.L2.SG.FourParts.InSF (lf D (FlagOfWord W u)) (fl'Of W hI t) := by
  rw [hI.inS t]
  show Formalism.L2.SG.FourParts.termInS (tc hI t) ↔ _
  unfold Formalism.L2.SG.FourParts.termInS
  conv_lhs => rw [← Quot.out_eq (tc hI t).cls]
  refine (Formalism.L2.SG.FourParts.isInS_mk (PI.InSClassConstW.inSFun_all _ _ _) _).trans ?_
  exact (inSF_mapL (W.δ u) (W.isom u) _ _).symm
theorem isId_iffC {u u' : D.what₂.Word} (t : D.s.Term u u') :
    D.s.isId t ↔ Formalism.L2.SG.FourParts.IsIdF (lamOf W hI t) (lf D (FlagOfWord W u)) (fl'Of W hI t) := by
  rw [hI.isId t]
  change Formalism.L2.SG.FourParts.IsIdT _ _ _ (tc hI t).cls ↔ _
  refine Iff.trans ?_ (isIdF_mapL (W.δ u) (W.isom u) (tc hI t).lam (lf D (X.Fu u)) (repF (tc hI t))).symm
  have hrow := rowLat_tc hI t
  unfold Formalism.L2.SG.FourParts.IsIdT
  constructor
  · rintro ⟨F', ⟨h, hm⟩, hid⟩
    have h2 := (ex_rep_iff (tc hI t) _ (Formalism.L2.SG.Closed.TermInSFun_holds D u u' (X.Fu u) _ hrow)).1
      ⟨F', ⟨h, hm⟩, Formalism.L2.SG.FourParts.inSF_of_isIdF _ hid⟩
    exact Formalism.L2.SG.Closed.TermIdIffInS_holds D u u' (X.Fu u) _ hrow (Quot.out (tc hI t).cls)
      (Formalism.L2.SG.Closed.TermInSRel_holds D u u' (X.Fu u) _ hrow (Quot.out (tc hI t).cls) h2) h2
  · intro h
    exact ⟨_, ⟨(Quot.out (tc hI t).cls).2, Quot.out_eq _⟩, h⟩
theorem gterm_val {u u' : D.what₂.Word} (t : D.s.Term u u') :
    algebraMap D.host.F D.host.E (D.s.Gterm t) = (tc hI t).G := by
  rw [hI.Gterm t]
  rfl
theorem G_eqC {u u' : D.what₂.Word} (t : D.s.Term u u') :
    algebraMap D.host.F D.host.E (D.s.Gterm t) = Gval (lf D (FlagOfWord W u)) (fl'Of W hI t) := by
  rw [gterm_val hI t]
  exact (gval_mapL (W.δ u) (W.isom u) (lf D (X.Fu u)) (repF (tc hI t))).symm
theorem rel_iffC {u u' : D.what₂.Word} (t : D.s.Term u u') :
    D.s.relevant t ↔ Relevant D.host.F (lf D (FlagOfWord W u)).fl (fl'Of W hI t).fl := by
  rw [hI.relevant t]
  show (tc hI t).relevant ↔ _
  unfold TermDef.Term.relevant
  conv_lhs => rw [← Quot.out_eq (tc hI t).cls]
  refine (TermDef.isRel_mk _ (PI.TermAttrConst.UnitaryGroupMassFormula.relFun_all _ _ _ _) _).trans ?_
  exact (Formalism.L2.SG.Pf.relevant_mapFlag (β := W.δ u) (hβ := W.isom u) _ _ _).symm
theorem gen_iffC {u u' : D.what₂.Word} (t : D.s.Term u u') :
    D.s.generic t ↔ IsGeneric (lamOf W hI t) (gS D) (lf D (FlagOfWord W u)) (fl'Of W hI t) := by
  rw [hI.generic t]
  show (tc hI t).generic ↔ _
  unfold TermDef.Term.generic
  conv_lhs => rw [← Quot.out_eq (tc hI t).cls]
  refine (TermDef.isGen_mk (gS D) ((term_function_const D u u' (X.Fu u) (tc hI t).lam
    ((Y.rowsOK u).1 _ (tc hI t).mem)).2.2.2.1) _).trans ?_
  exact (Formalism.L2.SG.Pf.generic_isomorphism_holds (gS D) _ _ (W.δ u) (W.isom u) (tc hI t).lam (lf D (X.Fu u))
    (repF (tc hI t))).symm
theorem FeqF_iffC {u u' : D.what₂.Word} (t : D.s.Term u u') :
    D.s.FeqF t ↔ ∃ n ∈ NLam (lamOf W hI t) (lf D (FlagOfWord W u)),
      ∀ a, n (frame (lf D (FlagOfWord W u)) a) = frame (fl'Of W hI t) a := by
  rw [hI.FeqF t]
  show (tc hI t).FeqF ↔ _
  unfold TermDef.Term.FeqF
  conv_lhs => rw [← Quot.out_eq (tc hI t).cls]
  refine (TermDef.isFeqF_mk (PI.TermAttrConst.UnitaryGroupMassFormula.feqFFun_all _ _ _) _).trans ?_
  exact (Formalism.L2.SG.Pf.flag_equivalence_isomorphism _ _ (W.δ u) (W.isom u) (tc hI t).lam (lf D (X.Fu u)) (repF (tc hI t))).symm
variable (Y) in

def IdentityCellVanishes (u u' : D.what₂.Word) : Prop := ∀ t : RT Y u u', Formalism.L2.SG.FourParts.termIsId t → t.G = 0
include hI in

theorem id_GC (hId : ∀ u u', IdentityCellVanishes Y u u') {u u' : D.what₂.Word} (t : D.s.Term u u') (h : D.s.isId t) :
    D.s.Gterm t = 0 := by
  apply (algebraMap D.host.F D.host.E).injective
  rw [map_zero, gterm_val hI t]
  exact hId u u' _ ((hI.isId t).1 h)
variable (Y) in

def AtSome (u u' : D.what₂.Word) : Prop := ∀ t : RT Y u u', t.G ≠ 0 → t.relevant → ∃ w, t.atPt w
theorem pt_cellC (hAt : ∀ u u', AtSome Y u u') {u u' : D.what₂.Word} (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0)
    (hr : D.s.relevant t) : IsInCell (ZhatOM (ZhatL (lf D (FlagOfWord W u)) (fl'Of W hI t))) (D.s.ptOf t) := by
  have hG' : (tc hI t).G ≠ 0 := by
    intro h0
    apply hG
    rw [hI.Gterm t]
    exact Subtype.ext h0
  have hr' : (tc hI t).relevant := (hI.relevant t).mp hr
  obtain ⟨w, hw⟩ := hAt u u' (tc hI t) hG' hr'
  have hex : ∃ w, (tc hI t).atPt w ∧ (tc hI t).relevant := ⟨w, hw, hr'⟩
  rw [hI.ptOf t]
  show IsInCell _ (Formalism.L2.SG.PairVal.ptOf (tc hI t))
  unfold Formalism.L2.SG.PairVal.ptOf
  rw [dif_pos hex]
  obtain ⟨h2, -⟩ := hex.choose_spec
  generalize hex.choose = w0 at h2 ⊢
  unfold TermDef.Term.atPt at h2
  rw [← Quot.out_eq (tc hI t).cls] at h2
  have h3 := ((TermDef.atPt_mk (PI.TermAttrConst.UnitaryGroupMassFormula.gFun_all _ _ _) (PI.TermAttrConst.UnitaryGroupMassFormula.cellFun_all _ _ _) _
    w0).mp h2).2
  have e : ZhatL (lf D (FlagOfWord W u)) (fl'Of W hI t) = ZhatL (lf D (X.Fu u)) (repF (tc hI t)) :=
    Formalism.L2.SG.Saturated.zhat_mapL (W.δ u) (W.isom u) (lf D (X.Fu u)) (repF (tc hI t))
  rw [e]
  exact h3
theorem rp_lam {u u' : D.what₂.Word} (q : RP Y u u') : q.1.1.lam = q.1.2.lam := by
  obtain ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩, hrow⟩ := q.2
  rw [← h₁, ← h₂]
  exact congrArg (fun x => (x.1 : Submodule (𝓞 D.host.E) (VS D).V)) hrow
theorem pLamC {u u' : D.what₂.Word} (p : D.s.Pair u u') : lamOf W hI (D.s.pfst p) = lamOf W hI (D.s.psnd p) := by
  unfold lamOf tc
  rw [hI.pfst p, hI.psnd p]
  exact congrArg (Formalism.HermitianLatticesTheory.gmap (W.δ u)) (rp_lam (hI.eP u u' p))
end Terms
section Pairs
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X} {hF : FinX Y} (W : WittDat X)
  (hI : SIso D.s (sOf hF))
def mvOf {T T' : D.host.E} (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F : LFlag (VS D) D.R.rS T)
    (F₁ F₂ : LFlag (VS D) D.R.rS T') : (VS D).V ≃ₗ[D.host.E] (VS D).V :=
  if h : TermDef.DCRel Λ F F₁ F₂ then h.choose * h.choose_spec.2.choose else 1
def betaOf {u u' : D.what₂.Word} (p : D.s.Pair u u') : (VS D).V ≃ₗ[D.host.E] (VS D).V :=
  W.δ u * (mvOf (hI.eP u u' p).1.2.lam (lf D (X.Fu u)) (hI.eP u u' p).l2.frame (repF (hI.eP u u' p).1.2) *
      ((hI.eP u u' p).l2.lin * (hI.eP u u' p).l1.lin⁻¹) *
      (mvOf (hI.eP u u' p).1.1.lam (lf D (X.Fu u)) (hI.eP u u' p).l1.frame (repF (hI.eP u u' p).1.1))⁻¹) *
    (W.δ u)⁻¹
structure PairTies : Prop where
  isPair : ∀ {u u' : D.what₂.Word} (p : D.s.Pair u u'),
    IsPair (lamOf W hI (D.s.pfst p)) (lf D (FlagOfWord W u)) (fl'Of W hI (D.s.pfst p)) (fl'Of W hI (D.s.psnd p))
      (betaOf W hI p) (gS D)
  s0_eq : ∀ {u u' : D.what₂.Word} (p : D.s.Pair u u'), D.s.s0 p =
    Lat.s0 (lamOf W hI (D.s.pfst p)) (lf D (FlagOfWord W u)) (fl'Of W hI (D.s.pfst p)) (fl'Of W hI (D.s.psnd p))
      (betaOf W hI p) D.R.k
  scal_iff : ∀ {u u' : D.what₂.Word} (p : D.s.Pair u u'), D.s.s0 p = 1 → (D.s.scalarPair p ↔
    IsScalar (lamOf W hI (D.s.pfst p)) (lf D (FlagOfWord W u)) (fl'Of W hI (D.s.pfst p)) (fl'Of W hI (D.s.psnd p))
      (betaOf W hI p))
def JtOf {u u' : D.what₂.Word} (t : D.s.Term u u') : X.Vpi u' →L[ℂ] X.Vpi u :=
  if h : ∃ s : TT Y u u', s.toTerm = tc hI t then ampN (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') h.choose else 0
def wRowOf {u u' : D.what₂.Word} (p : D.s.Pair u u') : ℝ := Formalism.MainNotions.S.wRow D (FlagOfWord W u) (lamOf W hI (D.s.pfst p))
theorem lamOf_mem {u u' : D.what₂.Word} (t : D.s.Term u u') : lamOf W hI t ∈ rowsRec W Y u := Finset.mem_image_of_mem _ (tc hI t).mem
theorem wRowOf_pos (hA : ∀ u, Formalism.L2.SG.PairVal.AutFin D (FlagOfWord W u) (rowsRec W Y u)) {u u' : D.what₂.Word}
    (p : D.s.Pair u u') : 0 < wRowOf W hI p := Formalism.L2.SG.PairVal.wRow_pos (h := hA u _ (lamOf_mem W hI (D.s.pfst p)))
variable (X) in

structure AmpDat where
  chi : ∀ {u u' : D.what₂.Word}, D.s.Pair u u' → ℂ
  chi_norm : ∀ {u u' : D.what₂.Word} (p : D.s.Pair u u'), ‖chi p‖ = 1
  piB : ∀ {u u' : D.what₂.Word}, D.s.Pair u u' → (X.Vpi u' →L[ℂ] X.Vpi u')
  piB_unit : ∀ {u u' : D.what₂.Word} (p : D.s.Pair u u') (x : X.Vpi u'), ‖piB p x‖ = ‖x‖
def PvalForm (A : AmpDat X) : Prop :=
  ∀ {u u' : D.what₂.Word} (p : D.s.Pair u u'), D.s.pval p =
    (wRowOf W hI p : ℂ) * A.chi p * hsInner ((JtOf hI (D.s.pfst p)).comp (A.piB p)) (JtOf hI (D.s.psnd p))
structure TieHyp : Prop where
  lat : LatIso D
  idG : ∀ u u', IdentityCellVanishes Y u u'
  atSome : ∀ u u', AtSome Y u u'
  autFin : ∀ u, Formalism.L2.SG.PairVal.AutFin D (FlagOfWord W u) (rowsRec W Y u)
  dim : ∀ u, DimTie (X := X) u
  pairs : PairTies W hI
def termTieOf (H : TieHyp W hI) (A : AmpDat X) (hV : PvalForm W hI A) : TermTie D where
  abelian₂ := fun t => lamOf W hI t
  fl := fun {u _} _ => lf D (FlagOfWord W u)
  fl' := fun t => fl'Of W hI t
  fixed := fun t => fixedC W hI H.lat t
  lift' := fun t => (pdC W hI t).1
  adm := fun t => (pdC W hI t).2.1
  conv' := fun t => (pdC W hI t).2.2.1
  inS_iff := fun t => inS_iffC W hI t
  isId_iff := fun t => isId_iffC W hI t
  G_eq := fun t => G_eqC W hI t
  rel_iff := fun t => rel_iffC W hI t
  FeqF_iff := fun t => FeqF_iffC W hI t
  id_G := fun t h => id_GC hI H.idG t h
  gen_iff := fun t => gen_iffC W hI t
  pt_cell := fun t h hr => pt_cellC W hI H.atSome t h hr
  pLam := fun p => pLamC W hI p
  pfl := fun _ => rfl
  beta := fun p => betaOf W hI p
  isPair := fun p => H.pairs.isPair p
  s0_eq := fun p => H.pairs.s0_eq p
  scal_iff := fun p => H.pairs.scal_iff p
  wRow := fun p => wRowOf W hI p
  wRow_pos := fun p => wRowOf_pos W hI H.autFin p
  chi := fun p => A.chi p
  chi_norm := fun p => A.chi_norm p
  Hpi := X.Vpi
  Hpi_dim := fun u => H.dim u
  Jt := fun t => JtOf hI t
  piB := fun p => A.piB p
  piB_unit := fun p x => A.piB_unit p x
  pval_eq := fun p => hV p
end Pairs
section Loc
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X} {hF : FinX Y} (W : WittDat X)
  (hI : SIso D.s (sOf hF))
variable (D) in

def WRowIso : Prop :=
  ∀ (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) {T : D.host.E}
    (F0 : FlagG (VS D) D.R.rS T) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    Formalism.MainNotions.S.wRow D (Formalism.L2.SG.Saturated.mapFlag β hβ F0) (Formalism.HermitianLatticesTheory.gmap β Λ) = Formalism.MainNotions.S.wRow D F0 Λ
variable (D) in

def RowRepsIso : Prop :=
  ∀ (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) {T : D.host.E}
    (F0 : FlagG (VS D) D.R.rS T) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)),
    IsRowReps D F0 what₂ → IsRowReps D (Formalism.L2.SG.Saturated.mapFlag β hβ F0) (what₂.image (Formalism.HermitianLatticesTheory.gmap β))
variable (Y) in

def massTotOf (u : D.what₂.Word) : ℝ := Formalism.MainNotions.S.Cnt.massRows D (FlagOfWord W u) (rowsRec W Y u)
theorem massTot_eq (hW : WRowIso D) (u : D.what₂.Word) :
    massTotOf Y W u = Formalism.MainNotions.S.Cnt.massRows D (X.Fu u) (Y.what₂ u) := by
  unfold massTotOf Formalism.MainNotions.S.Cnt.massRows rowsRec
  rw [Finset.sum_image (by
    intro A _ B _ h
    exact PI.TermAttrConst.UnitaryGroupMassFormula.gmap_injective (W.δ u) h)]
  refine Finset.sum_congr rfl (fun Λ _ => ?_)
  exact hW (W.δ u) (W.isom u) (X.Fu u) Λ
theorem massPair_val (hW : WRowIso D) {u u' : D.what₂.Word} (P : D.s.Pair u u') :
    D.s.massPair P = Formalism.MainNotions.S.wRow D (FlagOfWord W u) (lamOf W hI (D.s.pfst P)) / massTotOf Y W u := by
  rw [hI.massPair P, massTot_eq W hW u]
  have h1 : Formalism.MainNotions.S.wRow D (FlagOfWord W u) (lamOf W hI (D.s.pfst P)) =
      Formalism.MainNotions.S.wRow D (X.Fu u) (hI.eP u u' P).1.1.lam := by
    unfold lamOf tc
    rw [hI.pfst P]
    exact hW (W.δ u) (W.isom u) (X.Fu u) _
  rw [h1]
  rfl
theorem term_injC {u u' : D.what₂.Word} (γ γ' : D.s.Term u u') (hL : lamOf W hI γ = lamOf W hI γ')
    (h : ∃ n ∈ NLam (lamOf W hI γ) (lf D (FlagOfWord W u)), ∃ m ∈ NLam (lamOf W hI γ) (fl'Of W hI γ),
      ∀ b, frame (fl'Of W hI γ') b = n (m (frame (fl'Of W hI γ) b))) : γ = γ' := by
  obtain ⟨n, hn, m, hm, hfr⟩ := h
  have hlam : (tc hI γ).lam = (tc hI γ').lam := (Formalism.L2.SG.Pf.gmap_inj (W.δ u)).1 hL
  have hz : ∀ t : D.s.Term u u', (fl'Of W hI t).zt = frame (fl'Of W hI t) (Fin.last _) := by
    intro t
    rw [(pdC W hI t).1.2]
    simp [frame, FlagG.fvec]
  have hdc : TermDef.DCRel (lamOf W hI γ) (mapL (W.δ u) (W.isom u) (lf D (X.Fu u))) (fl'Of W hI γ) (fl'Of W hI γ') :=
    ⟨n, hn, m, hm, hfr, by rw [hz γ', hz γ]; exact hfr _⟩
  have hdc' := (Formalism.L2.SG.Pf.double_coset_isomorphism _ _ (W.δ u) (W.isom u) _ _ _ _).1 hdc
  apply (hI.eT u u').injective
  have key : ∀ (a b : RT Y u u'), a.lam = b.lam →
      TermDef.DCRel a.lam (lf D (X.Fu u)) (Quot.out a.cls).1 (Quot.out b.cls).1 → a = b := by
    rintro ⟨Λ, hm1, c⟩ ⟨Λ', hm2, c'⟩ h hd
    simp only at h
    subst h
    have : c = c' := by
      rw [← Quot.out_eq c, ← Quot.out_eq c']
      exact Quot.sound hd
    subst this
    rfl
  exact key (tc hI γ) (tc hI γ') hlam hdc'
include hI in

theorem ptOfConvC (u u' : D.what₂.Word) : Formalism.L2.SG.Pf.AtPt.PtOfConv D u u' := by
  intro γ hγ
  rw [hI.ptOf γ]
  show Formalism.MainNotions.S.LocalSplitGroups.Gpt _ _ (Formalism.L2.SG.PairVal.ptOf (tc hI γ)) = 0
  unfold Formalism.L2.SG.PairVal.ptOf
  rw [dif_neg]
  · exact Formalism.L2.SG.PairVal.Gpt_junkPoint_eq_zero D u u'
  · rintro ⟨w, hw, hrel⟩
    apply hγ
    refine ⟨?_, (hI.relevant γ).mpr hrel⟩
    have hG : (tc hI γ).G ≠ 0 := by
      unfold TermDef.Term.atPt at hw
      rw [← Quot.out_eq (tc hI γ).cls] at hw
      exact ((TermDef.atPt_mk (PI.TermAttrConst.UnitaryGroupMassFormula.gFun_all _ _ _) (PI.TermAttrConst.UnitaryGroupMassFormula.cellFun_all _ _ _) _
        w).mp hw).1
    intro h0
    rw [hI.Gterm γ] at h0
    have h1 : (((sOf hF).Gterm (hI.eT u u' γ) : D.host.F) : D.host.E) = (tc hI γ).G := rfl
    rw [h0] at h1
    exact hG (by simpa using h1.symm)
def locDatOf (Y : Formalism.L2.SG.Full.Full X) : Formalism.L2.SG.TermLoc.LocDat D := ⟨Y.δ, Y.M, Y.agree⟩
def massDatOf (H : TieHyp W hI) (A : AmpDat X) (hV : PvalForm W hI A) (hW : WRowIso D) (hR : RowRepsIso D)
    (hne : ∀ u, (Y.what₂ u).Nonempty) (u u' : D.what₂.Word) :
    Formalism.L2.SG.TermLoc.MassDat D (termTieOf W hI H A hV) u u' where
  massT γ := Formalism.MainNotions.S.wRow D (FlagOfWord W u) (lamOf W hI γ) / massTotOf Y W u
  massT_nonneg γ := div_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Formalism.L2.SG.PairVal.massRows_pos D (FlagOfWord W u) (rowsRec W Y u) (H.autFin u) ((hne u).image _)).le
  massTot := massTotOf Y W u
  massTot_pos := Formalism.L2.SG.PairVal.massRows_pos D (FlagOfWord W u) (rowsRec W Y u) (H.autFin u) ((hne u).image _)
  massPair_eq P := ⟨massPair_val W hI hW P, (massPair_val W hI hW P).trans (by rw [pLamC W hI P]),
    massPair_val W hI hW P⟩
  mass_def := ⟨FlagOfWord W u, rowsRec W Y u, F0rec_e W u, F0rec_z_eq_zmOf W u,
    hR (W.δ u) (W.isom u) (X.Fu u) (Y.what₂ u) (Y.rowsOK u), rfl, fun _ => rfl⟩
  term_inj γ γ' hL h := term_injC W hI γ γ' hL h
def termLocOf (H : TieHyp W hI) (A : AmpDat X) (hV : PvalForm W hI A) (hW : WRowIso D) (hR : RowRepsIso D)
    (hne : ∀ u, (Y.what₂ u).Nonempty) (u u' : D.what₂.Word)
    (hgen : Formalism.L2.SG.TermLoc.GenLocC D (locDatOf Y) (termTieOf W hI H A hV) u u')
    (hsc : Formalism.L2.SG.TermLoc.ScalarC D (locDatOf Y) (termTieOf W hI H A hV) u u') :
    Formalism.MainNotions.S.LocalSplitGroups.TermLoc D (termTieOf W hI H A hV) Y.δ Y.M u u' :=
  Formalism.L2.SG.TermLoc.mkTermLoc (locDatOf Y) (termTieOf W hI H A hV) u u'
    (Formalism.L2.SG.Pf.termLoc_gPtC_of (termTieOf W hI H A hV) u u' (ptOfConvC hI u u')) hgen
    (Formalism.L2.SG.Pf.termLoc_atPtC (locDatOf Y) (termTieOf W hI H A hV) u u') hsc (massDatOf W hI H A hV hW hR hne u u')
end Loc
section WittEquiv
variable {D : D7} {X : HidaSetting D} (W : WittDat X) (Y : Formalism.L2.SG.Full.Full X)
abbrev RTrec (u u' : D.what₂.Word) : Type := TermDef.Term D u u' (FlagOfWord W u) (rowsRec W Y u)
def mvCar {u u' : D.what₂.Word} (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (x : TermDef.Carrier (TermDef.PD D Λ (lf D (X.Fu u)) u')) :
    TermDef.Carrier (TermDef.PD D (Formalism.HermitianLatticesTheory.gmap (W.δ u) Λ) (lf D (FlagOfWord W u)) u') :=
  ⟨mapL (W.δ u) (W.isom u) x.1, (Formalism.L2.SG.Pf.positive_definite_isomorphism D u' (W.δ u) (W.isom u) Λ (lf D (X.Fu u)) x.1).2 x.2⟩
def mvCls {u u' : D.what₂.Word} (Λ : Submodule (𝓞 D.host.E) (VS D).V) :
    TermDef.TermsOf D u' (X.Fu u) Λ → TermDef.TermsOf D u' (FlagOfWord W u) (Formalism.HermitianLatticesTheory.gmap (W.δ u) Λ) :=
  Quot.lift (fun x => TermDef.mk _ _ _ (mvCar W Λ x)) (fun x y h =>
    Quot.sound ((Formalism.L2.SG.Pf.double_coset_isomorphism _ _ (W.δ u) (W.isom u) Λ (lf D (X.Fu u)) x.1 y.1).2 h))
def toRec {u u' : D.what₂.Word} (t : RT Y u u') : RTrec W Y u u' :=
  ⟨Formalism.HermitianLatticesTheory.gmap (W.δ u) t.lam, Finset.mem_image_of_mem _ t.mem, mvCls W t.lam t.cls⟩
variable {W Y}
theorem eqIff_rec (hL : LatIso D) {u u' : D.what₂.Word} (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hm : Λ ∈ Y.what₂ u) :
    TermDef.EqIff (Formalism.HermitianLatticesTheory.gmap (W.δ u) Λ) (lf D (FlagOfWord W u))
      (TermDef.PD D (Formalism.HermitianLatticesTheory.gmap (W.δ u) Λ) (lf D (FlagOfWord W u)) u') := PI.DCRelEquiv.UnitaryGroupMassFormula.eqIffAll_holds _ _ _ _ _ _ _ _
theorem mapL_mapL_inv {u : D.what₂.Word} {T : D.host.E} (F : LFlag (VS D) D.R.rS T) :
    mapL (W.δ u) (W.isom u) (mapL (W.δ u)⁻¹ (Subgroup.inv_mem _ (W.isom u)) F) = F := by
  obtain ⟨fl, zt⟩ := F
  have h : ∀ x, W.δ u ((W.δ u)⁻¹ x) = x := fun x => (W.δ u).apply_symm_apply x
  simp only [Formalism.L2.SG.Saturated.mapL, Formalism.L2.SG.Saturated.mapFlag, h]
variable (W Y)
theorem toRec_inj (hL : LatIso D) {u u' : D.what₂.Word} : Function.Injective (toRec W Y (u := u) (u' := u')) := by
  intro t₁ t₂ h
  obtain ⟨l₁, m₁, c₁⟩ := t₁
  obtain ⟨l₂, m₂, c₂⟩ := t₂
  have hl : l₁ = l₂ := PI.TermAttrConst.UnitaryGroupMassFormula.gmap_injective (W.δ u) (congrArg TermDef.Term.lam h)
  subst hl
  obtain ⟨x₁, rfl⟩ := Quot.exists_rep c₁
  obtain ⟨x₂, rfl⟩ := Quot.exists_rep c₂
  have hc : TermDef.mk (Formalism.HermitianLatticesTheory.gmap (W.δ u) l₁) (lf D (FlagOfWord W u)) _ (mvCar W l₁ x₁) =
      TermDef.mk (Formalism.HermitianLatticesTheory.gmap (W.δ u) l₁) (lf D (FlagOfWord W u)) _ (mvCar W l₁ x₂) := by
    injection h with h1 h2
  have hr := (eqIff_rec (W := W) (u' := u') hL _ m₁ _ _).1 hc
  have hd := (Formalism.L2.SG.Pf.double_coset_isomorphism _ _ (W.δ u) (W.isom u) _ (lf D (X.Fu u)) x₁.1 x₂.1).1 hr
  exact congrArg (TermDef.Term.mk _ m₁) (Quot.sound hd)
theorem toRec_surj {u u' : D.what₂.Word} : Function.Surjective (toRec W Y (u := u) (u' := u')) := by
  intro s
  obtain ⟨lam, mem, cls⟩ := s
  obtain ⟨Λ, hΛ, rfl⟩ := Finset.mem_image.1 mem
  obtain ⟨x, rfl⟩ := Quot.exists_rep cls
  have hx : TermDef.PD D Λ (lf D (X.Fu u)) u' (mapL (W.δ u)⁻¹ (Subgroup.inv_mem _ (W.isom u)) x.1) := by
    apply (Formalism.L2.SG.Pf.positive_definite_isomorphism D u' (W.δ u) (W.isom u) Λ (lf D (X.Fu u)) _).1
    rw [mapL_mapL_inv]
    exact x.2
  refine ⟨⟨Λ, hΛ, TermDef.mk _ _ _ ⟨_, hx⟩⟩, ?_⟩
  have hc : mvCar W Λ ⟨_, hx⟩ = x := Subtype.ext (mapL_mapL_inv _)
  have hc' : mvCls W Λ (TermDef.mk _ _ _ ⟨_, hx⟩) = TermDef.mk _ _ _ x := congrArg (TermDef.mk _ _ _) hc
  show TermDef.Term.mk (Formalism.HermitianLatticesTheory.gmap (W.δ u) Λ) _ (mvCls W Λ (TermDef.mk _ _ _ ⟨_, hx⟩)) = _
  rw [hc']
  rfl
def termWitt (hL : LatIso D) (u u' : D.what₂.Word) : RT Y u u' ≃ RTrec W Y u u' :=
  Equiv.ofBijective (toRec W Y) ⟨toRec_inj W Y hL, toRec_surj W Y⟩
variable {W Y}
variable (W Y)
def WittPhase (u u' : D.what₂.Word) : Prop :=
  ∀ (t : RT Y u u') w, Formalism.L2.SG.PairVal.phaseAt (toRec W Y t) w = Formalism.L2.SG.PairVal.phaseAt t w
def WittVR (u u' : D.what₂.Word) : Prop :=
  ∀ (δ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, (D.s.atP p).Fp)
    (M : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (t : RT Y u u'),
    Formalism.L2.SG.PairVal.vRdef D u u' (FlagOfWord W u) (rowsRec W Y u) δ M (toRec W Y t) =
      Formalism.L2.SG.PairVal.vRdef D u u' (X.Fu u) (Y.what₂ u) δ M t
def WittScal (u u' : D.what₂.Word) : Prop :=
  ∀ t₁ t₂ : RT Y u u', Formalism.L2.SG.Corank.TermScal D (toRec W Y t₁) (toRec W Y t₂) ↔ Formalism.L2.SG.Corank.TermScal D t₁ t₂
def WittNu (u : D.what₂.Word) : Prop :=
  ∀ (T' : D.host.E) (Z : Formalism.L2.SG.CntLocal.MatZ D),
    Formalism.L2.SG.CntLocal.nu T' (FlagOfWord W u) (rowsRec W Y u) Z = Formalism.L2.SG.CntLocal.nu T' (X.Fu u) (Y.what₂ u) Z
end WittEquiv
section IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
end IdCell
section IdCellD
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X}
end IdCellD
def AtSomeAll : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word), AtSome Y u u'
def PairTiesAll : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (hF : FinX Y) (W : WittDat X) (hI : SIso D.s (sOf hF)),
    PairTies W hI
def FibFinAll : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word) (t : RT Y u u'), Finite (fib Y t)
def PairIndepAll : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word) (s₁ s₂ s₁' s₂' : TT Y u u'),
    s₁.toTerm = s₁'.toTerm → s₂.toTerm = s₂'.toTerm →
    rowOf Y.TR (Y.cs u) (Y.cs u') s₁ = rowOf Y.TR (Y.cs u) (Y.cs u') s₂ →
    rowOf Y.TR (Y.cs u) (Y.cs u') s₁' = rowOf Y.TR (Y.cs u) (Y.cs u') s₂' →
    s0T s₁ s₂ = s0T s₁' s₂' ∧ (liftScalar s₁ s₂ ↔ liftScalar s₁' s₂')
end Formalism.L2.SG.TermTieOf


