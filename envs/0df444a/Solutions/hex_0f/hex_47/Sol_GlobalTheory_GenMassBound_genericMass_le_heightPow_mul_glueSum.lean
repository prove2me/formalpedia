-- Prove2me | solution 1 for GlobalTheory.GenMassBound.genericMass_le_heightPow_mul_glueSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:34:11.09336+00:00
-- url     : https://prove2.me/submissions/dbb1feb5-ddc0-4cf5-8500-68dc0ef248b0

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_01.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassPairingClassBounds
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOntoStatement
import Definitions.hex_68.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipotStatement
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRationalFramesPrescribedLocalClassesStatement
import Definitions.hex_54.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedCountGluedLatticesEqMassMulLocalStatement
import Definitions.hex_4d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassClassEqWeightCountStatement
import Definitions.hex_d8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueUnimodularLatticeRepsMoveIsometryFramesStatement
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Definitions.hex_a8.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalPairingClassStableUnitriangularChangeStatement
import Definitions.hex_63.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairValueInvariantUnitriangularChangeStatement
import Definitions.hex_83.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericMassLeHeightPowMulGluedCount
import Theorems.hex_f6.hex_24.Thm_GlobalTheory_GenMassBound_tri_trans
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_GenMassBound_mapLF_frame
import Theorems.hex_54.hex_6d.Thm_GlobalTheory_GenMassBound_zhat_isom
import Theorems.hex_1c.hex_79.Thm_GlobalTheory_GenMassBound_zhat_chg
import Theorems.hex_89.hex_dd.Thm_GlobalTheory_GenMassBound_cell_chg
import Theorems.hex_39.hex_37.Thm_GlobalTheory_GenMassBound_frameN
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1b.hex_15.Thm_Formalism_L2_SG_FamDefs_rank_Vp
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_04.hex_35.Thm_GlobalTheory_ClsStable_zhat_chg
import Theorems.hex_f7.hex_84.Thm_GlobalTheory_FrameAct_isom
import Theorems.hex_60.hex_72.Thm_GlobalTheory_T_exists_rational_frames_prescribed_local_classes
import Theorems.hex_74.hex_b8.Thm_GlobalTheory_T_flagPairValue_invariant_unitriangularChange
import Theorems.hex_ff.hex_b0.Thm_GlobalTheory_T_frameDual_unipotentGroup_acts_unitriangular_onto
import Theorems.hex_70.hex_c7.Thm_GlobalTheory_T_glueUnimodularLatticeReps_move_isometry_frames
import Theorems.hex_23.hex_6b.Thm_GlobalTheory_T_localPairingClass_stable_unitriangularChange
import Theorems.hex_77.hex_ef.Thm_GlobalTheory_T_mass_class_eq_weight_count_alt
import Theorems.hex_09.hex_5a.Thm_GlobalTheory_T_unitriangularChange_rationalFlag_iff_rationalUnipotent
import Theorems.hex_35.hex_2d.Thm_GlobalTheory_T_weighted_count_glued_lattices_eq_mass_mul_local
import Theorems.hex_f8.hex_19.Thm_GlobalTheory_mass_pairingClass_bounds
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
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le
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
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt Formalism.L2.SG.NGData Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GenMassBound
namespace GlobalTheory.GenMassBound
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), 4 * D.R.rS + 7 ≤ D.R.k → ∀ {K : Type} (Fm : LocFam (zOf Y) K (NuC D)) (γ : PN.Pts D.host.E D.R.rS), 0 < Fm.V0 → (∃ (w : Point D.host.E (D.R.rS + 1)) (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (Y0 : ∀ p : PlF D, Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep), toPts w = γ ∧ (∃ n ∈ NRat (lf D (X.Fu u)), ∀ a, frame F a = n (frame (lf D (X.Fu u)) a)) ∧ ZhatOM (ZhatL F F') = ptMat w ∧ TotPos (Gval F F') ∧ BaseOK (Tu D u) (Tu D u') F F' Fm.P Fm.d0 ∧ MassLaw F F' Fm.P Fm.d0 Fm.V0 ∧ ∀ p ∈ Fm.P, Fm.ngenL p = (ngenLoc (Fm.R p) (Fm.d0 p) (clsLoc ((zOf Y).M p) (Y0 p))).toReal ∧ ∃ (d : LocNG.Datum (Fm.FP p)) (t : Loc.Term (Vp D p) ((zOf Y).M p) D.R.rS), LocNG.IsTermOver (Fm.FP p) d t ∧ (locH (zOf Y) p).Zhat t.f t.f' ∈ clsLoc ((zOf Y).M p) (Y0 p)) → 0 < Fm.toL.ngenTot ∧ (∀ p ∈ Fm.P, 1 ≤ (Fm.FP p).Hp) ∧ ∃ (w : Point D.host.E (D.R.rS + 1)) (G' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)), toPts w = γ ∧ G'.zt = G'.fl.z ∧ TotPos (Gval (lf D (X.Fu u)) G') ∧ IsInCell (ZhatOM (ZhatL (lf D (X.Fu u)) G')) w ∧ ∀ s : Finset (LV D), Glue (lf D (X.Fu u)) G' s → s.Nonempty ∧ Fm.toL.ngenTot ≤ Fm.toL.Htot ^ (3 * (D.R.rS + 1) ^ 2) * glueSum (lf D (X.Fu u)) G' s := by
  intro D X Y u u' hk K Fm γ hV0 hyp
  obtain ⟨w, F, F', Y0, hw, hFn, hZw, hTP, hBase, hML, hloc⟩ := hyp
  have hBased := hBase.1
  have hRel := hBase.2.1
  have hd0 := hBase.2.2.2.1

  have hOK : ∀ p : PlF D, ((zOf Y).M p).OK := fun p => ((zOf Y).agree p).1
  have hpos : ∀ p ∈ Fm.P, 0 < Fm.ngenL p ∧ ngenLoc (Fm.R p) (Fm.d0 p) (clsLoc ((zOf Y).M p) (Y0 p)) ≠ ⊤ ∧
      1 ≤ (Fm.FP p).Hp := by
    intro p hp
    obtain ⟨hng, d, t, ht, hc⟩ := hloc p hp
    obtain ⟨g0, g1, -, -⟩ := GlobalTheory.mass_pairingClass_bounds ((zOf Y).M p) (hOK p) (locH (zOf Y) p) D.R.rS D.R.k (Fm.FP p)
      hk (rank_Vp p) (hRel p) (Fm.R p) (Fm.d0 p) (hd0 p) d t ht (Y0 p) (clsLoc ((zOf Y).M p) (Y0 p)) rfl hc _ rfl
    refine ⟨?_, g1, ?_⟩
    · rw [hng]; exact ENNReal.toReal_pos g0.ne' g1
    · obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, c0, c1⟩ := Formalism.MainNotions.KappaEndpoints.ng_factors (hOK p) (hRel p).2.2.1 ht
      unfold LocNG.FPair.Hp
      refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos (mul_pos a0 b0) c0) ?_ (by norm_num)
      exact mul_le_one₀ (mul_le_one₀ a1 b0.le b1) c0.le c1
  have hTot : 0 < Fm.toL.ngenTot := by
    show 0 < Fm.V0 * ∏ p : {p // p ∈ Fm.P}, Fm.ngenL p.1
    exact mul_pos hV0 (Finset.prod_pos fun p _ => (hpos p.1 p.2).1)
  refine ⟨hTot, fun p hp => (hpos p hp).2.2, ?_⟩

  choose dd tt htt hcls using fun p (hp : p ∈ Fm.P) => (hloc p hp).2
  let f : ∀ p : PlF D, Fin (D.R.rS + 1) → Vp D p := fun p =>
    if hp : p ∈ Fm.P then (tt p hp).f else scaled (zOf Y) p (frame F)
  let f' : ∀ p : PlF D, Fin (D.R.rS + 1) → Vp D p := fun p =>
    if hp : p ∈ Fm.P then (tt p hp).f' else scaled (zOf Y) p (frame F')
  have hAf : ∀ p, (Fm.FP p).A.f = scaled (zOf Y) p (frame F) := fun p => (hBased p).1
  have hBf : ∀ p, (Fm.FP p).B.f = scaled (zOf Y) p (frame F') := fun p => (hBased p).2.1
  have hAT : ∀ p, (Fm.FP p).A.T ≠ 0 := fun p => (hRel p).2.2.2.2.2.2.2.1
  have hBT : ∀ p, (Fm.FP p).B.T ≠ 0 := fun p => (hRel p).2.2.2.2.2.2.2.2.2.1
  have htri : ∀ p ∈ Fm.P, Tri (D.s.atP p).Ep (scaled (zOf Y) p (frame F)) (f p) ∧
      Tri (D.s.atP p).Ep (scaled (zOf Y) p (frame F')) (f' p) := by
    intro p hp
    obtain ⟨-, -, ⟨n, hn, hfn, -⟩, ⟨n', hn', hfn', -⟩, -⟩ := htt p hp
    have u1 := GlobalTheory.T.frameDual_unipotentGroup_acts_unitriangular_onto ((zOf Y).M p) (hOK p) (locH (zOf Y) p) D.R.rS (Fm.FP p).A (hAT p)
    have u2 := GlobalTheory.T.frameDual_unipotentGroup_acts_unitriangular_onto ((zOf Y).M p) (hOK p) (locH (zOf Y) p) D.R.rS (Fm.FP p).B (hBT p)
    have e1 : f p = (tt p hp).f := dif_pos hp
    have e2 : f' p = (tt p hp).f' := dif_pos hp
    rw [e1, e2, ← hAf p, ← hBf p, hfn, hfn']
    exact ⟨u1.2.1 n hn, u2.2.1 n' hn'⟩
  obtain ⟨G, G'', hStd, hch⟩ := GlobalTheory.T.exists_rational_frames_prescribed_local_classes D (zOf Y) u u' F F' Fm.P f f' htri

  have hlocw : ∀ p ∈ Fm.P, ∃ wp : ℝ, 0 < wp ∧ wp ≤ (Fm.FP p).Hp ^ (3 * (D.R.rS + 1) ^ 2) ∧
      ngenLoc (Fm.R p) (Fm.d0 p) (clsLoc ((zOf Y).M p) (Y0 p)) =
        ENNReal.ofReal wp * locSum G G'' p (Fm.R p) (Fm.d0 p) := by
    intro p hp
    obtain ⟨A, A', hA, hA', hint, hc1, hc2⟩ := hch p hp
    have e1 : f p = (tt p hp).f := dif_pos hp
    have e2 : f' p = (tt p hp).f' := dif_pos hp
    rw [e1] at hc1
    rw [e2] at hc2
    obtain ⟨-, -, ⟨n, hn, hfn, -⟩, ⟨n', hn', hfn', -⟩, -⟩ := htt p hp
    have hN := frameN ((zOf Y).M p) (hOK p) (locH (zOf Y) p) D.R.rS (Fm.FP p).A (hAT p) _ _ A ⟨n, hn, hfn⟩ hA hc1
    have hN' := frameN ((zOf Y).M p) (hOK p) (locH (zOf Y) p) D.R.rS (Fm.FP p).B (hBT p) _ _ A' ⟨n', hn', hfn'⟩ hA' hc2
    have hZc := GlobalTheory.T.localPairingClass_stable_unitriangularChange ((zOf Y).M p) (locH (zOf Y) p) D.R.rS (Y0 p) _ _ _ _ A A' hA hA' hint hc1 hc2 (hcls p hp)
    obtain ⟨wp, h0, h1, h2⟩ := GlobalTheory.T.mass_class_eq_weight_count_alt ((zOf Y).M p) (hOK p) (locH (zOf Y) p) D.R.rS D.R.k (Fm.FP p) hk
      (rank_Vp p) (hRel p) (Fm.R p) (Fm.d0 p) _ _ hN hN' (Y0 p) (clsLoc ((zOf Y).M p) (Y0 p)) rfl hZc
      ⟨dd p hp, tt p hp, htt p hp, hcls p hp⟩
    exact ⟨wp, h0, h1, h2⟩

  have hTu : ((Tu D u : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (D.mem u).A.T_prime.ne_zero
  have fc := GlobalTheory.T.unitriangularChange_rationalFlag_iff_rationalUnipotent D (lf D (X.Fu u)) hTu
  have hTri1 : Tri D.host.E (frame (lf D (X.Fu u))) (frame F) := (fc.2 F).2 hFn
  obtain ⟨m, hm, hGm⟩ := (fc.2 G).1 (tri_trans _ _ _ _ _ _ hTri1 hStd.1)
  have hmI : m ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := hm.1
  have hmI' : m⁻¹ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := inv_mem hmI
  obtain ⟨hfr, hzt, hz⟩ := mapLF_frame D G'' m⁻¹ hmI'
  have hG''m : ∀ a, frame G'' a = m (frame (Formalism.L2.SG.TermOp.mapLF m⁻¹ G'') a) := by
    intro a
    rw [hfr a]
    exact (DFunLike.congr_fun (mul_inv_cancel m) (frame G'' a)).symm
  have hzt' : (Formalism.L2.SG.TermOp.mapLF m⁻¹ G'').zt = (Formalism.L2.SG.TermOp.mapLF m⁻¹ G'').fl.z := by
    rw [hzt, hz, hStd.2.2.2.1]
  obtain ⟨A, hA, hcA⟩ := hStd.1
  obtain ⟨A', hA', hcA'⟩ := hStd.2.1
  have hZG := zhat_chg D F G F' G'' A A' hcA hcA'
  have hZiso : ZhatL G G'' = ZhatL (lf D (X.Fu u)) (Formalism.L2.SG.TermOp.mapLF m⁻¹ G'') :=
    zhat_isom D _ G _ G'' m hmI hGm hG''m
  refine ⟨w, Formalism.L2.SG.TermOp.mapLF m⁻¹ G'', hw, hzt', ?_, ?_, ?_⟩
  · have e : Gval (lf D (X.Fu u)) (Formalism.L2.SG.TermOp.mapLF m⁻¹ G'') = Gval G G'' := by
      have h' : Formalism.MainNotions.S.Zhat (lf D (X.Fu u)).fl (Formalism.L2.SG.TermOp.mapLF m⁻¹ G'').fl = Formalism.MainNotions.S.Zhat G.fl G''.fl :=
        hZiso.symm
      unfold Gval Formalism.MainNotions.S.Gflag Formalism.MainNotions.S.Dl
      rw [h']
      rfl
    rw [e, GlobalTheory.T.flagPairValue_invariant_unitriangularChange D F G F' G'' A A' hA hA' hZG]
    exact hTP
  · rw [← hZiso, hZG]
    refine cell_chg _ _ _ w ?_ hA' hZw
    intro i j
    refine ⟨fun hij => ?_, fun hij => ?_⟩
    · simp [Matrix.map_apply, Matrix.transpose_apply, hA.1 j i hij]
    · subst hij
      simp [Matrix.map_apply, Matrix.transpose_apply, hA.2 i]
  · intro s hs
    obtain ⟨s', hs', hsum⟩ := GlobalTheory.T.glueUnimodularLatticeReps_move_isometry_frames D _ _ (lf D (X.Fu u)) G (Formalism.L2.SG.TermOp.mapLF m⁻¹ G'') G'' m hmI hGm
      hG''m s hs
    have hcnt := GlobalTheory.T.weighted_count_glued_lattices_eq_mass_mul_local D (zOf Y) Fm.FP u u' F G F' G'' Fm.P Fm.d0 hk hBase hStd hTP Fm.R Fm.V0 hV0.le hML s' hs'
    choose! wp hwp0 hwpH hwpE using hlocw
    have hglue : glueSum G G'' s' = Fm.V0 * ∏ p ∈ Fm.P, (locSum G G'' p (Fm.R p) (Fm.d0 p)).toReal := by
      have hg0 : 0 ≤ glueSum G G'' s' := Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
      have h := congrArg ENNReal.toReal hcnt
      rwa [ENNReal.toReal_ofReal hg0, ENNReal.toReal_mul, ENNReal.toReal_ofReal hV0.le, ENNReal.toReal_prod] at h
    have hng : ∀ p ∈ Fm.P, Fm.ngenL p = wp p * (locSum G G'' p (Fm.R p) (Fm.d0 p)).toReal := by
      intro p hp
      rw [(hloc p hp).1, hwpE p hp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hwp0 p hp).le]
    have hle : Fm.toL.ngenTot ≤ Fm.toL.Htot ^ (3 * (D.R.rS + 1) ^ 2) *
        glueSum (lf D (X.Fu u)) (Formalism.L2.SG.TermOp.mapLF m⁻¹ G'') s := by
      rw [← hsum]
      refine le_of_le_of_eq ?_ (congrArg _ hglue.symm)
      show Fm.V0 * ∏ p : {p // p ∈ Fm.P}, Fm.ngenL p.1 ≤
        (∏ p : {p // p ∈ Fm.P}, (Fm.FP p.1).Hp) ^ (3 * (D.R.rS + 1) ^ 2) * _
      rw [← Finset.prod_pow, Finset.prod_coe_sort Fm.P (fun p => Fm.ngenL p),
        Finset.prod_coe_sort Fm.P (fun p => (Fm.FP p).Hp ^ (3 * (D.R.rS + 1) ^ 2)), Finset.prod_congr rfl hng]
      calc Fm.V0 * ∏ p ∈ Fm.P, (wp p * (locSum G G'' p (Fm.R p) (Fm.d0 p)).toReal)
          ≤ Fm.V0 * ∏ p ∈ Fm.P, ((Fm.FP p).Hp ^ (3 * (D.R.rS + 1) ^ 2) *
              (locSum G G'' p (Fm.R p) (Fm.d0 p)).toReal) := by
            refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)) hV0.le
            · exact mul_nonneg (hwp0 p hp).le ENNReal.toReal_nonneg
            · exact mul_le_mul_of_nonneg_right (hwpH p hp) ENNReal.toReal_nonneg
        _ = _ := by rw [Finset.prod_mul_distrib]; ring
    refine ⟨?_, hle⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [glueSum, Finset.sum_empty, mul_zero] at hle
    linarith
end GlobalTheory.GenMassBound
