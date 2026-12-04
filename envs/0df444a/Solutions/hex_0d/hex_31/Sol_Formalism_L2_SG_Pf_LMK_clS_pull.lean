-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LMK.clS_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:22:10.072503+00:00
-- url     : https://prove2.me/submissions/902949a7-497e-48fc-bf86-60678bba6cd4

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Theorems.hex_f7.hex_7e.Thm_Formalism_L2_SG_Pf_LMK_ptOfList_join_none
import Theorems.hex_d0.hex_b0.Thm_Formalism_L2_SG_Pf_LMK_hpt_of
import Theorems.hex_96.hex_d2.Thm_Formalism_L2_SG_Pf_LMK_blkN_hpt
import Theorems.hex_b1.hex_af.Thm_Formalism_L2_SG_Pf_LMK_head_prod
import Theorems.hex_f7.hex_1b.Thm_Formalism_L2_SG_Pf_LMK_blkN_pos
import Theorems.hex_c3.hex_63.Thm_Formalism_L2_SG_Pf_LMK_isPtL_of_ptOfList
import Theorems.hex_14.hex_7d.Thm_Formalism_L2_SG_Pf_LMK_krOf_join
import Theorems.hex_47.hex_15.Thm_Formalism_L2_SG_Pf_LMK_krOf_head
import Theorems.hex_a7.hex_94.Thm_Formalism_L2_SG_Pf_LMK_qf_gd
import Theorems.hex_bd.hex_16.Thm_Formalism_L2_SG_Pf_LMK_isPull_pullS
import Theorems.hex_9a.hex_f8.Thm_Formalism_L2_SG_Pf_LMK_isOut_outS
import Theorems.hex_78.hex_5c.Thm_Formalism_L2_SG_Pf_LMK_all_of_sysP
import Theorems.hex_6b.hex_a8.Thm_Formalism_L2_SG_Pf_LMK_lat_L_mem
import Theorems.hex_f4.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_LMK_lat_L__mem_3115710caf66
import Theorems.hex_f7.hex_a7.Thm_Formalism_L2_SG_Pf_LMK_krOf_none
import Theorems.hex_d6.hex_de.Thm_Formalism_L2_SG_Pf_LMK_krOf_head_none
import Theorems.hex_e3.hex_5e.Thm_Formalism_L2_SG_Pf_LMK_wt_none
import Theorems.hex_8d.hex_ac.Thm_Formalism_L2_SG_Pf_LMK_wt_some
import Theorems.hex_b4.hex_cc.Thm_Formalism_L2_SG_Pf_LMK_prod_P_Q
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a3.hex_eb.Thm_Formalism_L2_SG_DataInst_dOf_Kr
import Theorems.hex_29.hex_ea.Thm_Formalism_L2_SG_DataInst_dOf_e
import Theorems.hex_df.hex_f1.Thm_Formalism_L2_SG_DataInst_phi_pos
import Theorems.hex_7c.hex_ac.Thm_Formalism_L2_SG_Pf_LocModel_plF_nonempty
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7} {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)]
    [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.L2.SG.Pf.LMK
theorem _root_.solution (hMN : ModNorm D) {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p)
    (S : C.HidaSetting D.host.E Wp Wq) (u u' : D.what₂.Word) (hr : S.G.r = D.R.rS) (hg : S.g = Lat.gS D) {i s : ℕ}
    (hs1 : 1 ≤ s) (hsi : s ≤ i) (hir : i ≤ D.R.rS + 1) (hnt : ¬ (i = D.R.rS + 1 ∧ s = 1))
    (Y : Finset (TB.Pt D.host.E)) (hY : ∀ h ∈ Y, TB.level h = i - s) :
    ∃ (P : Type) (_ : Fintype P) (Sy : P → J.LocSys D.host.E (TB.Pt D.host.E)) (a : TB.Pt D.host.E → ℝ),
      (∀ p, ((i = D.R.rS + 1 ∧ s = 1) ∧ PB.IsTopSys (Sy p) Y false) ∨
        (¬ (i = D.R.rS + 1 ∧ s = 1) ∧ PB.IsPull (Sy p) Y s false) ∨ PB.IsOut (Sy p) Y s (i = D.R.rS + 1 ∧ s = 1)) ∧
      (∀ t t', t ≠ 0 → t' ≠ 0 → ∀ h ∈ Y, ∀ h' ∈ Y,
        (J.sysOf (dOf S δ M u u') i s).N t t' h h' = (J.scaleSys a (J.prodSys Sy)).N t t' h h') ∧
      (∀ h ∈ Y, ∀ h' ∈ Y, (J.sysOf (dOf S δ M u u') i s).B h h' = (J.scaleSys a (J.prodSys Sy)).B h h') ∧
      (J.sysOf (dOf S δ M u u') i s).L = ⨅ p, (Sy p).L ∧ (⨅ p, (Sy p).L') ≤ (J.sysOf (dOf S δ M u u') i s).L' := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + s := ⟨i - s, by omega⟩
  have hms : m + s - s = m := Nat.add_sub_cancel m s
  have hmr : m ≤ D.R.rS := by omega
  have hY' : ∀ h ∈ Y, TB.level h = m := fun h hh => (hY h hh).trans hms
  set T := (D.mem u).A.T with hT
  set T' := (D.mem u').A.T with hT'
  set X0 : Finset D.host.E := Y.biUnion fun h => scal (hpt D m h) with hX0
  have hX0' : ∀ h ∈ Y, scal (hpt D m h) ⊆ X0 := fun h hh =>
    Finset.subset_biUnion_of_mem (fun h => scal (hpt D m h)) hh
  obtain ⟨p0⟩ := LocModel.plF_nonempty D
  set P : Finset (PlF D) := insert p0 (gd_finite δ M hA X0).toFinset with hPdef
  have hP : ∀ p, p ∉ P → Gd δ M p X0 := fun p hp => by
    by_contra hn
    exact hp (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 hn))
  set Q := Qf δ M hA X0 (sgn D (m + s)) P with hQ
  have hQP : ∀ t t', Disjoint (Q t t') P := fun t t' => Finset.sdiff_disjoint
  have hPQ : ∀ t t' p, p ∉ P ∪ Q t t' → Gd δ M p (X1 X0 (sgn D (m + s)) t t') := by
    intro t t' p hp
    rw [Finset.mem_union, not_or] at hp
    exact qf_gd hA X0 _ P t t' p hp.1 hp.2
  have hX1 : ∀ t t', X0 ⊆ X1 X0 (sgn D (m + s)) t t' := fun t t' => Finset.subset_union_left
  refine ⟨Option {p // p ∈ P}, inferInstance, sysP M δ T T' (m + s) s P Q, wt D m s, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | none => exact Or.inr (Or.inr (isOut_outS hA T T' hmr Y X0 hX0' P hP _ hnt))
    | some p =>
      exact Or.inr (Or.inl ⟨hnt, isPull_pullS hA T T' (m + s) s (by omega) p.1 Y false (fun h => by simp at h)⟩)
  · intro t t' ht ht' h hh h' hh'
    simp only [J.sysOf, J.scaleSys, J.prodSys, Fintype.prod_option, dOf_Kr]
    change KrOf δ M T T' (m + s) (TB.join h s t) (TB.join h' s t') = (wt D m s h : ℂ) * (wt D m s h' : ℂ) *
      ((∏ q ∈ Q t t', (pullS M δ T T' (m + s) s q).N t t' h h') *
        ∏ x : {p // p ∈ P}, (pullS M δ T T' (m + s) s x.1).N t t' h h')
    rw [prod_P_Q (hQP t t')]
    rcases hw : ptOfList m h with _ | w
    · rw [wt_none hw, krOf_none T T' (by omega) (Or.inl (ptOfList_join_none (hY' h hh) hw t))]
      simp
    rcases hw' : ptOfList m h' with _ | w'
    · rw [wt_none hw', krOf_none T T' (by omega) (Or.inr (ptOfList_join_none (hY' h' hh') hw' t'))]
      simp
    have hXw : scal w ⊆ X1 X0 (sgn D (m + s)) t t' := by
      rw [← hpt_of hw]; exact (hX0' h hh).trans (hX1 t t')
    have hXw' : scal w' ⊆ X1 X0 (sgn D (m + s)) t t' := by
      rw [← hpt_of hw']; exact (hX0' h' hh').trans (hX1 t t')
    rw [krOf_join hMN hA T T' hs1 (by omega) hnt (hY' h hh) (hY' h' hh') hw hw' ht ht' (P ∪ Q t t') hXw hXw'
      (by simp [X1]) (by simp [X1]) (hPQ t t'), wt_some hw, wt_some hw']
    push_cast
    ring
  · intro h hh h' hh'
    simp only [J.sysOf, J.scaleSys, J.prodSys, Fintype.prod_option, dOf_Kr, dOf_e]
    change (1 + ((0 : ℝ) : ℂ)) * KrOf δ M T T' (m + s - s) h h' = (wt D m s h : ℂ) * (wt D m s h' : ℂ) *
      (1 * ∏ x : {p // p ∈ P}, (pullS M δ T T' (m + s) s x.1).B h h')
    rw [hms, Finset.prod_coe_sort P (fun p => (pullS M δ T T' (m + s) s p).B h h')]
    rcases hw : ptOfList m h with _ | w
    · rw [wt_none hw, krOf_head_none T T' m (Or.inl hw)]
      simp
    rcases hw' : ptOfList m h' with _ | w'
    · rw [wt_none hw', krOf_head_none T T' m (Or.inr hw')]
      simp
    have hXw : scal w ⊆ X0 := by rw [← hpt_of hw]; exact hX0' h hh
    have hXw' : scal w' ⊆ X0 := by rw [← hpt_of hw']; exact hX0' h' hh'
    have hB : ∀ p, (pullS M δ T T' (m + s) s p).B h h' =
        ((A5.cSize (M p).R (etaW δ T T' p w) ^ s * A5.cSize (M p).R (etaW δ T T' p w') ^ s : ℝ) : ℂ) *
          A5.Kp (M p).R (M p).psiR (etaW δ T T' p w) (etaW δ T T' p w') := by
      intro p
      simp only [pullS, J.phaseSys, J.pullSys, etaH, A5.N0]
      rw [hms, hpt_of hw, hpt_of hw']
    rw [Finset.prod_congr rfl (fun p _ => hB p), Finset.prod_mul_distrib, ← krOf_head hA T T' hmr hw hw' P hXw hXw' hP]
    have hc : ∏ p ∈ P, ((A5.cSize (M p).R (etaW δ T T' p w) ^ s * A5.cSize (M p).R (etaW δ T T' p w') ^ s : ℝ) : ℂ) =
        (((blkN D 1 h) ^ s * (blkN D 1 h') ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow,
        head_prod hMN hA T T' hmr w P hXw hP, head_prod hMN hA T T' hmr w' P hXw' hP, blkN_hpt hw, blkN_hpt hw']
    rw [hc, wt_some hw, wt_some hw']
    have p1 := phi_pos (isPtL_of_ptOfList hw)
    have p2 := phi_pos (isPtL_of_ptOfList hw')
    have b1 := blkN_pos (D := D) 1 h (fun c hc => ((isPtL_of_ptOfList hw).2 c hc).2)
    have b2 := blkN_pos (D := D) 1 h' (fun c hc => ((isPtL_of_ptOfList hw').2 c hc).2)
    have q1 : ((phi m h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p1.ne'
    have q2 : ((phi m h' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p2.ne'
    have q3 : ((blkN D 1 h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast b1.ne'
    have q4 : ((blkN D 1 h' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast b2.ne'
    push_cast
    field_simp
    ring
  · have eL : (J.sysOf (dOf S δ M u u') (m + s) s).L = J.LaB D.host.E S.g S.G.r (m + s - s + 1) s := rfl
    rw [eL]
    refine AddSubgroup.ext fun t => ?_
    exact (lat_L_mem hA S hr hg T T' hs1 (by omega) t).trans
      (all_of_sysP (f := fun j => (sysP M δ T T' (m + s) s P Q j).L)
        (g := fun p => (pullS M δ T T' (m + s) s p).L) rfl (fun _ => rfl) t).symm
  · have eL' : (J.sysOf (dOf S δ M u u') (m + s) s).L' = J.LapB D.host.E S.g S.G.r (m + s - s + 1) s := rfl
    rw [eL']
    intro x hx0
    have hx := (all_of_sysP (f := fun j => (sysP M δ T T' (m + s) s P Q j).L')
      (g := fun p => (pullS M δ T T' (m + s) s p).L') rfl (fun _ => rfl) x).1 hx0
    exact lat_L'_mem hA S hr hg T T' hs1 (by omega) x hx
end Formalism.L2.SG.Pf.LMK
