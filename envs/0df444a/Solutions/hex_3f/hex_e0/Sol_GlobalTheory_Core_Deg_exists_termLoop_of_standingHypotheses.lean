-- Prove2me | solution 1 for GlobalTheory.Core.Deg.exists_termLoop_of_standingHypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T11:18:17.021453+00:00
-- url     : https://prove2.me/submissions/0740fb5d-4b7b-4a91-8251-83324e5ee0cd

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
import Definitions.hex_94.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopEvaluationThresholdZero
import Definitions.hex_bc.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DegenerateConstant
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DiscreteSeriesDegreeBound
import Definitions.hex_e4.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyStatementOfAbsAndVandermonde
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Definitions.hex_80.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagSmall
import Definitions.hex_26.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FinrankLeRankOnAdd
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_73.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ExpQuarterMulExpQuarterLeTwo
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BesselFormsTrivialNeBot
import Definitions.hex_a4.hex_09.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__AutomorphicFormsFiniteUnitaryIff_abc7d3351fe22086
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_StepLocGenPinnedGP
import Definitions.hex_07.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqNml
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_2d.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataChoiceLeaves
import Definitions.hex_12.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpUnifPOf
import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_ea.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBChain
import Definitions.hex_fe.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopRowSB
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_e1.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBPin
import Definitions.hex_94.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBTheta
import Definitions.hex_ca.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_IsLowUnitHBaseVector
import Definitions.hex_6f.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselOfWPf
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_54.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RMeasExAll
import Definitions.hex_b9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeUnipotentIntegralNormalisedHaarStatement
import Definitions.hex_26.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalBesselJFactorAllWordsOfGapStatement
import Definitions.hex_bc.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMultiplicityOneLargeGapAndWhittakerBessel
import Definitions.hex_af.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefWeightedLocUncond
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstFactDecLow
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserCovolumeRelevantTermLeHeightPowStatement
import Definitions.hex_ed.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTermLoopOfStandingHypotheses
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_43.hex_44.Thm_Formalism_L2_SG_LocWSOf_goodS_of
import Theorems.hex_24.hex_0c.Thm_Formalism_L2_SG_LocWSOf_goodW_of
import Theorems.hex_33.hex_8e.Thm_Formalism_L2_SG_LoopsTies_tiesAt
import Theorems.hex_81.hex_76.Thm_Formalism_L2_SG_Pf_FibreCounting_AmpFibreConst_holds
import Theorems.hex_d0.hex_8f.Thm_Formalism_L2_SG_Pf_FibreCounting_FibreCount_holds
import Theorems.hex_d1.hex_03.Thm_Formalism_L2_SG_Pf_LocF_locFactor_holds
import Theorems.hex_12.hex_f2.Thm_Formalism_L2_SG_Pf_LoopBCovN_covN_pos
import Theorems.hex_f8.hex_81.Thm_Formalism_L2_SG_Pf_LoopBCovN_covWinN_of
import Theorems.hex_34.hex_68.Thm_Formalism_L2_SG_Pf_LoopBCovN_eN_le
import Theorems.hex_4b.hex_59.Thm_Formalism_L2_SG_Pf_LoopBCovN_rdE_ge_one
import Theorems.hex_50.hex_9f.Thm_Formalism_L2_SG_Pf_LoopBFrame_frameChangeC_holds
import Theorems.hex_94.hex_51.Thm_Formalism_L2_SG_Pf_LoopBPin_covolPos_holds
import Theorems.hex_6e.hex_5d.Thm_Formalism_L2_SG_Pf_LoopBPin_pinAll_holds
import Theorems.hex_6f.hex_6a.Thm_Formalism_L2_SG_Pf_LoopBTheta_normWin_one
import Theorems.hex_50.hex_06.Thm_Formalism_L2_SG_Pf_WittFlags_RowRepsIso_holds
import Theorems.hex_45.hex_86.Thm_Formalism_L2_SG_Pf_WittFlags_WRowPin_holds
import Theorems.hex_55.hex_6b.Thm_Formalism_L2_SG_Pf_choiceExists
import Theorems.hex_ae.hex_be.Thm_Formalism_L2_SG_Pf_colsTypeTr
import Theorems.hex_6f.hex_b7.Thm_Formalism_L2_SG_Pf_dsTr
import Theorems.hex_86.hex_a3.Thm_Formalism_L2_SG_Pf_goodSRest_all
import Theorems.hex_e3.hex_94.Thm_Formalism_L2_SG_Pf_haarTr
import Theorems.hex_ba.hex_d2.Thm_Formalism_L2_SG_Pf_wuBesselOfLoc_all
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_61.hex_7e.Thm_Formalism_L2_SG_ThmSOwn_gap_hypothesis_of_hypotheses
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c5.hex_0b.Thm_Formalism_MainNotions_S_log_scb
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_LoopV_Cover_Deep_trans
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_fe.hex_09.Thm_GlobalTheory_RMeasAll_rMeasEx_all
import Theorems.hex_7f.hex_7e.Thm_GlobalTheory_T_covolume_unipotentIntegral_normalisedHaar
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_T_localBesselJFactor_all_words_of_gap
import Theorems.hex_15.hex_d8.Thm_GlobalTheory_uniqGap_and_besselOfW
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_dd.hex_9f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_TermPtsTie_of_a6fb0c41b577
import Theorems.hex_e6.hex_ab.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rdE_pos_8f9811e1bb0f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf GlobalTheory.Core.Deg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Core.Deg
theorem _root_.solution : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (hF : FinX Y) (hI : SIso D.s (sOf hF)) (u : D.what₂.Word) (C' Cl Cg cb Cu cT CT : ℝ), 29 ≤ C' → 72 ≤ Cl → Ties D → StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT → ConcTie X Y → ∃ (W : WittDat X) (H : TieHyp W hI) (Am : AmpDat X) (hV : PvalForm W hI Am) (Z : LoopTie D large₂ (termTieOf W hI H Am hV) u u 1), TieAt hF hI large₂ u (termTieOf W hI H Am hV) Z ∧ ∀ t, Z.volR t = Formalism.L2.SG.LoopTerm.volRC hI t := by
  intro D large₂ X Y hF hI u C' Cl Cg cb Cu cT CT hC' hCl hT hS hCT
  haveI : Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow := ⟨GlobalTheory.DecTransport.decLow_main⟩
  haveI : Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc := ⟨GlobalTheory.Sloc.CoefWeighted.coefWeightedLoc_uncond⟩
  have hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D := Formalism.L2.SG.ThmSOwn.gap_hypothesis_of_hypotheses hS (by linarith) hC'
  have hWD : Formalism.L2.SG.WuDecay.WuDecay X := hCT.2.2.2.2.1
  haveI : Nonempty D.what₂.Word := ⟨u⟩
  obtain ⟨C⟩ := Formalism.L2.SG.Pf.choiceExists X 1 one_pos
  have hB : Formalism.L2.SG.LocWSOf.WuBessel C := Formalism.L2.SG.Pf.wuBesselOfLoc_all C hG GlobalTheory.uniqGap_and_besselOfW.2
    (Formalism.L2.SG.Pf.LocF.locFactor_holds hG C) (fun τ => Formalism.L2.SG.Pf.dsTr C τ) (fun τ => Formalism.L2.SG.Pf.haarTr C τ)
    (fun w τ => Formalism.L2.SG.Pf.colsTypeTr C w τ)
  have hW : ∀ τ, GoodW D τ u u 1 (Formalism.L2.SG.LocWSOf.locW C u u τ) := fun τ =>
    Formalism.L2.SG.LocWSOf.goodW_of C u u τ (Formalism.L2.SG.Pf.colsTypeTr C u τ) (Formalism.L2.SG.Pf.colsTypeTr C u τ)
      (Formalism.L2.SG.Pf.zTr C u τ) (Formalism.L2.SG.Pf.zTr C u τ) (Formalism.L2.SG.Pf.haarTr C τ)
  have hSS : ∀ τ, GoodS D (lamD D τ) (Formalism.L2.SG.LocWSOf.locS hB u u τ) := fun τ =>
    Formalism.L2.SG.LocWSOf.goodS_of hB u u τ (Formalism.L2.SG.Pf.goodSRest_all hG hT.dsig_tie hB u u τ)
  have hwin : normWin D large₂ 1 1 := Formalism.L2.SG.Pf.LoopBTheta.normWin_one large₂ zero_le_one
  have hCF : Formalism.L2.SG.Pf.LoopBCovN.CovNFormula := GlobalTheory.T.covolume_unipotentIntegral_normalisedHaar
  have hup : Formalism.L2.SG.Pf.LoopBCovN.eN D * Real.log (2 * D.host.v) ≤
      1 * (D.R.m : ℝ) ^ 2 * Real.log large₂.sc.b := by
    have h2v : 2 * D.host.v = D.host.rdE := by unfold Formalism.BasicNotions.Host.v; ring
    have hrd : Real.log D.host.rdE ≤ large₂.sc.L / Cl := hS.2.2.2.2.2.2.2.2.2.2.1
    have hv0 : 0 ≤ Real.log (2 * D.host.v) := Real.log_nonneg (Formalism.L2.SG.Pf.LoopBCovN.rdE_ge_one D)
    have he := Formalism.L2.SG.Pf.LoopBCovN.eN_le D
    have he0 : 0 ≤ Formalism.L2.SG.Pf.LoopBCovN.eN D := by unfold Formalism.L2.SG.Pf.LoopBCovN.eN; positivity
    rw [Formalism.MainNotions.S.log_scb large₂, h2v]
    rw [h2v] at hv0
    have hCl0 : (0 : ℝ) < Cl := by linarith
    have hL0 : 0 ≤ large₂.sc.L := by
      by_contra hneg
      push_neg at hneg
      have : large₂.sc.L / Cl < 0 := div_neg_of_neg_of_pos hneg hCl0
      linarith
    have h72 : large₂.sc.L / Cl ≤ large₂.sc.L / 72 := div_le_div_of_nonneg_left hL0 (by norm_num) hCl
    have hm0 : 0 ≤ (D.R.m : ℝ) ^ 2 := sq_nonneg _
    calc Formalism.L2.SG.Pf.LoopBCovN.eN D * Real.log D.host.rdE ≤ ((D.R.m : ℝ) ^ 2 / 2) * (large₂.sc.L / 72) :=
          mul_le_mul he (hrd.trans h72) hv0 (by positivity)
      _ ≤ 1 * (D.R.m : ℝ) ^ 2 * large₂.sc.L := by nlinarith
  have hFE := Formalism.L2.SG.LoopsFinal.frameEqvInj_of (Formalism.L2.SG.LoopsTies.wOf X) hI (Formalism.L2.SG.LoopsTies.hOf X Y hF hI)
    (Formalism.L2.SG.LoopsTies.aOfW X Y hF hI hWD) (Formalism.L2.SG.LoopsTies.hvOfW X Y hF hI hWD)
    (Formalism.L2.SG.Pf.LoopBFrame.frameChangeC_holds _ _ _ hF hI _) u u
  have hti := Formalism.L2.SG.LoopsTies.tiesAt X Y hF hI hWD u u
  refine ⟨Formalism.L2.SG.LoopsTies.wOf X, Formalism.L2.SG.LoopsTies.hOf X Y hF hI, Formalism.L2.SG.LoopsTies.aOfW X Y hF hI hWD,
    Formalism.L2.SG.LoopsTies.hvOfW X Y hF hI hWD,
    Formalism.L2.SG.LoopTieOf.loopTieOfParts
      (Formalism.L2.SG.LoopTieOf.loopRowsOf (Formalism.L2.SG.LoopsTies.wOf X) hI (Formalism.L2.SG.LoopsTies.hOf X Y hF hI)
        (Formalism.L2.SG.LoopsTies.aOfW X Y hF hI hWD) (Formalism.L2.SG.LoopsTies.hvOfW X Y hF hI hWD)
        (Formalism.L2.SG.Pf.WittFlags.RowRepsIso_holds D) u u hFE)
      (Formalism.L2.SG.LoopTerm.locB large₂ 1 C hB u u hwin hW hSS)
      (Formalism.L2.SG.LoopTerm.loopTermOfN (Formalism.L2.SG.LoopsTies.wOf X) hI (Formalism.L2.SG.LoopsTies.hOf X Y hF hI)
        (Formalism.L2.SG.LoopsTies.aOfW X Y hF hI hWD) (Formalism.L2.SG.LoopsTies.hvOfW X Y hF hI hWD) large₂ 1 C hB u u hwin hW hSS
        (GlobalTheory.RMeasAll.rMeasEx_all D X Y hF hI C u u hW)
        (Formalism.L2.SG.Pf.LoopBPin.pinAll_holds u u) (Formalism.L2.SG.Pf.LoopBPin.covolPos_holds u u)
        (GlobalTheory.T.localBesselJFactor_all_words_of_gap D X Y hF hI C hB u u hG)
        (Formalism.L2.SG.Pf.LoopBCovN.covN_pos hCF one_pos C u u)
        (Formalism.L2.SG.Pf.LoopBCovN.covWinN_of hCF C large₂ zero_le_one hup u u) hwin), ?_, fun t => rfl⟩
  exact ⟨Formalism.L2.SG.LoopsFinal.jtPin_of _ hI _ _ _ (Formalism.L2.SG.Pf.FibreCounting.AmpFibreConst_holds Y),
    Formalism.L2.SG.Pf.WittFlags.WRowPin_holds hF hI _ _ _ _,
    Formalism.L2.SG.Pf.FibreCounting.FibreCount_holds Y,
    Formalism.MainNotions.BridgeLemma₂.rows_TermPtsTie_of _ (Formalism.MainNotions.BridgeLemma₂.rows_rdE_pos D) hti.1,
    hti.2.1, hti.2.2, fun t t' hL hE => hFE t t' hL hE⟩
end GlobalTheory.Core.Deg
