-- Prove2me | solution 2 for GlobalTheory.FamDlGap.ptDl_along_family_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:54:39.329301+00:00
-- url     : https://prove2.me/submissions/cb388341-1748-4a60-88f4-a7ef5d77d4b4

import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Mathlib
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorLineUnitAmplitudesLargeGapsStatement
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizesLargeOfPowerBounds
import Definitions.hex_c8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKF0IffGapIn
import Definitions.hex_48.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_CellConvergence
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PtDlAlongFamilyGap
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2a.hex_7c.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_cell_convergence
import Theorems.hex_46.hex_bb.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_cell_convergence
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_03.hex_72.Thm_GlobalTheory_NoPr_Model_ampKF0_holds
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_NoPr_Model_ampKF0_iff_gapIn
import Theorems.hex_6e.hex_ed.Thm_GlobalTheory_T_leadingMinor_line_unitAmplitudes_largeGaps
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_family_sizes_eventually_large


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.FamDlGap
namespace GlobalTheory.FamDlGap
theorem _root_.solution : Formalism.HermitianLatticesTheory.SiegelMassRatio → GlobalTheory.GapIn.Hyp → BpJoin.ThmBpDS → ∀ Cg cb Cu cT CT C0 C1 : ℝ, ∃ C thr : ℝ, ∀ (eps : ℝ) (Fm : FamP eps), thr ≤ sC' Fm → thr ≤ sCl Fm → PX.RanksF Fm C0 Cg cb Cu cT CT → ∀ Cn : ℝ, OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlusBranching.adm2 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn C1 C := by
  intro _ hH _ Cg cb Cu cT CT C0 C1
  have hA : GlobalTheory.GapIn.AmpKF0 := GlobalTheory.NoPr.Model.ampKF0_iff_gapIn.mp GlobalTheory.NoPr.Model.ampKF0_holds
  have hCC : GlobalTheory.CellAmp.CellConv := Formalism.MainNotions.S.Pv.AmpDDPf.cell_convergence
  obtain ⟨C, hC⟩ := GlobalTheory.T.leadingMinor_line_unitAmplitudes_largeGaps hH hA hCC Cg cb Cu cT CT C0 C1
  refine ⟨C, 1000, fun eps Fm _ hCl _ Cn => ?_⟩
  obtain ⟨m₀, hm⟩ := hC Cn
  obtain ⟨x0, hx0⟩ := GlobalTheory.family_sizes_eventually_large eps Fm (max m₀ 1)
  refine ⟨x0, fun x hx i => ?_⟩
  obtain ⟨-, hm1, -, -, hrd, -⟩ := hx0 x hx i
  have hmm : m₀ ≤ ((Fm.D x i).R.m : ℝ) := (le_max_left _ _).trans hm1
  have hm1' : (1 : ℝ) ≤ ((Fm.D x i).R.m : ℝ) := (le_max_right _ _).trans hm1
  have hbig : GlobalTheory.Amp.Big (Fm.D x i) (Fm.L x i) (sCl Fm) m₀ :=
    ⟨hrd, by nlinarith, hmm⟩
  intro hH0
  exact hm (Fm.D x i) (Fm.L x i) (sC' Fm) (sCl Fm) hCl hbig (Fm.ties x i).cdScale_tie hH0
end GlobalTheory.FamDlGap
