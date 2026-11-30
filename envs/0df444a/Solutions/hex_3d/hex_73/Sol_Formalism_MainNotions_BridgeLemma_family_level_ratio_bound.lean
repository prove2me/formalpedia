-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_level_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:45:24.977491+00:00
-- url     : https://prove2.me/submissions/606d16d2-22eb-4374-ba13-1a6b117dddbc

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_76.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MassRatioFormula
import Definitions.hex_1d.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryAOfPropositionA
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Theorems.hex_a1.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_level_ratio_bound
import Theorems.hex_4f.hex_c4.Thm_Formalism_MainNotions_BridgeLemma_level_ratio_bound_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C0 Cg cb Cu cT CT C1 C2 : ℝ)
    (hC2 : C1 * (C0 * Real.exp 1) ≤ C2) (ha : LocalBesselAndTopKernel.FamilyBesselBoundFirstPart Fm C0 Cg cb Cu cT CT)
    (hb : LocalBesselAndTopKernel.TheoremThreePassage Fm C0 Cg cb Cu cT CT C1) : LocalBesselAndTopKernel.FamilyLowestKType Fm C0 Cg cb Cu cT CT C2 := by
  obtain ⟨x1, h1⟩ := ha
  obtain ⟨x2, h2⟩ := hb
  refine Exists.intro (max x1 x2) ?_
  intro x hx i hH
  have hx1 : x ≥ x1 := le_trans (le_max_left _ _) hx
  have hx2 : x ≥ x2 := le_trans (le_max_right _ _) hx
  have ha' := h1 x hx1 i hH
  have hb' := h2 x hx2 i hH
  obtain ⟨hD, -, hC0⟩ := hH
  exact level_ratio_bound_mono (level_ratio_bound (Fm.D x i) C0 C1 hD hC0 ha' hb') hC2
end Formalism.MainNotions.BridgeLemma
