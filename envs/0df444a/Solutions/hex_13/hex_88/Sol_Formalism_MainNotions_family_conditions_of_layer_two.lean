-- Prove2me | solution 1 for Formalism.MainNotions.family_conditions_of_layer_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:37:40.318919+00:00
-- url     : https://prove2.me/submissions/3c87cbb3-91e8-4450-855e-668acf7c72e9

import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_4a.hex_e2.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkGLOBAL7Tied4
import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_6b.hex_ae.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_DivisionRationalLattice
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_0e.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PStmtFree
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_82.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfIndependence
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_aa.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeLineRamifiedFormula
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop
import Definitions.hex_85.hex_e9.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkTied
import Theorems.hex_af.hex_a7.Thm_Formalism_MainNotions_stabF
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_46.hex_66.Thm_Formalism_MainNotions_RT_volTie_of_realTied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
variable {eps : ℝ}
namespace Formalism.MainNotions
theorem _root_.solution (Fm : FamP eps) (h : RealPlaceSecondLayerConditions Fm) : flipTwoThree.fam0 Fm StandardLattice.VolTie ∧ tCVTies Fm ∧ FamU Fm ConcreteFormsLevelZero := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, hs⟩ := stabF Fm
  refine ⟨⟨a, fun x hx _ i => volTie_of_realTied _ (h x hx i).1⟩,
    ⟨max (max a b) (Fm.x1 + 1), fun x hx i => ?_⟩,
    ⟨max a b, fun x hx hx1 i u _ => ?_⟩⟩
  · have ea : a ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have eb : b ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have e1 : Fm.x1 < x := by have := le_trans (le_max_right (max a b) (Fm.x1 + 1)) hx; linarith
    obtain ⟨C, -⟩ := (h x ea i).2
    exact ⟨⟨C⟩, hs x eb e1 i⟩
  · obtain ⟨C, hC⟩ := (h x (le_trans (le_max_left _ _) hx) i).2
    exact ⟨⟨_, _, C.forms u, hC u⟩, hs x (le_trans (le_max_right _ _) hx) hx1 i u⟩
end Formalism.MainNotions
