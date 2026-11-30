-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.counting_statement_small_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:44:50.828485+00:00
-- url     : https://prove2.me/submissions/22115e04-ab7a-4c47-93b5-8a61e2825a4b

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_da.hex_79.Thm_Formalism_MainNotions_G_CountingStatementReduction_meanKapT_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Cc C : ℝ) (X : flipOneThree.Inst)
    (hY : X.L.Y ≤ C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁) : Conclusion1 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X := by
  intro hH
  have h1 : (1 : ℝ) ≤ X.L.Y := hH.1.1
  refine (meanKapT_le_one C0 CE1 CE2 X _).trans ?_
  rw [le_div_iff₀ (by linarith), one_mul]
  exact hY
end Formalism.MainNotions.G.CountingStatementReduction
