-- Prove2me | solution 1 for P2M_GlobalTheory_T_line_bundle_spreads_out__aa5a51c04945
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:04:27.790226+00:00
-- url     : https://prove2.me/submissions/c8c6580b-7b0e-42fa-a245-90b892d89037

import Mathlib
import Definitions.hex_90.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LbSpreads
import Definitions.hex_e4.hex_9a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CubeTheorem_LBSpreads
import Definitions.hex_ba.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfIsProjOverBase
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_9e.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LbSpreadsStatement
import Theorems.hex_4f.hex_70.Thm_GlobalTheory_CompanionTheory_LBLimit_lbSpreads


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.SpreadingModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.SpreadingModels.LBSpreads := by
  first | exact @GlobalTheory.CompanionTheory.LBLimit.lbSpreads | exact GlobalTheory.CompanionTheory.LBLimit.lbSpreads | (intros; apply GlobalTheory.CompanionTheory.LBLimit.lbSpreads <;> assumption)
end _root_.GlobalTheory.T
