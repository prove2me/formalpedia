-- Prove2me | solution 2 for GlobalTheory.T.existsRowLevelWithAnalyticFacts_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:08.543841+00:00
-- url     : https://prove2.me/submissions/e5fd6ce7-6f98-4ebe-b372-5de37550b7ee

import Mathlib
import Definitions.hex_91.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRowLevelWithAnalyticFactsOfSteps
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_bb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRowLevelWithAnalyticFactsOfStepsStatement
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_NGRow_exists_row_level_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic GlobalTheory.NGRow
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : TieOfCtx → StepChoiceConstantsC → StepAnalyticP → StepAnalyticConstantsP := by
  first | exact @GlobalTheory.NGRow.exists_row_level_analytic | exact GlobalTheory.NGRow.exists_row_level_analytic | (intros; apply GlobalTheory.NGRow.exists_row_level_analytic <;> assumption)
end _root_.GlobalTheory.T
