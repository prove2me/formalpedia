-- Prove2me | Definitions.hex_95.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowAnalyticFactsOfFourSteps
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowAnalyticFactsOfFourSteps
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:15:04.140976+00:00
-- url     : https://prove2.me/theorems/9552ff72-2514-5652-be69-f9bb7069d9f0
-- title:
--   Row Analytic Facts Of Four Steps
-- statement:
--   Definitions and structural lemmas for Row Analytic Facts Of Four Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowAnalyticFactsOfFourSteps.lean

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  GlobalTheory.NGRow
namespace GlobalTheory.NGRow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.NGRow


