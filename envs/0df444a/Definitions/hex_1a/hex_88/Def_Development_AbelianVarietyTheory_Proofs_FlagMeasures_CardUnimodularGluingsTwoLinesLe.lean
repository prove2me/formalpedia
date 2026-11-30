-- Prove2me | Definitions.hex_1a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardUnimodularGluingsTwoLinesLe
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardUnimodularGluingsTwoLinesLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:43:46.261847+00:00
-- url     : https://prove2.me/theorems/1a88fbea-c71a-5a46-9a8b-f8fa8ef5ba81
-- title:
--   Card Unimodular Gluings Two Lines Le
-- statement:
--   Definitions and structural lemmas for Card Unimodular Gluings Two Lines Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardUnimodularGluingsTwoLinesLe.lean

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.GlueLines
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
end GlobalTheory.GlueLines


