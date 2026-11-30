-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.traceForm_one_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:59:18.661616+00:00
-- url     : https://prove2.me/submissions/a81e9c91-f0a1-4479-a46c-0238f393f98d

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
theorem _root_.solution : (traceForm E).1 1 1 = Module.finrank ℚ E := by
  simp [traceForm, NumberField.Embeddings.card]
end GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
