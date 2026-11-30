-- Prove2me | solution 1 for GlobalTheory.T.harrisTaylorOrder_traceForm_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:44:43.262461+00:00
-- url     : https://prove2.me/submissions/e69c3c6a-00e3-4043-9633-982e621c99f2

import Mathlib
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderTraceFormNondegenerate
import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_2e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderTraceFormNondegenerateStatement
import Theorems.hex_c5.hex_ca.Thm_GlobalTheory_HTOrderTrace_trace_order_nondeg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (x : D.O), (∀ y : D.O, LinearMap.trace ℤ D.O (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0 := by
  first | exact @GlobalTheory.HTOrderTrace.trace_order_nondeg | exact GlobalTheory.HTOrderTrace.trace_order_nondeg | (intros; apply GlobalTheory.HTOrderTrace.trace_order_nondeg <;> assumption)
end _root_.GlobalTheory.T
