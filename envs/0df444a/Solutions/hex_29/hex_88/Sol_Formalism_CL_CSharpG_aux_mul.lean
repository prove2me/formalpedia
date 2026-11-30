-- Prove2me | solution 1 for Formalism.CL.CSharpG.aux_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:41:29.811317+00:00
-- url     : https://prove2.me/submissions/573dc087-0cdc-47aa-ab90-0484cf6b1067

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution (n Q : ℕ) (hn : 1 ≤ n) : n * Q = (n - 1) * Q + Q := by
  cases n with
  | zero => omega
  | succ n => simp [Nat.succ_mul]
end Formalism.CL.CSharpG
