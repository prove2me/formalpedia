-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Q_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:40.828646+00:00
-- url     : https://prove2.me/submissions/af4c6fe6-72ae-4595-bb20-ff0a8c58e581

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_02.hex_66.Thm_GlobalTheory_SymSqForm_Q_comm
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_SymSqForm_Q_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}
namespace GlobalTheory.SymSqForm
theorem _root_.solution (x y y' : Fin n → ℂ) : Q x (y + y') = Q x y + Q x y' := by
  rw [Q_comm, Q_add_left, Q_comm y, Q_comm y']
end GlobalTheory.SymSqForm
