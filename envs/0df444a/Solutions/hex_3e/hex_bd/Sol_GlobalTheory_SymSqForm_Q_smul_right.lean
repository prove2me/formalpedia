-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Q_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:44:57.981626+00:00
-- url     : https://prove2.me/submissions/f02e254b-7347-465a-94c2-6e1a1eb5fd4b

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_02.hex_66.Thm_GlobalTheory_SymSqForm_Q_comm
import Theorems.hex_eb.hex_c7.Thm_GlobalTheory_SymSqForm_Q_smul_left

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
theorem _root_.solution (a : ℂ) (x y : Fin n → ℂ) : Q x (a • y) = a • Q x y := by
  rw [Q_comm, Q_smul_left, Q_comm]
end GlobalTheory.SymSqForm
