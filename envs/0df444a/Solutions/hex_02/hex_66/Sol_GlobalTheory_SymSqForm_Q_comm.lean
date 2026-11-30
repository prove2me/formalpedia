-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Q_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:33:48.789232+00:00
-- url     : https://prove2.me/submissions/a63102e5-9175-4df7-8f7e-0c345bea291e

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace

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
theorem _root_.solution (x y : Fin n → ℂ) : Q x y = Q y x := by unfold Q; rw [add_comm]
end GlobalTheory.SymSqForm
