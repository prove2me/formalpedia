-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Q_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:33.174984+00:00
-- url     : https://prove2.me/submissions/35b087d2-d5b1-4e5e-b4df-41e73ec05605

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
theorem _root_.solution (x x' y : Fin n → ℂ) : Q (x + x') y = Q x y + Q x' y := by
  unfold Q; rw [add_vecMulVec, vecMulVec_add]; abel
end GlobalTheory.SymSqForm
