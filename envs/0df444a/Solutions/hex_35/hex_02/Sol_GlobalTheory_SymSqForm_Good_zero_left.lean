-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Good.zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:42:42.053396+00:00
-- url     : https://prove2.me/submissions/daf75b78-fc38-4427-b52d-4c765a1579cc

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_a8.hex_5a.Thm_GlobalTheory_SymSqForm_Good_add_left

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
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}
namespace GlobalTheory.SymSqForm
namespace Good
theorem _root_.solution (hf : Good f) (W) : f 0 W = 0 := by
  have := hf.add_left 0 0 W
  simpa using this
end Good
end GlobalTheory.SymSqForm
