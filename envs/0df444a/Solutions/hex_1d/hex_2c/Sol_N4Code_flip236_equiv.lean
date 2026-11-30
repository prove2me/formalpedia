-- Prove2me | solution 1 for N4Code.flip236_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:41.309201+00:00
-- url     : https://prove2.me/submissions/046ebdfa-6834-4a56-aae9-ff95634e07cb

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) : Equivalent C (flip236 C) := by
  refine ⟨Equiv.refl (Fin 4), Equiv.refl (Fin n),
    fun t => colVal (C t) = 2 ∨ colVal (C t) = 3 ∨ colVal (C t) = 6, ?_⟩
  intro t
  simp [flip236]
  rfl
end N4Code
