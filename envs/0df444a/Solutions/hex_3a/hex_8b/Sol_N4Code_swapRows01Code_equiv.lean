-- Prove2me | solution 1 for N4Code.swapRows01Code_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:12:35.25271+00:00
-- url     : https://prove2.me/submissions/fbaec421-3110-4b77-b331-5c55e4831b17

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) : Equivalent C (swapRows01Code C) := by
  refine ⟨swap01, Equiv.refl (Fin n), swapFlip01 C, ?_⟩
  intro t
  rfl
end N4Code
