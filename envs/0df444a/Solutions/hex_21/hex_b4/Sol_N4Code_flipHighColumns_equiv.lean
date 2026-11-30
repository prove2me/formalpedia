-- Prove2me | solution 1 for N4Code.flipHighColumns_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:49.177173+00:00
-- url     : https://prove2.me/submissions/3e6bc03b-50cd-405c-a347-97cfbfb9c6ec

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) : Equivalent C (flipHighColumns C) := by
  refine ⟨Equiv.refl (Fin 4), Equiv.refl (Fin n), fun t => decide (7 < colVal (C t)), ?_⟩
  intro t
  rfl
end N4Code
