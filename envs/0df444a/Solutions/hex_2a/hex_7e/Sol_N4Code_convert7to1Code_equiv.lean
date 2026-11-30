-- Prove2me | solution 1 for N4Code.convert7to1Code_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:05.489261+00:00
-- url     : https://prove2.me/submissions/313b166f-d172-426f-9ec3-70e16d5f8415

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) : Equivalent C (convert7to1Code C) := by
  refine ⟨swap03, Equiv.refl (Fin n), flip357 C, ?_⟩
  intro t
  rfl
end N4Code
