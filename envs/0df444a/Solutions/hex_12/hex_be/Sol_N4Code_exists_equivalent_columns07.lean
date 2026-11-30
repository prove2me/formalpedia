-- Prove2me | solution 1 for N4Code.exists_equivalent_columns07
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:19.622716+00:00
-- url     : https://prove2.me/submissions/ab363433-a0ac-471e-94e0-0d79d3a8dd72

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_72.hex_92.Thm_N4Code_Columns07_normalize
import Theorems.hex_19.hex_7a.Thm_N4Code_Equivalent_normalize
import Theorems.hex_e2.hex_77.Thm_N4Code_even_pair


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (n : ℕ) (C : Code n) :
    ∃ C' : Code n, Equivalent C C' ∧ Columns07 C' := by
  rcases even_pair C with ⟨i, j, hij, heven⟩
  exact ⟨normalizeCode C i j, Equivalent_normalize C i j, Columns07_normalize C i j hij⟩
end N4Code
