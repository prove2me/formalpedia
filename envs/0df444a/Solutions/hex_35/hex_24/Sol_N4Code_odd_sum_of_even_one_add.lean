-- Prove2me | solution 1 for N4Code.odd_sum_of_even_one_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:40.356449+00:00
-- url     : https://prove2.me/submissions/0ad675a1-d683-4a64-bf59-a2712e0d07d6

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {a b : ℕ} (h : Even (1 + a + b)) : Odd (a + b) := by
  rw [Nat.add_assoc] at h
  have hiff := (Nat.even_add' (m := 1) (n := a + b)).mp h
  exact hiff.mp odd_one
end N4Code
