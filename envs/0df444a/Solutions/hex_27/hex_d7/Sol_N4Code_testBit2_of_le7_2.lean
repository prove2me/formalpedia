-- Prove2me | solution 2 for N4Code.testBit2_of_le7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:20:16.601175+00:00
-- url     : https://prove2.me/submissions/e4d56434-3d65-4828-87c9-b3cf2e202bec

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
theorem solution (n : ℕ) (hn : n ≤ 7) :
    (n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) ↔ n.testBit 2 = true := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold n.testBit; try unfold true; first | tauto | simp_all | grind | aesop)
