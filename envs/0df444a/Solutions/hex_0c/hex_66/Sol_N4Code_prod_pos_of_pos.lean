-- Prove2me | solution 1 for N4Code.prod_pos_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:34.173347+00:00
-- url     : https://prove2.me/submissions/52016ffc-ac7a-4569-b3b7-11082ce7c278

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (n : ℕ) (r : ℕ → ℚ) (h : ∀ j, j < n → 0 < r j) :
    0 < ∏ j ∈ Finset.range n, r j := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ]
      exact mul_pos (ih (fun j hj => h j (by omega))) (h n (by omega))
end N4Code
