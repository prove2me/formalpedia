-- Prove2me | solution 1 for N4Code.linear_univ_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:17:17.425905+00:00
-- url     : https://prove2.me/submissions/95df488c-9b66-4125-ac5d-78bdb7a6e689

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_fd.hex_f0.Thm_N4Code_linear_col_type

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} :
    (Finset.univ : Finset (Fin (n3 + n5 + n6))) =
      fiber (linearCode n3 n5 n6) 3 ∪ fiber (linearCode n3 n5 n6) 5 ∪
        fiber (linearCode n3 n5 n6) 6 := by
  ext t
  constructor
  · intro _
    rcases linear_col_type (n3 := n3) (n5 := n5) (n6 := n6) t with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [fiber, h]))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [fiber, h]))
    · exact Finset.mem_union_right _ (by simp [fiber, h])
  · intro ht
    simp
end N4Code
