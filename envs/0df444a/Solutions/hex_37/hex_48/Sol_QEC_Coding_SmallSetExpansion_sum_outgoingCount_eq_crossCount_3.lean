-- Prove2me | solution 3 for QEC.Coding.SmallSetExpansion.sum_outgoingCount_eq_crossCount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:16.765194+00:00
-- url     : https://prove2.me/submissions/a94897e2-0e8f-4417-bd68-de67371f3af1

import Definitions.hex_9e.hex_96.Def_QEC_Coding_ExpanderCodes_SmallSetExpansion
import Mathlib.Data.Nat.Log
import Definitions.hex_2a.hex_c2.Def_QEC_Coding_ExpanderCodes_SmallSetExpansionSquare
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.SmallSetExpansion
universe u
variable {V : Type u}
theorem solution
    (M : WeightedGraph V) (A T : Finset V) :
    (∑ x ∈ A, outgoingCount M T x) = crossCount M A T := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold outgoingCount; try unfold crossCount; first | rfl | ring | abel | norm_num | simp_all | grind)
