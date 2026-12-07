-- Prove2me | solution 2 for List.getD_drop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:49.98448+00:00
-- url     : https://prove2.me/submissions/c206171f-2a21-4289-9caf-519cc50a4a4a

module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Count
public import Definitions.hex_a0.hex_04.Def_Submission_ThreeSumApsp_Util_List
set_option autoImplicit false
public section
open List
variable {α β : Type*}
theorem solution (l : List α) (a j : ℕ) (d : α) : (l.drop a).getD j d = l.getD (a + j) d := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
