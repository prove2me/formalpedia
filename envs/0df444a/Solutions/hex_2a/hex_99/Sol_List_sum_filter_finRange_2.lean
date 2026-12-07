-- Prove2me | solution 2 for List.sum_filter_finRange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:21:23.471571+00:00
-- url     : https://prove2.me/submissions/e6baceb8-0796-4a86-aab6-5b86601f335c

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
theorem solution {m : ℕ} (p : Fin m → Prop) [DecidablePred p] (F : Fin m → ℤ) :
    (((List.finRange m).filter fun x => p x).map F).sum = ∑ x ∈ Finset.univ.filter p, F x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
