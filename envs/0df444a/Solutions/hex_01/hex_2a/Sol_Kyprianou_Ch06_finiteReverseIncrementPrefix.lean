-- Prove2me | solution 1 for Kyprianou.Ch06.finiteReverseIncrementPrefix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:15:22.383406+00:00
-- url     : https://prove2.me/submissions/2031dfbe-84d8-41f4-ac34-dd6165597039

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
open Finset
open scoped BigOperators
set_option autoImplicit false

/-- Reversing a finite increment vector turns terminal drawdowns into prefix sums. -/
theorem solution (n : Nat) (v : Fin n → Real) :
    let F : (Fin n → Real) → Nat → Real := fun w j =>
      ∑ i ∈ range j, if h : i < n then w ⟨i,h⟩ else 0
    ∀ j ≤ n, F (fun i => v i.rev) j = F v n - F v (n-j) := by
  dsimp only
  let w : Nat → Real := fun i => if h : i < n then v ⟨i,h⟩ else 0
  intro j hj
  have he : (∑ i ∈ range j, if h : i < n then v (⟨i,h⟩ : Fin n).rev else 0) =
      ∑ i ∈ range j, w (n-1-i) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hin : i < n := lt_of_lt_of_le hi' hj
    have hn : n-1-i < n := by omega
    simp only [dif_pos hin, w, dif_pos hn]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  rw [he]
  have hrev : (∑ i ∈ range j, w (n-1-i)) =
      ∑ i ∈ range j, w (n-j+i) := by
    rw [← sum_range_reflect (fun i => w (n-j+i)) j]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    congr 1
    omega
  rw [hrev]
  change (∑ i ∈ range j, w (n-j+i)) =
    (∑ i ∈ range n, w i) - ∑ i ∈ range (n-j), w i
  have hsplit := sum_range_add w (n-j) j
  rw [show n-j+j=n by omega] at hsplit
  linarith
