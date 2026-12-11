-- Prove2me | solution 2 for WeightedUnionClosed.sumRange_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:44:13.474337+00:00
-- url     : https://prove2.me/submissions/3110e519-b166-4ae2-a795-2760710d628d

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (f g : Nat → Nat) (m : Nat) (h : ∀ i, i < m → f i ≤ g i) :
    sumRange f m ≤ sumRange g m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))
