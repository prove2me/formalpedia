-- Prove2me | solution 1 for WeightedUnionClosed.sumRange_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:40:15.508356+00:00
-- url     : https://prove2.me/submissions/66fbff55-429b-4cc8-ba2a-9d1866536bd2

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (f g : Nat → Nat) (m : Nat) (h : ∀ i, i < m → f i ≤ g i) :
    sumRange f m ≤ sumRange g m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    show sumRange f k + f k ≤ sumRange g k + g k
    exact Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))
