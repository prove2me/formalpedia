-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.markAppendWithShiftedSuffix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:58:49.404447+00:00
-- url     : https://prove2.me/submissions/d04cf347-17ff-4731-82a2-59afae6ee36f

import Mathlib
set_option autoImplicit false
theorem solution (M : Nat → Real) (j k : Nat) : ∑ i ∈ Finset.range (j + 1 + k), M i = (∑ i ∈ Finset.range (j + 1), M i) + ∑ i ∈ Finset.range k, M (j + (i + 1)) := by
  have hb : ∑ i ∈ Finset.range (j + 1 + k), M i = (∑ i ∈ Finset.range (j + 1), M i) + ∑ i ∈ Finset.range k, M (j + 1 + i) :=
    Finset.sum_range_add M (j + 1) k
  have hs : ∑ i ∈ Finset.range k, M (j + 1 + i) = ∑ i ∈ Finset.range k, M (j + (i + 1)) := by
    apply Finset.sum_congr rfl
    intro i _
    have h : j + 1 + i = j + (i + 1) := by omega
    rw [h]
  rw [hs] at hb
  exact hb
