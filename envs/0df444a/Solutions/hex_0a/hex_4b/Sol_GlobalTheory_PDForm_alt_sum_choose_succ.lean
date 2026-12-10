-- Prove2me | solution 1 for GlobalTheory.PDForm.alt_sum_choose_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T09:04:54.072217+00:00
-- url     : https://prove2.me/submissions/4134354e-9f26-45e1-a007-338a85974674

import Mathlib
set_option autoImplicit false
noncomputable section
theorem solution (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n + 1).choose (k + 1) : ℤ) = 1 := by
  have h := Int.alternating_sum_range_choose (n := n + 1)
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, pow_succ] at h
  have : ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (-1) * ((n + 1).choose (k + 1) : ℤ)
      = -∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n + 1).choose (k + 1) : ℤ) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [this] at h
  simp at h; linarith
