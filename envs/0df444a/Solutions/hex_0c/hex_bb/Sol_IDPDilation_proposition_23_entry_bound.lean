-- Prove2me | solution 1 for IDPDilation.proposition_23_entry_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:44.506783+00:00
-- url     : https://prove2.me/submissions/7a748170-956d-4f78-ab06-932dfe4a43a4

import Mathlib

theorem solution (Δ i : ℕ) (hi : i ≤ Nat.sqrt Δ) : i ≤ Δ ∧ i ^ 2 ≤ Δ := by
  have h2 : i ^ 2 ≤ Δ := by
    have := Nat.sqrt_le' Δ
    calc i ^ 2 ≤ Nat.sqrt Δ ^ 2 := Nat.pow_le_pow_left hi 2
      _ ≤ Δ := this
  refine ⟨?_, h2⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · omega
  · calc i ≤ i ^ 2 := by nlinarith
      _ ≤ Δ := h2
