-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_law_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:56.183495+00:00
-- url     : https://prove2.me/submissions/e423b567-3a7d-44a1-a2f4-2811cf209c9e

import Mathlib

set_option autoImplicit false

theorem solution (N w m j : ℕ) (hw : w ≤ N) (hm : m ≤ N) (hjw : j ≤ w) (hjm : j ≤ m) :
    w.choose j * (N - w).choose (m - j) * N.choose w =
      m.choose j * (N - m).choose (w - j) * N.choose m := by
  have h1 := Nat.choose_mul (n := N) (k := w) (s := j) hjw
  have h2 := Nat.choose_mul (n := N) (k := m) (s := j) hjm
  -- trinomial symmetry in `M = N - j` with `a = w - j`, `b = m - j`
  have hA := Nat.choose_mul (n := N - j) (k := (w - j) + (m - j)) (s := w - j) (by omega)
  have hB := Nat.choose_mul (n := N - j) (k := (w - j) + (m - j)) (s := m - j) (by omega)
  rw [show w - j + (m - j) - (w - j) = m - j by omega, show N - j - (w - j) = N - w by omega] at hA
  rw [show w - j + (m - j) - (m - j) = w - j by omega, show N - j - (m - j) = N - m by omega] at hB
  have hsym : (w - j + (m - j)).choose (w - j) = (w - j + (m - j)).choose (m - j) := by
    rw [Nat.choose_symm_add]
  have key : (N - j).choose (w - j) * (N - w).choose (m - j) =
      (N - j).choose (m - j) * (N - m).choose (w - j) := by
    rw [← hA, ← hB, hsym]
  calc w.choose j * (N - w).choose (m - j) * N.choose w
      = (N.choose w * w.choose j) * (N - w).choose (m - j) := by ring
    _ = N.choose j * ((N - j).choose (w - j) * (N - w).choose (m - j)) := by rw [h1]; ring
    _ = N.choose j * ((N - j).choose (m - j) * (N - m).choose (w - j)) := by rw [key]
    _ = (N.choose j * (N - j).choose (m - j)) * (N - m).choose (w - j) := by ring
    _ = (N.choose m * m.choose j) * (N - m).choose (w - j) := by rw [h2]
    _ = m.choose j * (N - m).choose (w - j) * N.choose m := by ring
