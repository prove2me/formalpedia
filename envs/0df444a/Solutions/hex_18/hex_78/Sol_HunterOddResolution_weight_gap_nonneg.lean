-- Prove2me | solution 1 for HunterOddResolution.weight_gap_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:50:18.380165+00:00
-- url     : https://prove2.me/submissions/068293fd-265e-4ad6-bb97-5c46e677240f

theorem solution (n : Nat) (hn : 1 ≤ n) : n + 1 ≤ 2 * n := by
  rw [Nat.two_mul]
  exact Nat.add_le_add_left hn n
