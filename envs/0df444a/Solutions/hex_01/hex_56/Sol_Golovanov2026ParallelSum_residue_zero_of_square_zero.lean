-- Prove2me | solution 1 for Golovanov2026ParallelSum.residue_zero_of_square_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:16:24.888295+00:00
-- url     : https://prove2.me/submissions/6b6985ba-5445-48df-ae24-c5b2fef63ed0

import Mathlib
theorem solution {R : Type*} [Ring R] (N C β : R) (h1 : (N + C) * β = 1)
    (h2 : β * (N + C) = 1) (hN : N ^ 2 = 0) (hC : C ^ 2 = 0) : N * β * C = 0 := by
  have hN' : N * N = 0 := by simpa [sq] using hN
  have hC' : C * C = 0 := by simpa [sq] using hC
  have e1 : N * β * (N + C) = N := by rw [mul_assoc, h2, mul_one]
  have e2 : (N + C) * β * N = N := by rw [h1, one_mul]
  rw [mul_add] at e1
  simp only [add_mul] at e2
  have hs : N * β * C = C * β * N := by
    have : C * β * N = N - N * β * N := by rw [eq_sub_iff_add_eq, add_comm]; exact e2
    rw [this, eq_sub_iff_add_eq, add_comm]; exact e1
  have hNu : N * (N * β * C) = 0 := by simp only [← mul_assoc, hN', zero_mul]
  have hCu : C * (N * β * C) = 0 := by rw [hs]; simp only [← mul_assoc, hC', zero_mul]
  calc N * β * C = (β * (N + C)) * (N * β * C) := by rw [h2, one_mul]
    _ = β * (N * (N * β * C) + C * (N * β * C)) := by rw [← mul_assoc, ← mul_assoc, mul_assoc]; simp only [add_mul, mul_add, mul_assoc]
    _ = 0 := by rw [hNu, hCu]; simp
