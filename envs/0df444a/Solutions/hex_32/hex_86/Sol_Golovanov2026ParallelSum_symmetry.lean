-- Prove2me | solution 1 for Golovanov2026ParallelSum.symmetry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:15:46.98212+00:00
-- url     : https://prove2.me/submissions/10154003-c255-478c-9622-d9c4d4f22b3f

import Mathlib
theorem solution {R : Type*} [Ring R] (N C β : R) (h1 : (N + C) * β = 1) (h2 : β * (N + C) = 1) :
    N * β * C = N - N * β * N ∧ N * β * C = C * β * N ∧ N * β * C = C - C * β * C := by
  have e1 : N * β * (N + C) = N := by rw [mul_assoc, h2, mul_one]
  have e2 : (N + C) * β * N = N := by rw [h1, one_mul]
  have e3 : (N + C) * β * C = C := by rw [h1, one_mul]
  rw [mul_add] at e1
  simp only [add_mul] at e2 e3
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_sub_iff_add_eq, add_comm]; exact e1
  · have : C * β * N = N - N * β * N := by rw [eq_sub_iff_add_eq, add_comm]; exact e2
    rw [this, eq_sub_iff_add_eq, add_comm]; exact e1
  · rw [eq_sub_iff_add_eq]; exact e3
