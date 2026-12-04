-- Prove2me | solution 1 for LefebvreLemmas.alg_trace_symmetric_mul_skew
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:45:09.500503+00:00
-- url     : https://prove2.me/submissions/221803e0-27c2-4501-aef1-6dc8daa3a9fc

import Mathlib

set_option autoImplicit false
theorem solution {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : Type*} [Fintype n] (A B : Matrix n n K)
    (hA : A.transpose = A) (hB : B.transpose = -B) : (A * B).trace = 0 := by
  have he := Matrix.trace_transpose (A * B)
  rw [Matrix.transpose_mul, hA, hB, neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm B A] at he
  exact (mul_eq_zero.mp (show (2 : K) * (A * B).trace = 0 by linear_combination -he)).resolve_left h2
