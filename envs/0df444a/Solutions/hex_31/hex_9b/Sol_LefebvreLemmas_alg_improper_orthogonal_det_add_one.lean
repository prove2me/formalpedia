-- Prove2me | solution 1 for LefebvreLemmas.alg_improper_orthogonal_det_add_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:46:20.902187+00:00
-- url     : https://prove2.me/submissions/0aa3935d-f830-4403-baed-4ce7d58082bf

import Mathlib

set_option autoImplicit false
theorem solution {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A * A.transpose = 1)
    (hdet : A.det = -1) : (A + 1).det = 0 := by
  have hm : A * (A + 1).transpose = A + 1 := by
    simp [Matrix.transpose_add, mul_add, hA, add_comm]
  have hd := congrArg Matrix.det hm
  simp only [Matrix.det_mul, Matrix.det_transpose, hdet, neg_one_mul] at hd
  linarith
