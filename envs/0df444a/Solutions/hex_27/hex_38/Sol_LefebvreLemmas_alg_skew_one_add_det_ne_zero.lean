-- Prove2me | solution 1 for LefebvreLemmas.alg_skew_one_add_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:43:45.706171+00:00
-- url     : https://prove2.me/submissions/1e6ebe20-79b1-4051-b404-356614496753

import Mathlib

set_option autoImplicit false

theorem solution {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.transpose = -A) :
    (1 + A).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hskew : dotProduct v (A.mulVec v) = 0 := by
    have e : dotProduct v (A.transpose.mulVec v) = dotProduct v (A.mulVec v) := by
      rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
    rw [hA, Matrix.neg_mulVec, dotProduct_neg] at e
    linarith
  rw [Matrix.add_mulVec, Matrix.one_mulVec] at h0
  have hAv : A.mulVec v = -v := eq_neg_of_add_eq_zero_right h0
  rw [hAv, dotProduct_neg] at hskew
  have hvv : dotProduct v v = 0 := by linarith
  exact hv (dotProduct_self_eq_zero.mp hvv)
