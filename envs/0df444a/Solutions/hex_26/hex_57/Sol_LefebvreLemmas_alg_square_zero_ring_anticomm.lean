-- Prove2me | solution 1 for LefebvreLemmas.alg_square_zero_ring_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:47:22.044014+00:00
-- url     : https://prove2.me/submissions/cdd29e9e-16ff-48a4-9f45-9a0ababd81e2

import Mathlib

set_option autoImplicit false
theorem solution {R : Type*} [NonUnitalRing R] (h : ∀ x : R, x * x = 0) :
    (∀ x y : R, x * y = -(y * x)) ∧ (∀ x y : R, x * y * x = 0) := by
  have ha (x y : R) : x * y = -(y * x) := by
    have he := h (x + y)
    rw [add_mul, mul_add, mul_add, h x, h y, zero_add, add_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  refine ⟨ha, fun x y => ?_⟩
  rw [ha (x * y) x, ← mul_assoc, h, zero_mul, neg_zero]
