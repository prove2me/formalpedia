-- Prove2me | solution 1 for GlobalTheory.SecIdeal.units_alg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:34:41.187551+00:00
-- url     : https://prove2.me/submissions/4d1e6ac3-b5d7-485a-bde4-eaeb40e9c5d4

import Mathlib.Algebra.Group.Basic
set_option autoImplicit false

theorem solution {G : Type*} [CommGroup G] (μ τ ε : G) (k N : ℕ) :
    (μ ^ k * τ⁻¹) ^ N * τ ^ N * ((μ * ε)⁻¹) ^ (k * N) = (ε⁻¹) ^ (k * N) := by
  rw [← mul_pow, mul_assoc, inv_mul_cancel, mul_one, ← pow_mul, mul_inv, mul_pow,
    ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
