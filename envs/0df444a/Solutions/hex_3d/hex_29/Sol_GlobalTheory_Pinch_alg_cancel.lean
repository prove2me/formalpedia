-- Prove2me | solution 1 for GlobalTheory.Pinch.alg_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T09:41:07.525026+00:00
-- url     : https://prove2.me/submissions/5532d50f-30e8-4a13-a3ad-260f4037979b

import Mathlib
theorem solution {G : Type*} [CommGroup G] (c a b : G) : a * b⁻¹ = (c * a) * (c * b)⁻¹ := by
  rw [mul_inv_rev, mul_comm b⁻¹ c⁻¹, mul_assoc, ← mul_assoc a, mul_comm a c⁻¹, mul_assoc c⁻¹, mul_inv_cancel_left]
