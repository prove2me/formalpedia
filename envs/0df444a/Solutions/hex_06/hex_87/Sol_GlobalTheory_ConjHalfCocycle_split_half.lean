-- Prove2me | solution 1 for GlobalTheory.ConjHalfCocycle.split_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:50:20.065008+00:00
-- url     : https://prove2.me/submissions/829b1ccc-ce7f-4f06-8c4e-941a1310d90f

import Mathlib

theorem solution {E R : Type} [Field E] [CharZero E] [CommRing R] (f : E →+* R) (x k : R) :
    x * k = x * (k * f ((2 : ℕ) : E)⁻¹) + x * (k * f ((2 : ℕ) : E)⁻¹) := by
  have h : f ((2:ℕ):E)⁻¹ + f ((2:ℕ):E)⁻¹ = 1 := by
    rw [← map_add]
    have : ((2:ℕ):E) ≠ 0 := by norm_num
    rw [← two_mul]; push_cast
    rw [mul_inv_cancel₀ (by norm_num)]; simp
  calc x * k = x * (k * (f ((2:ℕ):E)⁻¹ + f ((2:ℕ):E)⁻¹)) := by rw [h, mul_one]
    _ = _ := by ring
