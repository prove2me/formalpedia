-- Prove2me | solution 1 for LefebvreLemmas.alg_exponent_three_conj_commute
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:41:15.922806+00:00
-- url     : https://prove2.me/submissions/a9dd3257-4b7a-4edd-bbe4-5124099e5d67

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] (h : ∀ g : G, g ^ 3 = 1) (x y : G) :
    x * (y * x * y⁻¹) = (y * x * y⁻¹) * x := by
  have r1 := h (x * y)
  have r2 := h (x * y⁻¹)
  have r3 := h y
  rw [pow_three'] at r1 r2 r3
  calc x * (y * x * y⁻¹) = (x * y * (x * y) * (x * y)) * (y⁻¹ * x⁻¹ * (y * y * y)⁻¹ * y) := by
        group
    _ = y⁻¹ * x⁻¹ * y := by rw [r1, r3]; group
    _ = y * (x * y⁻¹ * (x * y⁻¹) * (x * y⁻¹)) * (y * y * y) * (y⁻¹ * y⁻¹ * x⁻¹ * y) := by
        rw [r2, r3]; group
    _ = (y * x * y⁻¹) * x := by group
