-- Prove2me | solution 2 for GlobalTheory.Pinch.alg_chain
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-10T11:58:16.375042+00:00
-- url     : https://prove2.me/submissions/4e86c0cb-8ebf-4b86-abb4-1bca20b16771

import Mathlib

set_option autoImplicit false
noncomputable section

theorem solution {G : Type*} [CommGroup G] (a b c : G) : (b * a⁻¹) * (c * b⁻¹) = c * a⁻¹ := by
  simp [mul_comm, mul_left_comm]
