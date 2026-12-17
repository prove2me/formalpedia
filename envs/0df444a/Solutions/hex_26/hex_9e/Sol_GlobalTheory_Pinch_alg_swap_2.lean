-- Prove2me | solution 2 for GlobalTheory.Pinch.alg_swap
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-10T11:30:27.278872+00:00
-- url     : https://prove2.me/submissions/56504c52-7877-4809-bd3a-07eff970bec0

import Mathlib

set_option autoImplicit false
noncomputable section

theorem solution {G : Type*} [CommGroup G] (c a b : G) : c * a = c * (b * a⁻¹)⁻¹ * b := by
  simp [mul_comm, mul_assoc, mul_left_comm]
