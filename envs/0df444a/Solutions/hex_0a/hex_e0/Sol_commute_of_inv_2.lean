-- Prove2me | solution 2 for commute_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:09.530119+00:00
-- url     : https://prove2.me/submissions/b3347ad9-d786-40f0-a6d4-8ad357adc0e2

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
theorem _root_.solution {R : Type*} [Ring R] {W X : R} (h1 : (1 - W) * X = 1)
    (h2 : X * (1 - W) = 1) : W * X = X * W := by
  calc W * X = X * (1 - W) * (W * X) := by rw [h2, one_mul]
    _ = X * ((1 - W) * W) * X := by noncomm_ring
    _ = X * (W * (1 - W)) * X := by noncomm_ring
    _ = X * W * ((1 - W) * X) := by noncomm_ring
    _ = X * W := by rw [h1, mul_one]
