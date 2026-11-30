-- Prove2me | solution 1 for commute_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:57:24.68141+00:00
-- url     : https://prove2.me/submissions/2d6fc634-53c7-460d-b002-279d8d5fd6eb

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

theorem solution {R : Type*} [Ring R] {W X : R} (h1 : (1 - W) * X = 1)
    (h2 : X * (1 - W) = 1) : W * X = X * W := by
  rw [sub_mul, one_mul] at h1
  rw [mul_sub, mul_one] at h2
  have e1 : W * X = X - 1 := by rw [← h1]; abel
  have e2 : X * W = X - 1 := by rw [← h2]; abel
  rw [e1, e2]
