-- Prove2me | solution 1 for LefebvreLemmas.geo_altitudes_concurrent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:59:30.075557+00:00
-- url     : https://prove2.me/submissions/338d74af-9bc4-4de6-8f19-5ead33aa5dd8

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u
theorem solution {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c h : E) (ha : ⟪h - a, b - c⟫ = 0) (hb : ⟪h - b, c - a⟫ = 0) :
    ⟪h - c, a - b⟫ = 0 := by
  simp only [inner_sub_left, inner_sub_right, real_inner_comm] at ha hb ⊢
  linarith
