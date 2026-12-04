-- Prove2me | solution 1 for LefebvreLemmas.geo_british_flag
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:59:09.151691+00:00
-- url     : https://prove2.me/submissions/f48cd991-a784-478c-a291-ed6249d9a3f8

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u
theorem solution {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c d x : E) (hpar : a + c = b + d) (hperp : ⟪a - b, c - b⟫ = 0) :
    ‖x - a‖ ^ 2 + ‖x - c‖ ^ 2 = ‖x - b‖ ^ 2 + ‖x - d‖ ^ 2 := by
  have hd : d = a + c - b := by rw [hpar]; abel
  subst d
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_comm] at hperp ⊢
  linarith
