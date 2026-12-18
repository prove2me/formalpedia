-- Prove2me | solution 1 for InnerProductsGeometry.pythagorean_theorem
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T05:19:25.832479+00:00
-- url     : https://prove2.me/submissions/14700689-9d8e-46c8-96eb-fcfd7565c668

import Mathlib

theorem solution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E)
    (h : inner ℝ x y = 0) : ‖x + y‖ * ‖x + y‖ = ‖x‖ * ‖x‖ + ‖y‖ * ‖y‖ := by
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h

#print axioms solution
