-- Prove2me | solution 1 for ConvexRMDP.Supplement.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:43:09.214962+00:00
-- url     : https://prove2.me/submissions/855b25ce-4074-4ddc-a884-fe26fe1afa52

import Mathlib

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (α x : ℝ) (hα : 0 < α) (hx : 1 ≤ x) :
    α * Real.log x - (α / γ) * Real.log (α / γ) + α / γ =
      α * Real.log (x / α) + ((1 - γ) / γ) * α * Real.log (1 / α) +
        ((1 + Real.log γ) / γ) * α := by
  have hγ : γ ≠ 0 := ne_of_gt hγ0
  have hα : α ≠ 0 := ne_of_gt hα
  have hx0 : x ≠ 0 := by linarith
  rw [Real.log_div hα hγ, Real.log_div hx0 hα, Real.log_div one_ne_zero hα]
  field_simp
  simp
  ring
