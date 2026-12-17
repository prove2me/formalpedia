-- Prove2me | solution 2 for GlobalTheory.HSApp.sum_norm_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-10T11:58:18.640505+00:00
-- url     : https://prove2.me/submissions/3347e2c8-6fa4-4c8d-be58-06402bb4f00d

import Mathlib

set_option autoImplicit false
noncomputable section
open Matrix Module
open scoped MatrixOrder ComplexOrder

theorem solution {n : ℕ} (u : Fin n → ℂ) : ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']
