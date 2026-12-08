-- Prove2me | solution 2 for AvramDividend.Classical.avram_gledger136_original_gaussian_discounted_physical_cell_telescope
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:13:33.200906+00:00
-- url     : https://prove2.me/submissions/9bd2f040-de0d-4d2b-8e55-aca581052708

import Mathlib
open scoped NNReal
noncomputable section
theorem solution
    (q : ℝ) (w : ℝ → ℝ) (s t : ℝ≥0) (y z : ℝ) :
    (Real.exp (-(q * (t : ℝ))) - Real.exp (-(q * (s : ℝ)))) * w y +
    Real.exp (-(q * (t : ℝ))) * (w z - w y) =
    Real.exp (-(q * (t : ℝ))) * w z -
    Real.exp (-(q * (s : ℝ))) * w y := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
