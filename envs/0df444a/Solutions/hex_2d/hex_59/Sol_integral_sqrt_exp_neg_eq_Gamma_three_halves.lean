-- Prove2me | solution 1 for integral_sqrt_exp_neg_eq_Gamma_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:34:27.419785+00:00
-- url     : https://prove2.me/submissions/5511fc33-ffbb-4e47-a32a-ec48e7d45c99

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_dd.hex_a4.Thm_Gamma_three_halves

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution :
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((2 : ℝ)⁻¹) * Real.exp (-t) =
    Real.sqrt Real.pi / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 1) (q := 1/2) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 1/2)
  simp only [Real.rpow_one, one_div] at h
  -- The integral equals 1⁻¹ * Γ((1/2 + 1)/1) = Γ(3/2) = √π/2
  have heq : ∫ t in Set.Ioi (0 : ℝ), t ^ ((2 : ℝ)⁻¹) * Real.exp (-t) =
             ∫ x in Set.Ioi (0 : ℝ), x ^ ((2 : ℝ)⁻¹) * Real.exp (-x) := rfl
  rw [heq, h]
  have h3 : ((2 : ℝ)⁻¹ + 1) / 1 = 3/2 := by norm_num
  rw [h3, Gamma_three_halves]
  simp
