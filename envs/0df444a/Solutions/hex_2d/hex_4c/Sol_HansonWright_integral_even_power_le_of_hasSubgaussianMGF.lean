-- Prove2me | solution 1 for HansonWright.integral_even_power_le_of_hasSubgaussianMGF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:01:05.076856+00:00
-- url     : https://prove2.me/submissions/053fbdc8-f021-4831-9281-6b0c62c03ce2

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_ed.hex_a3.Thm_HansonWright_integral_even_taylor_term_le_of_hasSubgaussianMGF

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∫ ω, X ω ^ (2 * m) ∂μ
      ≤ (Nat.factorial (2 * m) : ℝ) / s ^ (2 * m) *
        exp ((c : ℝ) * s ^ 2 / 2) := by
  have hle := integral_even_taylor_term_le_of_hasSubgaussianMGF h s m
  have hscale :
      ∫ ω, (s * X ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ =
        (s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
          ∫ ω, X ω ^ (2 * m) ∂μ := by
    calc ∫ ω, (s * X ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∂μ
        = ∫ ω, (s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
            X ω ^ (2 * m) ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          rw [mul_pow]
          ring
      _ = (s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
          ∫ ω, X ω ^ (2 * m) ∂μ := by
          rw [integral_const_mul]
  rw [hscale] at hle
  have hcoef_pos :
      0 < s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
    positivity
  have hbound :
      ∫ ω, X ω ^ (2 * m) ∂μ
        ≤ exp ((c : ℝ) * s ^ 2 / 2) /
          (s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by
    rw [le_div_iff₀ hcoef_pos]
    nlinarith [hle]
  calc ∫ ω, X ω ^ (2 * m) ∂μ
      ≤ exp ((c : ℝ) * s ^ 2 / 2) /
          (s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := hbound
    _ = (Nat.factorial (2 * m) : ℝ) / s ^ (2 * m) *
        exp ((c : ℝ) * s ^ 2 / 2) := by
        field_simp [ne_of_gt hs, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))]
end HansonWright
