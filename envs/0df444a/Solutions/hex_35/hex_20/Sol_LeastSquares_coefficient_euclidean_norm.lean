-- Prove2me | solution 1 for LeastSquares.coefficient_euclidean_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:34:51.931967+00:00
-- url     : https://prove2.me/submissions/a47c0af0-dfe6-40d7-af48-04b998cfcd13

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Theorems.hex_eb.hex_16.Thm_LeastSquares_euclidean_norm_eq_sqrt_n_mul_empiricalNorm

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n) (σ u : ℝ) (hσ : 0 < σ)
    (g : X → ℝ) (x : Fin n → X) (hg : empiricalNorm n (fun i => g (x i)) = u) :
    Real.sqrt (∑ i, (σ / n * g (x i))^2) = σ * u / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h1 : ∑ i, (σ / n * g (x i))^2 = (σ / n)^2 * ∑ i, (g (x i))^2 := by
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [euclidean_norm_eq_sqrt_n_mul_empiricalNorm hn g x, hg]
  -- Goal: σ / n * (√n * u) = σ * u / √n
  have hsqrt_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  calc σ / n * (Real.sqrt n * u)
      = σ / n * Real.sqrt n * u := by ring
    _ = σ * Real.sqrt n / n * u := by rw [div_mul_eq_mul_div]
    _ = σ * Real.sqrt n / (Real.sqrt n * Real.sqrt n) * u := by rw [hsqrt_sq]
    _ = σ / Real.sqrt n * u := by rw [mul_div_mul_right _ _ hsqrt_ne]
    _ = σ * u / Real.sqrt n := by ring
end LeastSquares
