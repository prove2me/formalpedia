-- Prove2me | solution 1 for TaylorBound.taylor_mean_value_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:07.932885+00:00
-- url     : https://prove2.me/submissions/f8e82fbd-e454-4b8e-9527-85a8e09ba0bf

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Theorems.hex_82.hex_8d.Thm_TaylorBound_taylor_order_one
import Theorems.hex_52.hex_83.Thm_TaylorBound_taylor_order_one_neg

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
namespace TaylorBound
theorem _root_.solution {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (K : ℝ)
    (hK : ∀ x, |deriv (deriv f) x| ≤ K) (a b : ℝ) :
    |f b - f a - deriv f a * (b - a)| ≤ K / 2 * (b - a)^2 := by
  by_cases hab : a = b
  · simp [hab]
  · rcases Ne.lt_or_gt hab with h | h
    · -- a < b: use taylor_order_one
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_order_one hf h
      calc |f b - f a - deriv f a * (b - a)|
          = |(1/2) * deriv (deriv f) ξ * (b - a)^2| := by rw [hξ_eq]; ring_nf
        _ = |1/2| * |deriv (deriv f) ξ| * |(b - a)^2| := by rw [abs_mul, abs_mul]
        _ = 1/2 * |deriv (deriv f) ξ| * (b - a)^2 := by
            rw [abs_of_pos (by norm_num : (1:ℝ)/2 > 0), abs_sq]
        _ ≤ 1/2 * K * (b - a)^2 := by
            have hK' := hK ξ
            nlinarith [hK', sq_nonneg (b - a)]
        _ = K / 2 * (b - a)^2 := by ring
    · -- b < a: use taylor_order_one_neg
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_order_one_neg hf h
      calc |f b - f a - deriv f a * (b - a)|
          = |(1/2) * deriv (deriv f) ξ * (b - a)^2| := by rw [hξ_eq]; ring_nf
        _ = |1/2| * |deriv (deriv f) ξ| * |(b - a)^2| := by rw [abs_mul, abs_mul]
        _ = 1/2 * |deriv (deriv f) ξ| * (b - a)^2 := by
            rw [abs_of_pos (by norm_num : (1:ℝ)/2 > 0), abs_sq]
        _ ≤ 1/2 * K * (b - a)^2 := by
            have hK' := hK ξ
            nlinarith [hK', sq_nonneg (b - a)]
        _ = K / 2 * (b - a)^2 := by ring
end TaylorBound
