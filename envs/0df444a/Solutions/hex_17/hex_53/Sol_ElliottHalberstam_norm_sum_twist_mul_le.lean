-- Prove2me | solution 1 for ElliottHalberstam.norm_sum_twist_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:16:10.60447+00:00
-- url     : https://prove2.me/submissions/8eefa276-43f0-45d4-8516-a4010268029b

import Mathlib
import Definitions.hex_7e.hex_84.Def_EH_TypeI
import Theorems.hex_41.hex_bd.Thm_ElliottHalberstam_twist_mul

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

variable {q : ℕ}

/-- `∑_{n ≤ N} (f * g)(n) χ(n) = ∑_{d ≤ N} f(d) χ(d) ∑_{m ≤ N/d} g(m) χ(m)`. -/
theorem sum_twist_mul (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * χ (n : ZMod q) =
      ∑ d ∈ Ioc 0 N, ((f d : ℂ) * χ (d : ZMod q)) *
        ∑ m ∈ Ioc 0 (N / d), (g m : ℂ) * χ (m : ZMod q) := by
  have h := sum_Ioc_mul_eq_sum_sum (twist χ f) (twist χ g) N
  rw [← twist_mul] at h
  simpa using h

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}
theorem solution (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) (N : ℕ)
    {B : ℝ} (hB : ∀ K, ‖∑ m ∈ Ioc 0 K, (g m : ℂ) * χ (m : ZMod q)‖ ≤ B) :
    ‖∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * χ (n : ZMod q)‖ ≤ (∑ d ∈ Ioc 0 N, |f d|) * B := by
  rw [sum_twist_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul ?_ (hB _) (norm_nonneg _) (abs_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
