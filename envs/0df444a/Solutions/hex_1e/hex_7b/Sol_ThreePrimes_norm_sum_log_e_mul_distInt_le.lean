-- Prove2me | solution 1 for ThreePrimes.norm_sum_log_e_mul_distInt_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:23:07.080395+00:00
-- url     : https://prove2.me/submissions/000d7eae-d884-47d0-95a2-a84320a72a07

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Theorems.hex_07.hex_ef.Thm_ElliottHalberstam_norm_dirichlet_mul_le
import Theorems.hex_9f.hex_0e.Thm_ThreePrimes_norm_sum_log_e_le_aux

section
open Finset

namespace ElliottHalberstam

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes
theorem solution (X : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β)‖ * (2 * distInt β) ≤ 2 * Real.log (X + 1) := by
  have hlog : 0 ≤ Real.log (X + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ X := by positivity
    linarith)
  rcases (distInt_nonneg β).eq_or_lt with h | h
  · rw [← h]; simp; positivity
  · have := norm_sum_log_e_le_aux X β (B := 1 / (2 * distInt β)) (fun m _ ↦ by
      rw [le_div_iff₀ (by positivity)]
      exact norm_dirichlet_mul_le m β)
    calc _ ≤ 1 / (2 * distInt β) * (2 * Real.log (X + 1)) * (2 * distInt β) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * Real.log (X + 1) := by field_simp
