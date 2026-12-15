-- Prove2me | solution 1 for ElliottHalberstam.primitiveEnergy_block
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:26:26.410095+00:00
-- url     : https://prove2.me/submissions/c37bcfea-6c14-4300-b418-b58ff6664840

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal
import Theorems.hex_5f.hex_44.Thm_ElliottHalberstam_primitiveEnergy_sieve

section
open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

theorem primitiveEnergy_nonneg (x : ℝ) (d : ℕ) : 0 ≤ primitiveEnergy x d :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 2 < x) {R M Q : ℕ}
    (hR : 1 ≤ R) (hRM : R ≤ M) (hMQ : M ≤ Q) :
    ∑ d ∈ Ioc M (2 * M), (d.totient : ℝ)⁻¹ * primitiveEnergy x d ≤
      (8 * x / R + 20 * Q) * (x * Real.log x ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hR.trans hRM
  calc
    _ ≤ ∑ d ∈ Icc 1 (2 * M), (1 / (M : ℝ)) * ((d : ℝ) / d.totient * primitiveEnergy x d) := by
      refine (sum_le_sum fun d hd ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
        (fun d hd ↦ by simp only [mem_Ioc, mem_Icc] at hd ⊢; omega)
        fun d _ _ ↦ mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (primitiveEnergy_nonneg _ _)))
      have hd' := mem_Ioc.mp hd
      have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
      have hMd : (M : ℝ) ≤ d := by exact_mod_cast hd'.1.le
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (primitiveEnergy_nonneg _ _)
      rw [one_div, inv_mul_eq_div, div_div, inv_eq_one_div, div_le_div_iff₀ hφ (by positivity)]
      nlinarith
    _ ≤ 1 / (M : ℝ) * ((8 * x + 5 * ((2 * M : ℕ) : ℝ) ^ 2) * (x * Real.log x ^ 2)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (primitiveEnergy_sieve hx (by omega)) (by positivity)
    _ = (8 * x / M + 20 * M) * (x * Real.log x ^ 2) := by
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
      · exact div_le_div_of_nonneg_left (by positivity) hR0 (by exact_mod_cast hRM)
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hMQ) (by norm_num)
