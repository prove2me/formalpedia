-- Prove2me | solution 1 for ElliottHalberstam.norm_dirichlet_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:15:23.858039+00:00
-- url     : https://prove2.me/submissions/3a97b0d9-fb67-411b-9aa7-12b2a9c687c7

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Theorems.hex_1d.hex_86.Thm_ElliottHalberstam_four_mul_distInt_le

section
open Finset

namespace ElliottHalberstam

theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  rw [eC, eC, eC, ← Complex.exp_add]; congr 1; push_cast; ring

theorem eC_zero : eC 0 = 1 := by simp [eC]

theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem eC_nat_mul (k : ℕ) (x : ℝ) : eC (k * x) = eC x ^ k := by
  induction k with
  | zero => simp [eC_zero]
  | succ k ih => rw [pow_succ, ← ih, ← eC_add]; congr 1; push_cast; ring

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
theorem solution (K : ℕ) (β : ℝ) :
    ‖∑ k ∈ range K, eC (k * β)‖ * (2 * distInt β) ≤ 1 := by
  have h1 : (∑ k ∈ range K, eC (k * β)) * (eC β - 1) = eC β ^ K - 1 := by
    simp_rw [eC_nat_mul]; exact geom_sum_mul _ _
  have h2 : ‖eC β ^ K - 1‖ ≤ 2 := by
    calc ‖eC β ^ K - 1‖ ≤ ‖eC β ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eC]; norm_num
  have h3 := four_mul_distInt_le β
  have h4 : ‖∑ k ∈ range K, eC (k * β)‖ * ‖eC β - 1‖ ≤ 2 := by
    rw [← norm_mul, h1]; exact h2
  nlinarith [norm_nonneg (∑ k ∈ range K, eC (k * β)), distInt_nonneg β]
