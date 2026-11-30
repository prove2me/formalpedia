-- Prove2me | solution 1 for CyclicForrelation.Even.corollary_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:40:27.151051+00:00
-- url     : https://prove2.me/submissions/ac262f85-9589-4c26-9263-bb0a4091bd21

import Theorems.hex_fb.hex_cd.Thm_CyclicForrelation_Even_nonadaptive_lower_bound
import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity

open CyclicForrelation.Even

theorem solution (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (m : ℝ) / 48 * (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) ≤
      (nonadaptiveComplexity n (2 * m) ε : ℝ) := by
  have h := nonadaptive_lower_bound n m hm ε hε hε1
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hN1 : (1 : ℝ) ≤ (cubeSize n : ℝ) := by
    have : 1 ≤ cubeSize n := by unfold cubeSize; exact Nat.one_le_two_pow
    exact_mod_cast this
  have he1 : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_iff₀ hm0]; linarith
    linarith
  have he2 : 1 - 1 / (m : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  -- N^(1-1/m) ≤ N
  have hA : (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) ≤ (cubeSize n : ℝ) := by
    calc (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) ≤ (cubeSize n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 he2
      _ = _ := Real.rpow_one _
  -- ε^(-2/m) ≥ 1
  have hB : (1 : ℝ) ≤ ε ^ (-2 / (m : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm0.le)
  have hP : (0 : ℝ) ≤ (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hC : (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) ≤
      (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) * ε ^ (-2 / (m : ℝ)) := by
    nlinarith
  have hmin : (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) ≤ evenScale n m ε := by
    unfold evenScale; exact le_min hA hC
  have := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ (m : ℝ) / 48)
  linarith
