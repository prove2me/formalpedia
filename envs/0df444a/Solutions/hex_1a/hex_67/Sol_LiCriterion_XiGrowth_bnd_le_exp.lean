-- Prove2me | solution 1 for LiCriterion.XiGrowth.bnd_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:43.023615+00:00
-- url     : https://prove2.me/submissions/a06105ee-6add-4802-9c03-02cfd261465c

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_d6.hex_64.Thm_LiCriterion_XiGrowth_cst_pos

set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution {C p r : ℝ} (hC : 0 < C) (hp : 0 < p) (hr : 1 ≤ r) :
    bnd C p r ≤ (C * (1 + 2/p)) * rexp (4 * r * (Real.log r + cst p)) := by
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le zero_lt_one hr
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr
  have hc := cst_pos p
  have hsum : 0 ≤ Real.log r + cst p := by linarith
  -- the two exponents
  set X := (3/2 + r) * max (Real.log ((3/2 + r) / p)) 0 with hX
  set Y := r * max (Real.log (r / (p/2))) 0 with hY
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  -- `X ≤ 3 r (log r + c)`
  have hXle : X ≤ 3 * r * (Real.log r + cst p) := by
    have h1 : max (Real.log ((3/2 + r) / p)) 0 ≤ Real.log r + cst p := by
      apply max_le _ hsum
      have hle : (3/2 + r) / p ≤ 3 * r / p := by
        apply div_le_div_of_nonneg_right _ hp.le
        linarith
      have h2 : Real.log ((3/2 + r) / p) ≤ Real.log (3 * r / p) :=
        Real.log_le_log (by positivity) hle
      have h3 : Real.log (3 * r / p) = Real.log 3 + Real.log r - Real.log p := by
        rw [Real.log_div (by positivity) (ne_of_gt hp), Real.log_mul (by norm_num) (ne_of_gt hr0)]
      have h4 : -Real.log p ≤ |Real.log p| := neg_le_abs _
      unfold cst
      have h5 : 0 ≤ |Real.log (2/p)| := abs_nonneg _
      linarith [h2, h3.le, h3.ge]
    have h2 : (3/2 + r) ≤ 3 * r := by linarith
    rw [hX]
    calc (3/2 + r) * max (Real.log ((3/2 + r) / p)) 0
        ≤ (3 * r) * max (Real.log ((3/2 + r) / p)) 0 :=
          mul_le_mul_of_nonneg_right h2 (le_max_right _ _)
      _ ≤ (3 * r) * (Real.log r + cst p) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 * r * (Real.log r + cst p) := by ring
  -- `Y ≤ r (log r + c)`
  have hYle : Y ≤ r * (Real.log r + cst p) := by
    have h1 : max (Real.log (r / (p/2))) 0 ≤ Real.log r + cst p := by
      apply max_le _ hsum
      have h3 : Real.log (r / (p/2)) = Real.log r - Real.log (p/2) := by
        rw [Real.log_div (ne_of_gt hr0) (by positivity)]
      have h4 : Real.log (p/2) = -Real.log (2/p) := by
        rw [← Real.log_inv]; congr 1; field_simp
      have h5 : Real.log (2/p) ≤ |Real.log (2/p)| := le_abs_self _
      unfold cst
      have h6 : 0 ≤ |Real.log p| := abs_nonneg _
      have h7 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      linarith [h3.le, h3.ge, h4.le, h4.ge]
    rw [hY]
    exact mul_le_mul_of_nonneg_left h1 hr0.le
  -- collapse the sum of two exponentials
  have hkey : rexp X + rexp Y * (2/p) ≤ (1 + 2/p) * rexp (X + Y) := by
    have h1 : rexp X ≤ rexp (X + Y) := Real.exp_le_exp.2 (by linarith)
    have h2 : rexp Y ≤ rexp (X + Y) := Real.exp_le_exp.2 (by linarith)
    have hpp : (0:ℝ) < 2/p := by positivity
    nlinarith [Real.exp_pos (X + Y), h1, h2]
  have hXY : X + Y ≤ 4 * r * (Real.log r + cst p) := by linarith
  calc bnd C p r = C * rexp X + C * rexp Y * (2/p) := rfl
    _ = C * (rexp X + rexp Y * (2/p)) := by ring
    _ ≤ C * ((1 + 2/p) * rexp (X + Y)) := mul_le_mul_of_nonneg_left hkey hC.le
    _ ≤ C * ((1 + 2/p) * rexp (4 * r * (Real.log r + cst p))) := by
        have : rexp (X + Y) ≤ rexp (4 * r * (Real.log r + cst p)) := Real.exp_le_exp.2 hXY
        have hnn : (0:ℝ) ≤ 1 + 2/p := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hnn) hC.le
    _ = (C * (1 + 2/p)) * rexp (4 * r * (Real.log r + cst p)) := by ring
end LiCriterion.XiGrowth
