-- Prove2me | solution 1 for ChoresWMMS.alpha_lower_piece_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:55:27.845602+00:00
-- url     : https://prove2.me/submissions/5e533529-f2b7-4798-982e-5fe06cca8509

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

open Real

namespace L41

/-- The analysis parameter `α(ρ,r)` of Nguyen–Elbassioni–Rothe, eq. (3). -/
noncomputable def α (ρ r : ℝ) : ℝ := ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)

theorem den_pos {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) : 0 < (1 + Real.log ρ) / ρ - 1 / r := by
  have hρ0 : 0 < ρ := by linarith
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have h1 : 1 / r < 1 / ρ := one_div_lt_one_div_of_lt hρ0 hρr
  have h2 : 1 / ρ < (1 + Real.log ρ) / ρ := div_lt_div_of_pos_right (by linarith) hρ0
  linarith

theorem core {ρ r m : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (hm : 0 < m)
    (h : m * ((1 + Real.log ρ) / ρ) ≤ 2 + Real.log m - Real.log ρ) : ρ + m ≤ α ρ r := by
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by linarith
  have hA := den_pos hρ hρr
  unfold α
  have hlog : Real.log (r / ρ) = (Real.log m - Real.log ρ) + Real.log (r / m) := by
    rw [Real.log_div (ne_of_gt hr0) (ne_of_gt hρ0), Real.log_div (ne_of_gt hr0) (ne_of_gt hm)]; ring
  have hrm : 1 - m / r ≤ Real.log (r / m) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hr0 hm)
    rwa [inv_div] at this
  have key : m * ((1 + Real.log ρ) / ρ - 1 / r) ≤ 1 + Real.log (r / ρ) := by
    rw [hlog]
    have : m * (1 / r) = m / r := by ring
    nlinarith
  have : m ≤ (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by
    rw [le_div_iff₀ hA]; linarith
  linarith

theorem ival {ρ r : ℝ} (a b m gb gm Ugb Lgm : ℝ) (hρ : 1 < ρ) (hρr : ρ < r) (ha : 1 ≤ a)
    (hρa : a ≤ ρ) (hρb : ρ ≤ b) (hm : 0 < m) (hgb : 0 < gb) (hgm : 0 < gm)
    (hma : (20621/5000 : ℝ) - a ≤ m) (hUgb : Real.log gb ≤ Ugb) (hLgm : Lgm ≤ Real.log gm)
    (hU0 : 0 ≤ Ugb + b / gb - 1)
    (hchk : m * (1 + (Ugb + b / gb - 1)) / a ≤ 2 + (Lgm + 1 - gm / m) - (Ugb + b / gb - 1)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  have hρ0 : 0 < ρ := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlogρ : Real.log ρ ≤ Ugb + b / gb - 1 := by
    have h1 : Real.log ρ ≤ Real.log b := Real.log_le_log hρ0 hρb
    have h2 : Real.log (b / gb) ≤ b / gb - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 hgb)
    rw [Real.log_div (ne_of_gt hb0) (ne_of_gt hgb)] at h2
    linarith
  have hlogm : Lgm + 1 - gm / m ≤ Real.log m := by
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hm hgm)
    rw [inv_div, Real.log_div (ne_of_gt hm) (ne_of_gt hgm)] at h2
    linarith
  have hl0 : 0 ≤ Real.log ρ := Real.log_nonneg (le_of_lt hρ)
  have hfrac : (1 + Real.log ρ) / ρ ≤ (1 + (Ugb + b / gb - 1)) / a := by
    apply div_le_div₀ (by linarith) (by linarith) ha0 hρa
  have h : m * ((1 + Real.log ρ) / ρ) ≤ 2 + Real.log m - Real.log ρ := by
    have := mul_le_mul_of_nonneg_left hfrac (le_of_lt hm)
    have e : m * ((1 + (Ugb + b / gb - 1)) / a) = m * (1 + (Ugb + b / gb - 1)) / a := by ring
    linarith
  have := core hρ hρr hm h
  linarith


theorem lg0 : (235566071/2000000000 : ℝ) ≤ Real.log (9/8 : ℝ) ∧ Real.log (9/8 : ℝ) ≤ (1177830357/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/9 : ℝ)) (by norm_num [abs_of_pos]) 10
  have h1 : Real.log (1 - (1/9 : ℝ)) = - Real.log (9/8 : ℝ) := by
    rw [show (1 : ℝ) - (1/9 : ℝ) = ((9/8 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg1 : (2231435511/10000000000 : ℝ) ≤ Real.log (5/4 : ℝ) ∧ Real.log (5/4 : ℝ) ≤ (1115717757/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/5 : ℝ)) (by norm_num [abs_of_pos]) 14
  have h1 : Real.log (1 - (1/5 : ℝ)) = - Real.log (5/4 : ℝ) := by
    rw [show (1 : ℝ) - (1/5 : ℝ) = ((5/4 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg2 : (3184537309/10000000000 : ℝ) ≤ Real.log (11/8 : ℝ) ∧ Real.log (11/8 : ℝ) ≤ (3184537313/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/11 : ℝ)) (by norm_num [abs_of_pos]) 17
  have h1 : Real.log (1 - (3/11 : ℝ)) = - Real.log (11/8 : ℝ) := by
    rw [show (1 : ℝ) - (3/11 : ℝ) = ((11/8 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg3 : (2027325539/5000000000 : ℝ) ≤ Real.log (3/2 : ℝ) ∧ Real.log (3/2 : ℝ) ≤ (4054651083/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/3 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (1/3 : ℝ)) = - Real.log (3/2 : ℝ) := by
    rw [show (1 : ℝ) - (1/3 : ℝ) = ((3/2 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg4 : (2427539077/5000000000 : ℝ) ≤ Real.log (13/8 : ℝ) ∧ Real.log (13/8 : ℝ) ≤ (60688477/125000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (5/13 : ℝ)) (by norm_num [abs_of_pos]) 23
  have h1 : Real.log (1 - (5/13 : ℝ)) = - Real.log (13/8 : ℝ) := by
    rw [show (1 : ℝ) - (5/13 : ℝ) = ((13/8 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg5 : (5596157877/10000000000 : ℝ) ≤ Real.log (7/4 : ℝ) ∧ Real.log (7/4 : ℝ) ≤ (5596157881/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/7 : ℝ)) (by norm_num [abs_of_pos]) 27
  have h1 : Real.log (1 - (3/7 : ℝ)) = - Real.log (7/4 : ℝ) := by
    rw [show (1 : ℝ) - (3/7 : ℝ) = ((7/4 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg6 : (98220103/156250000 : ℝ) ≤ Real.log (15/8 : ℝ) ∧ Real.log (15/8 : ℝ) ≤ (1571521649/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (7/15 : ℝ)) (by norm_num [abs_of_pos]) 30
  have h1 : Real.log (1 - (7/15 : ℝ)) = - Real.log (15/8 : ℝ) := by
    rw [show (1 : ℝ) - (7/15 : ℝ) = ((15/8 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg7 : (6931471803/10000000000 : ℝ) ≤ Real.log (2 : ℝ) ∧ Real.log (2 : ℝ) ≤ (6931471807/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/2 : ℝ)) (by norm_num [abs_of_pos]) 33
  have h1 : Real.log (1 - (1/2 : ℝ)) = - Real.log (2 : ℝ) := by
    rw [show (1 : ℝ) - (1/2 : ℝ) = ((2 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg8 : (4054651079/5000000000 : ℝ) ≤ Real.log (9/4 : ℝ) ∧ Real.log (9/4 : ℝ) ≤ (1621860433/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/9 : ℝ)) (by norm_num [abs_of_pos]) 10
  have h1 : Real.log (1 - (1/9 : ℝ)) = - Real.log (9/8 : ℝ) := by
    rw [show (1 : ℝ) - (1/9 : ℝ) = ((9/8 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (9/4 : ℝ) = 1 * Real.log 2 + Real.log (9/8 : ℝ) := by
    rw [show (9/4 : ℝ) = (2:ℝ) ^ 1 * (9/8 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg9 : (4581453657/5000000000 : ℝ) ≤ Real.log (5/2 : ℝ) ∧ Real.log (5/2 : ℝ) ≤ (4581453661/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/5 : ℝ)) (by norm_num [abs_of_pos]) 14
  have h1 : Real.log (1 - (1/5 : ℝ)) = - Real.log (5/4 : ℝ) := by
    rw [show (1 : ℝ) - (1/5 : ℝ) = ((5/4 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (5/2 : ℝ) = 1 * Real.log 2 + Real.log (5/4 : ℝ) := by
    rw [show (5/2 : ℝ) = (2:ℝ) ^ 1 * (5/4 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg10 : (1264501139/1250000000 : ℝ) ≤ Real.log (11/4 : ℝ) ∧ Real.log (11/4 : ℝ) ≤ (10116009121/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/11 : ℝ)) (by norm_num [abs_of_pos]) 17
  have h1 : Real.log (1 - (3/11 : ℝ)) = - Real.log (11/8 : ℝ) := by
    rw [show (1 : ℝ) - (3/11 : ℝ) = ((11/8 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (11/4 : ℝ) = 1 * Real.log 2 + Real.log (11/8 : ℝ) := by
    rw [show (11/4 : ℝ) = (2:ℝ) ^ 1 * (11/8 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg11 : (10986122881/10000000000 : ℝ) ≤ Real.log (3 : ℝ) ∧ Real.log (3 : ℝ) ≤ (10986122891/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/3 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (1/3 : ℝ)) = - Real.log (3/2 : ℝ) := by
    rw [show (1 : ℝ) - (1/3 : ℝ) = ((3/2 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (3 : ℝ) = 1 * Real.log 2 + Real.log (3/2 : ℝ) := by
    rw [show (3 : ℝ) = (2:ℝ) ^ 1 * (3/2 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg12 : (156595371/125000000 : ℝ) ≤ Real.log (7/2 : ℝ) ∧ Real.log (7/2 : ℝ) ≤ (12527629689/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/7 : ℝ)) (by norm_num [abs_of_pos]) 27
  have h1 : Real.log (1 - (3/7 : ℝ)) = - Real.log (7/4 : ℝ) := by
    rw [show (1 : ℝ) - (3/7 : ℝ) = ((7/4 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (7/2 : ℝ) = 1 * Real.log 2 + Real.log (7/4 : ℝ) := by
    rw [show (7/2 : ℝ) = (2:ℝ) ^ 1 * (7/4 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg13 : (2643511679/2000000000 : ℝ) ≤ Real.log (15/4 : ℝ) ∧ Real.log (15/4 : ℝ) ≤ (3304389601/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (7/15 : ℝ)) (by norm_num [abs_of_pos]) 30
  have h1 : Real.log (1 - (7/15 : ℝ)) = - Real.log (15/8 : ℝ) := by
    rw [show (1 : ℝ) - (7/15 : ℝ) = ((15/8 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (15/4 : ℝ) = 1 * Real.log 2 + Real.log (15/8 : ℝ) := by
    rw [show (15/4 : ℝ) = (2:ℝ) ^ 1 * (15/8 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg14 : (6931471803/5000000000 : ℝ) ≤ Real.log (4 : ℝ) ∧ Real.log (4 : ℝ) ≤ (2772588723/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/2 : ℝ)) (by norm_num [abs_of_pos]) 33
  have h1 : Real.log (1 - (1/2 : ℝ)) = - Real.log (2 : ℝ) := by
    rw [show (1 : ℝ) - (1/2 : ℝ) = ((2 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (4 : ℝ) = 1 * Real.log 2 + Real.log (2 : ℝ) := by
    rw [show (4 : ℝ) = (2:ℝ) ^ 1 * (2 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem cov429 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4912750769/1310720000 : ℝ) ≤ ρ) (hb : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r :=
  ival (4912750769/1310720000 : ℝ) (20621/5000 : ℝ) (76/49 : ℝ) (4 : ℝ) (3/2 : ℝ) (2772588723/2000000000 : ℝ) (2027325539/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg14.2 lg3.1 (by norm_num) (by norm_num)

theorem cov428 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2209915057/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4912750769/1310720000 : ℝ) with hb | hb
  · exact ival (2209915057/655360000 : ℝ) (4912750769/1310720000 : ℝ) (77/53 : ℝ) (15/4 : ℝ) (3/2 : ℝ) (3304389601/2500000000 : ℝ) (2027325539/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg13.2 lg3.1 (by norm_num) (by norm_num)
  · exact cov429 hρ hρr (by linarith) hc

theorem cov427 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3926909459/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2209915057/655360000 : ℝ) with hb | hb
  · exact ival (3926909459/1310720000 : ℝ) (2209915057/655360000 : ℝ) (73/54 : ℝ) (7/2 : ℝ) (11/8 : ℝ) (12527629689/10000000000 : ℝ) (3184537309/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg12.2 lg2.1 (by norm_num) (by norm_num)
  · exact cov428 hρ hρr (by linarith) hc

theorem cov426 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (858497201/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3926909459/1310720000 : ℝ) with hb | hb
  · exact ival (858497201/327680000 : ℝ) (3926909459/1310720000 : ℝ) (98584131/65536000 : ℝ) (3 : ℝ) (3/2 : ℝ) (10986122891/10000000000 : ℝ) (2027325539/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg11.2 lg3.1 (by norm_num) (by norm_num)
  · exact cov427 hρ hρr (by linarith) hc

theorem cov425 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2941068149/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (858497201/327680000 : ℝ) with hb | hb
  · exact ival (2941068149/1310720000 : ℝ) (858497201/327680000 : ℝ) (98584131/52428800 : ℝ) (5/2 : ℝ) (15/8 : ℝ) (4581453661/5000000000 : ℝ) (98220103/156250000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg9.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov426 hρ hρr (by linarith) hc

theorem cov424 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5389215643/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2941068149/1310720000 : ℝ) with hb | hb
  · exact ival (5389215643/2621440000 : ℝ) (2941068149/1310720000 : ℝ) (1084425441/524288000 : ℝ) (9/4 : ℝ) (2 : ℝ) (1621860433/2000000000 : ℝ) (6931471803/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg8.2 lg7.1 (by norm_num) (by norm_num)
  · exact cov425 hρ hρr (by linarith) hc

theorem cov423 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1224073747/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5389215643/2621440000 : ℝ) with hb | hb
  · exact ival (1224073747/655360000 : ℝ) (5389215643/2621440000 : ℝ) (295752393/131072000 : ℝ) (2 : ℝ) (9/4 : ℝ) (6931471807/10000000000 : ℝ) (4054651079/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov424 hρ hρr (by linarith) hc

theorem cov422 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (9299669321/5242880000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1224073747/655360000 : ℝ) with hb | hb
  · exact ival (9299669321/5242880000 : ℝ) (1224073747/655360000 : ℝ) (98584131/41943040 : ℝ) (15/8 : ℝ) (9/4 : ℝ) (1571521649/2500000000 : ℝ) (4054651079/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov423 hρ hρr (by linarith) hc

theorem cov421 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4403374333/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (9299669321/5242880000 : ℝ) with hb | hb
  · exact ival (4403374333/2621440000 : ℝ) (9299669321/5242880000 : ℝ) (1281593703/524288000 : ℝ) (7/4 : ℝ) (5/2 : ℝ) (5596157881/10000000000 : ℝ) (4581453657/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov422 hρ hρr (by linarith) hc

theorem cov420 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (17120576677/10485760000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4403374333/2621440000 : ℝ) with hb | hb
  · exact ival (17120576677/10485760000 : ℝ) (4403374333/2621440000 : ℝ) (5224958943/2097152000 : ℝ) (13/8 : ℝ) (5/2 : ℝ) (60688477/125000000 : ℝ) (4581453657/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov421 hρ hρr (by linarith) hc

theorem cov419 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8313828011/5242880000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (17120576677/10485760000 : ℝ) with hb | hb
  · exact ival (8313828011/5242880000 : ℝ) (17120576677/10485760000 : ℝ) (2661771537/1048576000 : ℝ) (13/8 : ℝ) (5/2 : ℝ) (60688477/125000000 : ℝ) (4581453657/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov420 hρ hρr (by linarith) hc

theorem cov418 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (16134735367/10485760000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8313828011/5242880000 : ℝ) with hb | hb
  · exact ival (16134735367/10485760000 : ℝ) (8313828011/5242880000 : ℝ) (1084425441/419430400 : ℝ) (13/8 : ℝ) (5/2 : ℝ) (60688477/125000000 : ℝ) (4581453657/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov419 hρ hρr (by linarith) hc

theorem cov417 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1955226839/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (16134735367/10485760000 : ℝ) with hb | hb
  · exact ival (1955226839/1310720000 : ℝ) (16134735367/10485760000 : ℝ) (690088917/262144000 : ℝ) (3/2 : ℝ) (11/4 : ℝ) (4054651083/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov418 hρ hρr (by linarith) hc

theorem cov416 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (30790708769/20971520000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1955226839/1310720000 : ℝ) with hb | hb
  · exact ival (30790708769/20971520000 : ℝ) (1955226839/1310720000 : ℝ) (11140006803/4194304000 : ℝ) (3/2 : ℝ) (11/4 : ℝ) (4054651083/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov417 hρ hρr (by linarith) hc

theorem cov415 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (15148894057/10485760000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (30790708769/20971520000 : ℝ) with hb | hb
  · exact ival (15148894057/10485760000 : ℝ) (30790708769/20971520000 : ℝ) (5619295467/2097152000 : ℝ) (3/2 : ℝ) (11/4 : ℝ) (4054651083/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov416 hρ hρr (by linarith) hc

theorem cov414 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29804867459/20971520000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (15148894057/10485760000 : ℝ) with hb | hb
  · exact ival (29804867459/20971520000 : ℝ) (15148894057/10485760000 : ℝ) (2267435013/838860800 : ℝ) (3/2 : ℝ) (11/4 : ℝ) (4054651083/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov415 hρ hρr (by linarith) hc

theorem cov413 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7327986701/5242880000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29804867459/20971520000 : ℝ) with hb | hb
  · exact ival (7327986701/5242880000 : ℝ) (29804867459/20971520000 : ℝ) (2858939799/1048576000 : ℝ) (11/8 : ℝ) (11/4 : ℝ) (3184537313/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov414 hρ hρr (by linarith) hc

theorem cov412 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28819026149/20971520000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7327986701/5242880000 : ℝ) with hb | hb
  · exact ival (28819026149/20971520000 : ℝ) (7327986701/5242880000 : ℝ) (11534343327/4194304000 : ℝ) (11/8 : ℝ) (11/4 : ℝ) (3184537313/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov413 hρ hρr (by linarith) hc

theorem cov411 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57145131643/41943040000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28819026149/20971520000 : ℝ) with hb | hb
  · exact ival (57145131643/41943040000 : ℝ) (28819026149/20971520000 : ℝ) (4633454157/1677721600 : ℝ) (11/8 : ℝ) (11/4 : ℝ) (3184537313/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov412 hρ hρr (by linarith) hc

theorem cov410 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14163052747/10485760000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57145131643/41943040000 : ℝ) with hb | hb
  · exact ival (14163052747/10485760000 : ℝ) (57145131643/41943040000 : ℝ) (5816463729/2097152000 : ℝ) (11/8 : ℝ) (11/4 : ℝ) (3184537313/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov411 hρ hρr (by linarith) hc

theorem cov409 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (56159290333/41943040000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14163052747/10485760000 : ℝ) with hb | hb
  · exact ival (56159290333/41943040000 : ℝ) (14163052747/10485760000 : ℝ) (23364439047/8388608000 : ℝ) (11/8 : ℝ) (11/4 : ℝ) (3184537313/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov410 hρ hρr (by linarith) hc

theorem cov408 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27833184839/20971520000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (56159290333/41943040000 : ℝ) with hb | hb
  · exact ival (27833184839/20971520000 : ℝ) (56159290333/41943040000 : ℝ) (11731511589/4194304000 : ℝ) (11/8 : ℝ) (11/4 : ℝ) (3184537313/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov409 hρ hρr (by linarith) hc

theorem cov407 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55173449023/41943040000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27833184839/20971520000 : ℝ) with hb | hb
  · exact ival (55173449023/41943040000 : ℝ) (27833184839/20971520000 : ℝ) (23561607309/8388608000 : ℝ) (11/8 : ℝ) (11/4 : ℝ) (3184537313/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov408 hρ hρr (by linarith) hc

theorem cov406 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3417533023/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55173449023/41943040000 : ℝ) with hb | hb
  · exact ival (3417533023/2621440000 : ℝ) (55173449023/41943040000 : ℝ) (295752393/104857600 : ℝ) (11/8 : ℝ) (11/4 : ℝ) (3184537313/10000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov407 hρ hρr (by linarith) hc

theorem cov405 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (108868136081/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3417533023/2621440000 : ℝ) with hb | hb
  · exact ival (108868136081/83886080000 : ℝ) (3417533023/2621440000 : ℝ) (47418967011/16777216000 : ℝ) (5/4 : ℝ) (11/4 : ℝ) (1115717757/5000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov406 hρ hρr (by linarith) hc

theorem cov404 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (54187607713/41943040000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (108868136081/83886080000 : ℝ) with hb | hb
  · exact ival (54187607713/41943040000 : ℝ) (108868136081/83886080000 : ℝ) (23758775571/8388608000 : ℝ) (5/4 : ℝ) (11/4 : ℝ) (1115717757/5000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov405 hρ hρr (by linarith) hc

theorem cov403 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (107882294771/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (54187607713/41943040000 : ℝ) with hb | hb
  · exact ival (107882294771/83886080000 : ℝ) (54187607713/41943040000 : ℝ) (47616135273/16777216000 : ℝ) (5/4 : ℝ) (11/4 : ℝ) (1115717757/5000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov404 hρ hρr (by linarith) hc

theorem cov402 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (26847343529/20971520000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (107882294771/83886080000 : ℝ) with hb | hb
  · exact ival (26847343529/20971520000 : ℝ) (107882294771/83886080000 : ℝ) (11928679851/4194304000 : ℝ) (5/4 : ℝ) (11/4 : ℝ) (1115717757/5000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov403 hρ hρr (by linarith) hc

theorem cov401 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (106896453461/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (26847343529/20971520000 : ℝ) with hb | hb
  · exact ival (106896453461/83886080000 : ℝ) (26847343529/20971520000 : ℝ) (9562660707/3355443200 : ℝ) (5/4 : ℝ) (11/4 : ℝ) (1115717757/5000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov402 hρ hρr (by linarith) hc

theorem cov400 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (53201766403/41943040000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (106896453461/83886080000 : ℝ) with hb | hb
  · exact ival (53201766403/41943040000 : ℝ) (106896453461/83886080000 : ℝ) (23955943833/8388608000 : ℝ) (5/4 : ℝ) (11/4 : ℝ) (1115717757/5000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov401 hρ hρr (by linarith) hc

theorem cov399 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (105910612151/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (53201766403/41943040000 : ℝ) with hb | hb
  · exact ival (105910612151/83886080000 : ℝ) (53201766403/41943040000 : ℝ) (48010471797/16777216000 : ℝ) (5/4 : ℝ) (11/4 : ℝ) (1115717757/5000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov400 hρ hρr (by linarith) hc

theorem cov398 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (13177211437/10485760000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (105910612151/83886080000 : ℝ) with hb | hb
  · exact ival (13177211437/10485760000 : ℝ) (105910612151/83886080000 : ℝ) (6013631991/2097152000 : ℝ) (5/4 : ℝ) (11/4 : ℝ) (1115717757/5000000000 : ℝ) (1264501139/1250000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov399 hρ hρr (by linarith) hc

theorem cov397 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (104924770841/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (13177211437/10485760000 : ℝ) with hb | hb
  · exact ival (104924770841/83886080000 : ℝ) (13177211437/10485760000 : ℝ) (48207640059/16777216000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov398 hρ hρr (by linarith) hc

theorem cov396 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (52215925093/41943040000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (104924770841/83886080000 : ℝ) with hb | hb
  · exact ival (52215925093/41943040000 : ℝ) (104924770841/83886080000 : ℝ) (4830622419/1677721600 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov397 hρ hρr (by linarith) hc

theorem cov395 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (103938929531/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (52215925093/41943040000 : ℝ) with hb | hb
  · exact ival (103938929531/83886080000 : ℝ) (52215925093/41943040000 : ℝ) (48404808321/16777216000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov396 hρ hρr (by linarith) hc

theorem cov394 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (207384938407/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (103938929531/83886080000 : ℝ) with hb | hb
  · exact ival (207384938407/167772160000 : ℝ) (103938929531/83886080000 : ℝ) (96908200773/33554432000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov395 hρ hρr (by linarith) hc

theorem cov393 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (25861502219/20971520000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (207384938407/167772160000 : ℝ) with hb | hb
  · exact ival (25861502219/20971520000 : ℝ) (207384938407/167772160000 : ℝ) (12125848113/4194304000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov394 hρ hρr (by linarith) hc

theorem cov392 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (206399097097/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (25861502219/20971520000 : ℝ) with hb | hb
  · exact ival (206399097097/167772160000 : ℝ) (25861502219/20971520000 : ℝ) (19421073807/6710886400 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov393 hρ hρr (by linarith) hc

theorem cov391 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (102953088221/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (206399097097/167772160000 : ℝ) with hb | hb
  · exact ival (102953088221/83886080000 : ℝ) (206399097097/167772160000 : ℝ) (48601976583/16777216000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov392 hρ hρr (by linarith) hc

theorem cov390 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (205413255787/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (102953088221/83886080000 : ℝ) with hb | hb
  · exact ival (205413255787/167772160000 : ℝ) (102953088221/83886080000 : ℝ) (97302537297/33554432000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov391 hρ hρr (by linarith) hc

theorem cov389 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (51230083783/41943040000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (205413255787/167772160000 : ℝ) with hb | hb
  · exact ival (51230083783/41943040000 : ℝ) (205413255787/167772160000 : ℝ) (24350280357/8388608000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov390 hρ hρr (by linarith) hc

theorem cov388 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (204427414477/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (51230083783/41943040000 : ℝ) with hb | hb
  · exact ival (204427414477/167772160000 : ℝ) (51230083783/41943040000 : ℝ) (97499705559/33554432000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov389 hρ hρr (by linarith) hc

theorem cov387 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (101967246911/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (204427414477/167772160000 : ℝ) with hb | hb
  · exact ival (101967246911/83886080000 : ℝ) (204427414477/167772160000 : ℝ) (9759828969/3355443200 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov388 hρ hρr (by linarith) hc

theorem cov386 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (203441573167/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (101967246911/83886080000 : ℝ) with hb | hb
  · exact ival (203441573167/167772160000 : ℝ) (101967246911/83886080000 : ℝ) (97696873821/33554432000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov387 hρ hρr (by linarith) hc

theorem cov385 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6342145391/5242880000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (203441573167/167772160000 : ℝ) with hb | hb
  · exact ival (6342145391/5242880000 : ℝ) (203441573167/167772160000 : ℝ) (3056108061/1048576000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov386 hρ hρr (by linarith) hc

theorem cov384 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (202455731857/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6342145391/5242880000 : ℝ) with hb | hb
  · exact ival (202455731857/167772160000 : ℝ) (6342145391/5242880000 : ℝ) (97894042083/33554432000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov385 hρ hρr (by linarith) hc

theorem cov383 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (404418543059/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (202455731857/167772160000 : ℝ) with hb | hb
  · exact ival (404418543059/335544320000 : ℝ) (202455731857/167772160000 : ℝ) (195886668297/67108864000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov384 hρ hρr (by linarith) hc

theorem cov382 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (100981405601/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (404418543059/335544320000 : ℝ) with hb | hb
  · exact ival (100981405601/83886080000 : ℝ) (404418543059/335544320000 : ℝ) (48996313107/16777216000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov383 hρ hρr (by linarith) hc

theorem cov381 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (403432701749/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (100981405601/83886080000 : ℝ) with hb | hb
  · exact ival (403432701749/335544320000 : ℝ) (100981405601/83886080000 : ℝ) (196083836559/67108864000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov382 hρ hρr (by linarith) hc

theorem cov380 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (201469890547/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (403432701749/335544320000 : ℝ) with hb | hb
  · exact ival (201469890547/167772160000 : ℝ) (403432701749/335544320000 : ℝ) (19618242069/6710886400 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov381 hρ hρr (by linarith) hc

theorem cov379 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (402446860439/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (201469890547/167772160000 : ℝ) with hb | hb
  · exact ival (402446860439/335544320000 : ℝ) (201469890547/167772160000 : ℝ) (196281004821/67108864000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov380 hρ hρr (by linarith) hc

theorem cov378 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (50244242473/41943040000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (402446860439/335544320000 : ℝ) with hb | hb
  · exact ival (50244242473/41943040000 : ℝ) (402446860439/335544320000 : ℝ) (24547448619/8388608000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov379 hρ hρr (by linarith) hc

theorem cov377 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (401461019129/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (50244242473/41943040000 : ℝ) with hb | hb
  · exact ival (401461019129/335544320000 : ℝ) (50244242473/41943040000 : ℝ) (196478173083/67108864000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov378 hρ hρr (by linarith) hc

theorem cov376 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (200484049237/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (401461019129/335544320000 : ℝ) with hb | hb
  · exact ival (200484049237/167772160000 : ℝ) (401461019129/335544320000 : ℝ) (98288378607/33554432000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov377 hρ hρr (by linarith) hc

theorem cov375 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (400475177819/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (200484049237/167772160000 : ℝ) with hb | hb
  · exact ival (400475177819/335544320000 : ℝ) (200484049237/167772160000 : ℝ) (39335068269/13421772800 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov376 hρ hρr (by linarith) hc

theorem cov374 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (99995564291/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (400475177819/335544320000 : ℝ) with hb | hb
  · exact ival (99995564291/83886080000 : ℝ) (400475177819/335544320000 : ℝ) (49193481369/16777216000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov375 hρ hρr (by linarith) hc

theorem cov373 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (799471593673/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (99995564291/83886080000 : ℝ) with hb | hb
  · exact ival (799471593673/671088640000 : ℝ) (99995564291/83886080000 : ℝ) (393646435083/134217728000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov374 hρ hρr (by linarith) hc

theorem cov372 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (399489336509/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (799471593673/671088640000 : ℝ) with hb | hb
  · exact ival (399489336509/335544320000 : ℝ) (799471593673/671088640000 : ℝ) (196872509607/67108864000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov373 hρ hρr (by linarith) hc

theorem cov371 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (798485752363/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (399489336509/335544320000 : ℝ) with hb | hb
  · exact ival (798485752363/671088640000 : ℝ) (399489336509/335544320000 : ℝ) (78768720669/26843545600 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov372 hρ hρr (by linarith) hc

theorem cov370 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (199498207927/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (798485752363/671088640000 : ℝ) with hb | hb
  · exact ival (199498207927/167772160000 : ℝ) (798485752363/671088640000 : ℝ) (98485546869/33554432000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov371 hρ hρr (by linarith) hc

theorem cov369 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (797499911053/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (199498207927/167772160000 : ℝ) with hb | hb
  · exact ival (797499911053/671088640000 : ℝ) (199498207927/167772160000 : ℝ) (394040771607/134217728000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov370 hρ hρr (by linarith) hc

theorem cov368 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (398503495199/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (797499911053/671088640000 : ℝ) with hb | hb
  · exact ival (398503495199/335544320000 : ℝ) (797499911053/671088640000 : ℝ) (197069677869/67108864000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov369 hρ hρr (by linarith) hc

theorem cov367 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (796514069743/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (398503495199/335544320000 : ℝ) with hb | hb
  · exact ival (796514069743/671088640000 : ℝ) (398503495199/335544320000 : ℝ) (394237939869/134217728000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov368 hρ hρr (by linarith) hc

theorem cov366 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (24875660909/20971520000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (796514069743/671088640000 : ℝ) with hb | hb
  · exact ival (24875660909/20971520000 : ℝ) (796514069743/671088640000 : ℝ) (98584131/33554432 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov367 hρ hρr (by linarith) hc

theorem cov365 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (795528228433/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (24875660909/20971520000 : ℝ) with hb | hb
  · exact ival (795528228433/671088640000 : ℝ) (24875660909/20971520000 : ℝ) (394435108131/134217728000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov366 hρ hρr (by linarith) hc

theorem cov364 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1590563536211/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (795528228433/671088640000 : ℝ) with hb | hb
  · exact ival (1590563536211/1342177280000 : ℝ) (795528228433/671088640000 : ℝ) (788968800393/268435456000 : ℝ) (5/4 : ℝ) (3 : ℝ) (1115717757/5000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov365 hρ hρr (by linarith) hc

theorem cov363 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (397517653889/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1590563536211/1342177280000 : ℝ) with hb | hb
  · exact ival (397517653889/335544320000 : ℝ) (1590563536211/1342177280000 : ℝ) (197266846131/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov364 hρ hρr (by linarith) hc

theorem cov362 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1589577694901/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (397517653889/335544320000 : ℝ) with hb | hb
  · exact ival (1589577694901/1342177280000 : ℝ) (397517653889/335544320000 : ℝ) (157833193731/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov363 hρ hρr (by linarith) hc

theorem cov361 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (794542387123/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1589577694901/1342177280000 : ℝ) with hb | hb
  · exact ival (794542387123/671088640000 : ℝ) (1589577694901/1342177280000 : ℝ) (394632276393/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov362 hρ hρr (by linarith) hc

theorem cov360 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1588591853591/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (794542387123/671088640000 : ℝ) with hb | hb
  · exact ival (1588591853591/1342177280000 : ℝ) (794542387123/671088640000 : ℝ) (789363136917/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov361 hρ hρr (by linarith) hc

theorem cov359 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (198512366617/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1588591853591/1342177280000 : ℝ) with hb | hb
  · exact ival (198512366617/167772160000 : ℝ) (1588591853591/1342177280000 : ℝ) (98682715131/33554432000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov360 hρ hρr (by linarith) hc

theorem cov358 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1587606012281/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (198512366617/167772160000 : ℝ) with hb | hb
  · exact ival (1587606012281/1342177280000 : ℝ) (198512366617/167772160000 : ℝ) (789560305179/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov359 hρ hρr (by linarith) hc

theorem cov357 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (793556545813/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1587606012281/1342177280000 : ℝ) with hb | hb
  · exact ival (793556545813/671088640000 : ℝ) (1587606012281/1342177280000 : ℝ) (78965888931/26843545600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov358 hρ hρr (by linarith) hc

theorem cov356 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1586620170971/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (793556545813/671088640000 : ℝ) with hb | hb
  · exact ival (1586620170971/1342177280000 : ℝ) (793556545813/671088640000 : ℝ) (789757473441/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov357 hρ hρr (by linarith) hc

theorem cov355 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (396531812579/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1586620170971/1342177280000 : ℝ) with hb | hb
  · exact ival (396531812579/335544320000 : ℝ) (1586620170971/1342177280000 : ℝ) (197464014393/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov356 hρ hρr (by linarith) hc

theorem cov354 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1585634329661/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (396531812579/335544320000 : ℝ) with hb | hb
  · exact ival (1585634329661/1342177280000 : ℝ) (396531812579/335544320000 : ℝ) (789954641703/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov355 hρ hρr (by linarith) hc

theorem cov353 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (792570704503/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1585634329661/1342177280000 : ℝ) with hb | hb
  · exact ival (792570704503/671088640000 : ℝ) (1585634329661/1342177280000 : ℝ) (395026612917/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov354 hρ hρr (by linarith) hc

theorem cov352 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1584648488351/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (792570704503/671088640000 : ℝ) with hb | hb
  · exact ival (1584648488351/1342177280000 : ℝ) (792570704503/671088640000 : ℝ) (158030361993/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov353 hρ hρr (by linarith) hc

theorem cov351 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (99009722981/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1584648488351/1342177280000 : ℝ) with hb | hb
  · exact ival (99009722981/83886080000 : ℝ) (1584648488351/1342177280000 : ℝ) (49390649631/16777216000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov352 hρ hρr (by linarith) hc

theorem cov350 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1583662647041/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (99009722981/83886080000 : ℝ) with hb | hb
  · exact ival (1583662647041/1342177280000 : ℝ) (99009722981/83886080000 : ℝ) (790348978227/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov351 hρ hρr (by linarith) hc

theorem cov349 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (791584863193/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1583662647041/1342177280000 : ℝ) with hb | hb
  · exact ival (791584863193/671088640000 : ℝ) (1583662647041/1342177280000 : ℝ) (395223781179/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov350 hρ hρr (by linarith) hc

theorem cov348 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1582676805731/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (791584863193/671088640000 : ℝ) with hb | hb
  · exact ival (1582676805731/1342177280000 : ℝ) (791584863193/671088640000 : ℝ) (790546146489/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov349 hρ hρr (by linarith) hc

theorem cov347 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (395545971269/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1582676805731/1342177280000 : ℝ) with hb | hb
  · exact ival (395545971269/335544320000 : ℝ) (1582676805731/1342177280000 : ℝ) (39532236531/13421772800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov348 hρ hρr (by linarith) hc

theorem cov346 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1581690964421/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (395545971269/335544320000 : ℝ) with hb | hb
  · exact ival (1581690964421/1342177280000 : ℝ) (395545971269/335544320000 : ℝ) (790743314751/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov347 hρ hρr (by linarith) hc

theorem cov345 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (790599021883/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1581690964421/1342177280000 : ℝ) with hb | hb
  · exact ival (790599021883/671088640000 : ℝ) (1581690964421/1342177280000 : ℝ) (395420949441/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov346 hρ hρr (by linarith) hc

theorem cov344 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1580705123111/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (790599021883/671088640000 : ℝ) with hb | hb
  · exact ival (1580705123111/1342177280000 : ℝ) (790599021883/671088640000 : ℝ) (790940483013/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov345 hρ hρr (by linarith) hc

theorem cov343 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (197526525307/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1580705123111/1342177280000 : ℝ) with hb | hb
  · exact ival (197526525307/167772160000 : ℝ) (1580705123111/1342177280000 : ℝ) (98879883393/33554432000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov344 hρ hρr (by linarith) hc

theorem cov342 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1579719281801/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (197526525307/167772160000 : ℝ) with hb | hb
  · exact ival (1579719281801/1342177280000 : ℝ) (197526525307/167772160000 : ℝ) (31645506051/10737418240 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov343 hρ hρr (by linarith) hc

theorem cov341 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (789613180573/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1579719281801/1342177280000 : ℝ) with hb | hb
  · exact ival (789613180573/671088640000 : ℝ) (1579719281801/1342177280000 : ℝ) (395618117703/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov342 hρ hρr (by linarith) hc

theorem cov340 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1578733440491/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (789613180573/671088640000 : ℝ) with hb | hb
  · exact ival (1578733440491/1342177280000 : ℝ) (789613180573/671088640000 : ℝ) (791334819537/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov341 hρ hρr (by linarith) hc

theorem cov339 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (394560129959/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1578733440491/1342177280000 : ℝ) with hb | hb
  · exact ival (394560129959/335544320000 : ℝ) (1578733440491/1342177280000 : ℝ) (197858350917/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov340 hρ hρr (by linarith) hc

theorem cov338 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1577747599181/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (394560129959/335544320000 : ℝ) with hb | hb
  · exact ival (1577747599181/1342177280000 : ℝ) (394560129959/335544320000 : ℝ) (791531987799/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov339 hρ hρr (by linarith) hc

theorem cov337 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (788627339263/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1577747599181/1342177280000 : ℝ) with hb | hb
  · exact ival (788627339263/671088640000 : ℝ) (1577747599181/1342177280000 : ℝ) (79163057193/26843545600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov338 hρ hρr (by linarith) hc

theorem cov336 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1576761757871/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (788627339263/671088640000 : ℝ) with hb | hb
  · exact ival (1576761757871/1342177280000 : ℝ) (788627339263/671088640000 : ℝ) (791729156061/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov337 hρ hρr (by linarith) hc

theorem cov335 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (49258401163/41943040000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1576761757871/1342177280000 : ℝ) with hb | hb
  · exact ival (49258401163/41943040000 : ℝ) (1576761757871/1342177280000 : ℝ) (24744616881/8388608000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov336 hρ hρr (by linarith) hc

theorem cov334 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1575775916561/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (49258401163/41943040000 : ℝ) with hb | hb
  · exact ival (1575775916561/1342177280000 : ℝ) (49258401163/41943040000 : ℝ) (791926324323/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov335 hρ hρr (by linarith) hc

theorem cov333 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (787641497953/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1575775916561/1342177280000 : ℝ) with hb | hb
  · exact ival (787641497953/671088640000 : ℝ) (1575775916561/1342177280000 : ℝ) (396012454227/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov334 hρ hρr (by linarith) hc

theorem cov332 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1574790075251/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (787641497953/671088640000 : ℝ) with hb | hb
  · exact ival (1574790075251/1342177280000 : ℝ) (787641497953/671088640000 : ℝ) (158424698517/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov333 hρ hρr (by linarith) hc

theorem cov331 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (393574288649/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1574790075251/1342177280000 : ℝ) with hb | hb
  · exact ival (393574288649/335544320000 : ℝ) (1574790075251/1342177280000 : ℝ) (198055519179/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov332 hρ hρr (by linarith) hc

theorem cov330 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1573804233941/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (393574288649/335544320000 : ℝ) with hb | hb
  · exact ival (1573804233941/1342177280000 : ℝ) (393574288649/335544320000 : ℝ) (792320660847/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov331 hρ hρr (by linarith) hc

theorem cov329 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (786655656643/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1573804233941/1342177280000 : ℝ) with hb | hb
  · exact ival (786655656643/671088640000 : ℝ) (1573804233941/1342177280000 : ℝ) (396209622489/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov330 hρ hρr (by linarith) hc

theorem cov328 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1572818392631/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (786655656643/671088640000 : ℝ) with hb | hb
  · exact ival (1572818392631/1342177280000 : ℝ) (786655656643/671088640000 : ℝ) (792517829109/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov329 hρ hρr (by linarith) hc

theorem cov327 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (196540683997/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1572818392631/1342177280000 : ℝ) with hb | hb
  · exact ival (196540683997/167772160000 : ℝ) (1572818392631/1342177280000 : ℝ) (19815410331/6710886400 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov328 hρ hρr (by linarith) hc

theorem cov326 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1571832551321/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (196540683997/167772160000 : ℝ) with hb | hb
  · exact ival (1571832551321/1342177280000 : ℝ) (196540683997/167772160000 : ℝ) (792714997371/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov327 hρ hρr (by linarith) hc

theorem cov325 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (785669815333/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1571832551321/1342177280000 : ℝ) with hb | hb
  · exact ival (785669815333/671088640000 : ℝ) (1571832551321/1342177280000 : ℝ) (396406790751/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov326 hρ hρr (by linarith) hc

theorem cov324 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1570846710011/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (785669815333/671088640000 : ℝ) with hb | hb
  · exact ival (1570846710011/1342177280000 : ℝ) (785669815333/671088640000 : ℝ) (792912165633/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov325 hρ hρr (by linarith) hc

theorem cov323 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (392588447339/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1570846710011/1342177280000 : ℝ) with hb | hb
  · exact ival (392588447339/335544320000 : ℝ) (1570846710011/1342177280000 : ℝ) (198252687441/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov324 hρ hρr (by linarith) hc

theorem cov322 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1569860868701/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (392588447339/335544320000 : ℝ) with hb | hb
  · exact ival (1569860868701/1342177280000 : ℝ) (392588447339/335544320000 : ℝ) (158621866779/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov323 hρ hρr (by linarith) hc

theorem cov321 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (784683974023/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1569860868701/1342177280000 : ℝ) with hb | hb
  · exact ival (784683974023/671088640000 : ℝ) (1569860868701/1342177280000 : ℝ) (396603959013/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov322 hρ hρr (by linarith) hc

theorem cov320 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1568875027391/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (784683974023/671088640000 : ℝ) with hb | hb
  · exact ival (1568875027391/1342177280000 : ℝ) (784683974023/671088640000 : ℝ) (793306502157/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov321 hρ hρr (by linarith) hc

theorem cov319 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (98023881671/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1568875027391/1342177280000 : ℝ) with hb | hb
  · exact ival (98023881671/83886080000 : ℝ) (1568875027391/1342177280000 : ℝ) (49587817893/16777216000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov320 hρ hρr (by linarith) hc

theorem cov318 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1567889186081/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (98023881671/83886080000 : ℝ) with hb | hb
  · exact ival (1567889186081/1342177280000 : ℝ) (98023881671/83886080000 : ℝ) (793503670419/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov319 hρ hρr (by linarith) hc

theorem cov317 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (783698132713/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1567889186081/1342177280000 : ℝ) with hb | hb
  · exact ival (783698132713/671088640000 : ℝ) (1567889186081/1342177280000 : ℝ) (15872045091/5368709120 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov318 hρ hρr (by linarith) hc

theorem cov316 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1566903344771/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (783698132713/671088640000 : ℝ) with hb | hb
  · exact ival (1566903344771/1342177280000 : ℝ) (783698132713/671088640000 : ℝ) (793700838681/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov317 hρ hρr (by linarith) hc

theorem cov315 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (391602606029/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1566903344771/1342177280000 : ℝ) with hb | hb
  · exact ival (391602606029/335544320000 : ℝ) (1566903344771/1342177280000 : ℝ) (198449855703/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov316 hρ hρr (by linarith) hc

theorem cov314 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1565917503461/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (391602606029/335544320000 : ℝ) with hb | hb
  · exact ival (1565917503461/1342177280000 : ℝ) (391602606029/335544320000 : ℝ) (793898006943/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov315 hρ hρr (by linarith) hc

theorem cov313 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (782712291403/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1565917503461/1342177280000 : ℝ) with hb | hb
  · exact ival (782712291403/671088640000 : ℝ) (1565917503461/1342177280000 : ℝ) (396998295537/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov314 hρ hρr (by linarith) hc

theorem cov312 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1564931662151/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (782712291403/671088640000 : ℝ) with hb | hb
  · exact ival (1564931662151/1342177280000 : ℝ) (782712291403/671088640000 : ℝ) (158819035041/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov313 hρ hρr (by linarith) hc

theorem cov311 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (195554842687/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1564931662151/1342177280000 : ℝ) with hb | hb
  · exact ival (195554842687/167772160000 : ℝ) (1564931662151/1342177280000 : ℝ) (99274219917/33554432000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov312 hρ hρr (by linarith) hc

theorem cov310 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1563945820841/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (195554842687/167772160000 : ℝ) with hb | hb
  · exact ival (1563945820841/1342177280000 : ℝ) (195554842687/167772160000 : ℝ) (794292343467/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov311 hρ hρr (by linarith) hc

theorem cov309 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (781726450093/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1563945820841/1342177280000 : ℝ) with hb | hb
  · exact ival (781726450093/671088640000 : ℝ) (1563945820841/1342177280000 : ℝ) (397195463799/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov310 hρ hρr (by linarith) hc

theorem cov308 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1562959979531/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (781726450093/671088640000 : ℝ) with hb | hb
  · exact ival (1562959979531/1342177280000 : ℝ) (781726450093/671088640000 : ℝ) (794489511729/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov309 hρ hρr (by linarith) hc

theorem cov307 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (390616764719/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1562959979531/1342177280000 : ℝ) with hb | hb
  · exact ival (390616764719/335544320000 : ℝ) (1562959979531/1342177280000 : ℝ) (39729404793/13421772800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov308 hρ hρr (by linarith) hc

theorem cov306 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1561974138221/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (390616764719/335544320000 : ℝ) with hb | hb
  · exact ival (1561974138221/1342177280000 : ℝ) (390616764719/335544320000 : ℝ) (794686679991/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov307 hρ hρr (by linarith) hc

theorem cov305 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (780740608783/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1561974138221/1342177280000 : ℝ) with hb | hb
  · exact ival (780740608783/671088640000 : ℝ) (1561974138221/1342177280000 : ℝ) (397392632061/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov306 hρ hρr (by linarith) hc

theorem cov304 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1560988296911/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (780740608783/671088640000 : ℝ) with hb | hb
  · exact ival (1560988296911/1342177280000 : ℝ) (780740608783/671088640000 : ℝ) (794883848253/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov305 hρ hρr (by linarith) hc

theorem cov303 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12191370127/10485760000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1560988296911/1342177280000 : ℝ) with hb | hb
  · exact ival (12191370127/10485760000 : ℝ) (1560988296911/1342177280000 : ℝ) (6210800253/2097152000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov304 hρ hρr (by linarith) hc

theorem cov302 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1560002455601/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12191370127/10485760000 : ℝ) with hb | hb
  · exact ival (1560002455601/1342177280000 : ℝ) (12191370127/10485760000 : ℝ) (159016203303/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov303 hρ hρr (by linarith) hc

theorem cov301 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (779754767473/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1560002455601/1342177280000 : ℝ) with hb | hb
  · exact ival (779754767473/671088640000 : ℝ) (1560002455601/1342177280000 : ℝ) (397589800323/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov302 hρ hρr (by linarith) hc

theorem cov300 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1559016614291/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (779754767473/671088640000 : ℝ) with hb | hb
  · exact ival (1559016614291/1342177280000 : ℝ) (779754767473/671088640000 : ℝ) (795278184777/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov301 hρ hρr (by linarith) hc

theorem cov299 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (389630923409/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1559016614291/1342177280000 : ℝ) with hb | hb
  · exact ival (389630923409/335544320000 : ℝ) (1559016614291/1342177280000 : ℝ) (198844192227/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov300 hρ hρr (by linarith) hc

theorem cov298 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1558030772981/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (389630923409/335544320000 : ℝ) with hb | hb
  · exact ival (1558030772981/1342177280000 : ℝ) (389630923409/335544320000 : ℝ) (795475353039/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov299 hρ hρr (by linarith) hc

theorem cov297 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (778768926163/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1558030772981/1342177280000 : ℝ) with hb | hb
  · exact ival (778768926163/671088640000 : ℝ) (1558030772981/1342177280000 : ℝ) (79557393717/26843545600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov298 hρ hρr (by linarith) hc

theorem cov296 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1557044931671/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (778768926163/671088640000 : ℝ) with hb | hb
  · exact ival (1557044931671/1342177280000 : ℝ) (778768926163/671088640000 : ℝ) (795672521301/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov297 hρ hρr (by linarith) hc

theorem cov295 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (194569001377/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1557044931671/1342177280000 : ℝ) with hb | hb
  · exact ival (194569001377/167772160000 : ℝ) (1557044931671/1342177280000 : ℝ) (99471388179/33554432000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov296 hρ hρr (by linarith) hc

theorem cov294 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1556059090361/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (194569001377/167772160000 : ℝ) with hb | hb
  · exact ival (1556059090361/1342177280000 : ℝ) (194569001377/167772160000 : ℝ) (795869689563/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov295 hρ hρr (by linarith) hc

theorem cov293 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (777783084853/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1556059090361/1342177280000 : ℝ) with hb | hb
  · exact ival (777783084853/671088640000 : ℝ) (1556059090361/1342177280000 : ℝ) (397984136847/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov294 hρ hρr (by linarith) hc

theorem cov292 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1555073249051/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (777783084853/671088640000 : ℝ) with hb | hb
  · exact ival (1555073249051/1342177280000 : ℝ) (777783084853/671088640000 : ℝ) (31842674313/10737418240 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov293 hρ hρr (by linarith) hc

theorem cov291 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (388645082099/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1555073249051/1342177280000 : ℝ) with hb | hb
  · exact ival (388645082099/335544320000 : ℝ) (1555073249051/1342177280000 : ℝ) (199041360489/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov292 hρ hρr (by linarith) hc

theorem cov290 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1554087407741/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (388645082099/335544320000 : ℝ) with hb | hb
  · exact ival (1554087407741/1342177280000 : ℝ) (388645082099/335544320000 : ℝ) (796264026087/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov291 hρ hρr (by linarith) hc

theorem cov289 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (776797243543/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1554087407741/1342177280000 : ℝ) with hb | hb
  · exact ival (776797243543/671088640000 : ℝ) (1554087407741/1342177280000 : ℝ) (398181305109/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov290 hρ hρr (by linarith) hc

theorem cov288 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1553101566431/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (776797243543/671088640000 : ℝ) with hb | hb
  · exact ival (1553101566431/1342177280000 : ℝ) (776797243543/671088640000 : ℝ) (796461194349/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov289 hρ hρr (by linarith) hc

theorem cov287 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (97038040361/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1553101566431/1342177280000 : ℝ) with hb | hb
  · exact ival (97038040361/83886080000 : ℝ) (1553101566431/1342177280000 : ℝ) (9956997231/3355443200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov288 hρ hρr (by linarith) hc

theorem cov286 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1552115725121/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (97038040361/83886080000 : ℝ) with hb | hb
  · exact ival (1552115725121/1342177280000 : ℝ) (97038040361/83886080000 : ℝ) (796658362611/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov287 hρ hρr (by linarith) hc

theorem cov285 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (775811402233/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1552115725121/1342177280000 : ℝ) with hb | hb
  · exact ival (775811402233/671088640000 : ℝ) (1552115725121/1342177280000 : ℝ) (398378473371/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov286 hρ hρr (by linarith) hc

theorem cov284 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1551129883811/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (775811402233/671088640000 : ℝ) with hb | hb
  · exact ival (1551129883811/1342177280000 : ℝ) (775811402233/671088640000 : ℝ) (796855530873/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov285 hρ hρr (by linarith) hc

theorem cov283 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (387659240789/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1551129883811/1342177280000 : ℝ) with hb | hb
  · exact ival (387659240789/335544320000 : ℝ) (1551129883811/1342177280000 : ℝ) (199238528751/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov284 hρ hρr (by linarith) hc

theorem cov282 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1550144042501/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (387659240789/335544320000 : ℝ) with hb | hb
  · exact ival (1550144042501/1342177280000 : ℝ) (387659240789/335544320000 : ℝ) (159410539827/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov283 hρ hρr (by linarith) hc

theorem cov281 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (774825560923/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1550144042501/1342177280000 : ℝ) with hb | hb
  · exact ival (774825560923/671088640000 : ℝ) (1550144042501/1342177280000 : ℝ) (398575641633/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov282 hρ hρr (by linarith) hc

theorem cov280 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1549158201191/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (774825560923/671088640000 : ℝ) with hb | hb
  · exact ival (1549158201191/1342177280000 : ℝ) (774825560923/671088640000 : ℝ) (797249867397/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov281 hρ hρr (by linarith) hc

theorem cov279 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (193583160067/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1549158201191/1342177280000 : ℝ) with hb | hb
  · exact ival (193583160067/167772160000 : ℝ) (1549158201191/1342177280000 : ℝ) (99668556441/33554432000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov280 hρ hρr (by linarith) hc

theorem cov278 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1548172359881/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (193583160067/167772160000 : ℝ) with hb | hb
  · exact ival (1548172359881/1342177280000 : ℝ) (193583160067/167772160000 : ℝ) (797447035659/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov279 hρ hρr (by linarith) hc

theorem cov277 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (773839719613/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1548172359881/1342177280000 : ℝ) with hb | hb
  · exact ival (773839719613/671088640000 : ℝ) (1548172359881/1342177280000 : ℝ) (79754561979/26843545600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov278 hρ hρr (by linarith) hc

theorem cov276 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1547186518571/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (773839719613/671088640000 : ℝ) with hb | hb
  · exact ival (1547186518571/1342177280000 : ℝ) (773839719613/671088640000 : ℝ) (797644203921/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov277 hρ hρr (by linarith) hc

theorem cov275 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (386673399479/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1547186518571/1342177280000 : ℝ) with hb | hb
  · exact ival (386673399479/335544320000 : ℝ) (1547186518571/1342177280000 : ℝ) (199435697013/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov276 hρ hρr (by linarith) hc

theorem cov274 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1546200677261/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (386673399479/335544320000 : ℝ) with hb | hb
  · exact ival (1546200677261/1342177280000 : ℝ) (386673399479/335544320000 : ℝ) (797841372183/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov275 hρ hρr (by linarith) hc

theorem cov273 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (772853878303/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1546200677261/1342177280000 : ℝ) with hb | hb
  · exact ival (772853878303/671088640000 : ℝ) (1546200677261/1342177280000 : ℝ) (398969978157/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov274 hρ hρr (by linarith) hc

theorem cov272 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1545214835951/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (772853878303/671088640000 : ℝ) with hb | hb
  · exact ival (1545214835951/1342177280000 : ℝ) (772853878303/671088640000 : ℝ) (159607708089/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov273 hρ hρr (by linarith) hc

theorem cov271 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (48272559853/41943040000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1545214835951/1342177280000 : ℝ) with hb | hb
  · exact ival (48272559853/41943040000 : ℝ) (1545214835951/1342177280000 : ℝ) (24941785143/8388608000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov272 hρ hρr (by linarith) hc

theorem cov270 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1544228994641/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (48272559853/41943040000 : ℝ) with hb | hb
  · exact ival (1544228994641/1342177280000 : ℝ) (48272559853/41943040000 : ℝ) (798235708707/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov271 hρ hρr (by linarith) hc

theorem cov269 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (771868036993/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1544228994641/1342177280000 : ℝ) with hb | hb
  · exact ival (771868036993/671088640000 : ℝ) (1544228994641/1342177280000 : ℝ) (399167146419/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov270 hρ hρr (by linarith) hc

theorem cov268 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1543243153331/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (771868036993/671088640000 : ℝ) with hb | hb
  · exact ival (1543243153331/1342177280000 : ℝ) (771868036993/671088640000 : ℝ) (798432876969/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov269 hρ hρr (by linarith) hc

theorem cov267 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (385687558169/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1543243153331/1342177280000 : ℝ) with hb | hb
  · exact ival (385687558169/335544320000 : ℝ) (1543243153331/1342177280000 : ℝ) (7985314611/2684354560 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov268 hρ hρr (by linarith) hc

theorem cov266 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1542257312021/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (385687558169/335544320000 : ℝ) with hb | hb
  · exact ival (1542257312021/1342177280000 : ℝ) (385687558169/335544320000 : ℝ) (798630045231/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov267 hρ hρr (by linarith) hc

theorem cov265 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (770882195683/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1542257312021/1342177280000 : ℝ) with hb | hb
  · exact ival (770882195683/671088640000 : ℝ) (1542257312021/1342177280000 : ℝ) (399364314681/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov266 hρ hρr (by linarith) hc

theorem cov264 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1541271470711/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (770882195683/671088640000 : ℝ) with hb | hb
  · exact ival (1541271470711/1342177280000 : ℝ) (770882195683/671088640000 : ℝ) (798827213493/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov265 hρ hρr (by linarith) hc

theorem cov263 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (192597318757/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1541271470711/1342177280000 : ℝ) with hb | hb
  · exact ival (192597318757/167772160000 : ℝ) (1541271470711/1342177280000 : ℝ) (99865724703/33554432000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov264 hρ hρr (by linarith) hc

theorem cov262 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1540285629401/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (192597318757/167772160000 : ℝ) with hb | hb
  · exact ival (1540285629401/1342177280000 : ℝ) (192597318757/167772160000 : ℝ) (159804876351/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov263 hρ hρr (by linarith) hc

theorem cov261 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (769896354373/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1540285629401/1342177280000 : ℝ) with hb | hb
  · exact ival (769896354373/671088640000 : ℝ) (1540285629401/1342177280000 : ℝ) (399561482943/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov262 hρ hρr (by linarith) hc

theorem cov260 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1539299788091/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (769896354373/671088640000 : ℝ) with hb | hb
  · exact ival (1539299788091/1342177280000 : ℝ) (769896354373/671088640000 : ℝ) (799221550017/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov261 hρ hρr (by linarith) hc

theorem cov259 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (384701716859/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1539299788091/1342177280000 : ℝ) with hb | hb
  · exact ival (384701716859/335544320000 : ℝ) (1539299788091/1342177280000 : ℝ) (199830033537/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov260 hρ hρr (by linarith) hc

theorem cov258 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1538313946781/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (384701716859/335544320000 : ℝ) with hb | hb
  · exact ival (1538313946781/1342177280000 : ℝ) (384701716859/335544320000 : ℝ) (799418718279/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov259 hρ hρr (by linarith) hc

theorem cov257 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (768910513063/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1538313946781/1342177280000 : ℝ) with hb | hb
  · exact ival (768910513063/671088640000 : ℝ) (1538313946781/1342177280000 : ℝ) (79951730241/26843545600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov258 hρ hρr (by linarith) hc

theorem cov256 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1537328105471/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (768910513063/671088640000 : ℝ) with hb | hb
  · exact ival (1537328105471/1342177280000 : ℝ) (768910513063/671088640000 : ℝ) (799615886541/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov257 hρ hρr (by linarith) hc

theorem cov255 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (96052199051/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1537328105471/1342177280000 : ℝ) with hb | hb
  · exact ival (96052199051/83886080000 : ℝ) (1537328105471/1342177280000 : ℝ) (49982154417/16777216000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov256 hρ hρr (by linarith) hc

theorem cov254 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1536342264161/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (96052199051/83886080000 : ℝ) with hb | hb
  · exact ival (1536342264161/1342177280000 : ℝ) (96052199051/83886080000 : ℝ) (799813054803/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov255 hρ hρr (by linarith) hc

theorem cov253 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (767924671753/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1536342264161/1342177280000 : ℝ) with hb | hb
  · exact ival (767924671753/671088640000 : ℝ) (1536342264161/1342177280000 : ℝ) (399955819467/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov254 hρ hρr (by linarith) hc

theorem cov252 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1535356422851/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (767924671753/671088640000 : ℝ) with hb | hb
  · exact ival (1535356422851/1342177280000 : ℝ) (767924671753/671088640000 : ℝ) (160002044613/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov253 hρ hρr (by linarith) hc

theorem cov251 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (383715875549/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1535356422851/1342177280000 : ℝ) with hb | hb
  · exact ival (383715875549/335544320000 : ℝ) (1535356422851/1342177280000 : ℝ) (200027201799/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov252 hρ hρr (by linarith) hc

theorem cov250 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1534370581541/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (383715875549/335544320000 : ℝ) with hb | hb
  · exact ival (1534370581541/1342177280000 : ℝ) (383715875549/335544320000 : ℝ) (800207391327/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov251 hρ hρr (by linarith) hc

theorem cov249 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (766938830443/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1534370581541/1342177280000 : ℝ) with hb | hb
  · exact ival (766938830443/671088640000 : ℝ) (1534370581541/1342177280000 : ℝ) (400152987729/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov250 hρ hρr (by linarith) hc

theorem cov248 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1533384740231/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (766938830443/671088640000 : ℝ) with hb | hb
  · exact ival (1533384740231/1342177280000 : ℝ) (766938830443/671088640000 : ℝ) (800404559589/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov249 hρ hρr (by linarith) hc

theorem cov247 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (191611477447/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1533384740231/1342177280000 : ℝ) with hb | hb
  · exact ival (191611477447/167772160000 : ℝ) (1533384740231/1342177280000 : ℝ) (20012578593/6710886400 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov248 hρ hρr (by linarith) hc

theorem cov246 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1532398898921/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (191611477447/167772160000 : ℝ) with hb | hb
  · exact ival (1532398898921/1342177280000 : ℝ) (191611477447/167772160000 : ℝ) (800601727851/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov247 hρ hρr (by linarith) hc

theorem cov245 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (765952989133/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1532398898921/1342177280000 : ℝ) with hb | hb
  · exact ival (765952989133/671088640000 : ℝ) (1532398898921/1342177280000 : ℝ) (400350155991/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov246 hρ hρr (by linarith) hc

theorem cov244 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1531413057611/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (765952989133/671088640000 : ℝ) with hb | hb
  · exact ival (1531413057611/1342177280000 : ℝ) (765952989133/671088640000 : ℝ) (800798896113/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov245 hρ hρr (by linarith) hc

theorem cov243 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (382730034239/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1531413057611/1342177280000 : ℝ) with hb | hb
  · exact ival (382730034239/335544320000 : ℝ) (1531413057611/1342177280000 : ℝ) (200224370061/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov244 hρ hρr (by linarith) hc

theorem cov242 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1530427216301/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (382730034239/335544320000 : ℝ) with hb | hb
  · exact ival (1530427216301/1342177280000 : ℝ) (382730034239/335544320000 : ℝ) (6407968515/2147483648 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov243 hρ hρr (by linarith) hc

theorem cov241 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (764967147823/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1530427216301/1342177280000 : ℝ) with hb | hb
  · exact ival (764967147823/671088640000 : ℝ) (1530427216301/1342177280000 : ℝ) (400547324253/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov242 hρ hρr (by linarith) hc

theorem cov240 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1529441374991/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (764967147823/671088640000 : ℝ) with hb | hb
  · exact ival (1529441374991/1342177280000 : ℝ) (764967147823/671088640000 : ℝ) (801193232637/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov241 hρ hρr (by linarith) hc

theorem cov239 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23889819599/20971520000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1529441374991/1342177280000 : ℝ) with hb | hb
  · exact ival (23889819599/20971520000 : ℝ) (1529441374991/1342177280000 : ℝ) (12520184637/4194304000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov240 hρ hρr (by linarith) hc

theorem cov238 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1528455533681/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23889819599/20971520000 : ℝ) with hb | hb
  · exact ival (1528455533681/1342177280000 : ℝ) (23889819599/20971520000 : ℝ) (801390400899/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov239 hρ hρr (by linarith) hc

theorem cov237 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (763981306513/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1528455533681/1342177280000 : ℝ) with hb | hb
  · exact ival (763981306513/671088640000 : ℝ) (1528455533681/1342177280000 : ℝ) (80148898503/26843545600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov238 hρ hρr (by linarith) hc

theorem cov236 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3055432305397/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (763981306513/671088640000 : ℝ) with hb | hb
  · exact ival (3055432305397/2684354560000 : ℝ) (763981306513/671088640000 : ℝ) (1603076554191/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov237 hρ hρr (by linarith) hc

theorem cov235 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1527469692371/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3055432305397/2684354560000 : ℝ) with hb | hb
  · exact ival (1527469692371/1342177280000 : ℝ) (3055432305397/2684354560000 : ℝ) (801587569161/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov236 hρ hρr (by linarith) hc

theorem cov234 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3054446464087/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1527469692371/1342177280000 : ℝ) with hb | hb
  · exact ival (3054446464087/2684354560000 : ℝ) (1527469692371/1342177280000 : ℝ) (1603273722453/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov235 hρ hρr (by linarith) hc

theorem cov233 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (381744192929/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3054446464087/2684354560000 : ℝ) with hb | hb
  · exact ival (381744192929/335544320000 : ℝ) (3054446464087/2684354560000 : ℝ) (200421538323/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov234 hρ hρr (by linarith) hc

theorem cov232 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3053460622777/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (381744192929/335544320000 : ℝ) with hb | hb
  · exact ival (3053460622777/2684354560000 : ℝ) (381744192929/335544320000 : ℝ) (320694178143/107374182400 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov233 hρ hρr (by linarith) hc

theorem cov231 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1526483851061/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3053460622777/2684354560000 : ℝ) with hb | hb
  · exact ival (1526483851061/1342177280000 : ℝ) (3053460622777/2684354560000 : ℝ) (801784737423/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov232 hρ hρr (by linarith) hc

theorem cov230 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3052474781467/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1526483851061/1342177280000 : ℝ) with hb | hb
  · exact ival (3052474781467/2684354560000 : ℝ) (1526483851061/1342177280000 : ℝ) (1603668058977/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov231 hρ hρr (by linarith) hc

theorem cov229 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (762995465203/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3052474781467/2684354560000 : ℝ) with hb | hb
  · exact ival (762995465203/671088640000 : ℝ) (3052474781467/2684354560000 : ℝ) (400941660777/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov230 hρ hρr (by linarith) hc

theorem cov228 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3051488940157/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (762995465203/671088640000 : ℝ) with hb | hb
  · exact ival (3051488940157/2684354560000 : ℝ) (762995465203/671088640000 : ℝ) (1603865227239/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov229 hρ hρr (by linarith) hc

theorem cov227 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1525498009751/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3051488940157/2684354560000 : ℝ) with hb | hb
  · exact ival (1525498009751/1342177280000 : ℝ) (3051488940157/2684354560000 : ℝ) (160396381137/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov228 hρ hρr (by linarith) hc

theorem cov226 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3050503098847/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1525498009751/1342177280000 : ℝ) with hb | hb
  · exact ival (3050503098847/2684354560000 : ℝ) (1525498009751/1342177280000 : ℝ) (1604062395501/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov227 hρ hρr (by linarith) hc

theorem cov225 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (190625636137/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3050503098847/2684354560000 : ℝ) with hb | hb
  · exact ival (190625636137/167772160000 : ℝ) (3050503098847/2684354560000 : ℝ) (100260061227/33554432000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov226 hρ hρr (by linarith) hc

theorem cov224 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3049517257537/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (190625636137/167772160000 : ℝ) with hb | hb
  · exact ival (3049517257537/2684354560000 : ℝ) (190625636137/167772160000 : ℝ) (1604259563763/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov225 hρ hρr (by linarith) hc

theorem cov223 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1524512168441/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3049517257537/2684354560000 : ℝ) with hb | hb
  · exact ival (1524512168441/1342177280000 : ℝ) (3049517257537/2684354560000 : ℝ) (802179073947/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov224 hρ hρr (by linarith) hc

theorem cov222 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3048531416227/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1524512168441/1342177280000 : ℝ) with hb | hb
  · exact ival (3048531416227/2684354560000 : ℝ) (1524512168441/1342177280000 : ℝ) (64178269281/21474836480 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov223 hρ hρr (by linarith) hc

theorem cov221 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (762009623893/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3048531416227/2684354560000 : ℝ) with hb | hb
  · exact ival (762009623893/671088640000 : ℝ) (3048531416227/2684354560000 : ℝ) (401138829039/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov222 hρ hρr (by linarith) hc

theorem cov220 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3047545574917/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (762009623893/671088640000 : ℝ) with hb | hb
  · exact ival (3047545574917/2684354560000 : ℝ) (762009623893/671088640000 : ℝ) (1604653900287/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov221 hρ hρr (by linarith) hc

theorem cov219 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1523526327131/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3047545574917/2684354560000 : ℝ) with hb | hb
  · exact ival (1523526327131/1342177280000 : ℝ) (3047545574917/2684354560000 : ℝ) (802376242209/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov220 hρ hρr (by linarith) hc

theorem cov218 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3046559733607/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1523526327131/1342177280000 : ℝ) with hb | hb
  · exact ival (3046559733607/2684354560000 : ℝ) (1523526327131/1342177280000 : ℝ) (1604851068549/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov219 hρ hρr (by linarith) hc

theorem cov217 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (380758351619/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3046559733607/2684354560000 : ℝ) with hb | hb
  · exact ival (380758351619/335544320000 : ℝ) (3046559733607/2684354560000 : ℝ) (40123741317/13421772800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov218 hρ hρr (by linarith) hc

theorem cov216 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3045573892297/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (380758351619/335544320000 : ℝ) with hb | hb
  · exact ival (3045573892297/2684354560000 : ℝ) (380758351619/335544320000 : ℝ) (1605048236811/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov217 hρ hρr (by linarith) hc

theorem cov215 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1522540485821/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3045573892297/2684354560000 : ℝ) with hb | hb
  · exact ival (1522540485821/1342177280000 : ℝ) (3045573892297/2684354560000 : ℝ) (802573410471/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov216 hρ hρr (by linarith) hc

theorem cov214 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3044588050987/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1522540485821/1342177280000 : ℝ) with hb | hb
  · exact ival (3044588050987/2684354560000 : ℝ) (1522540485821/1342177280000 : ℝ) (1605245405073/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov215 hρ hρr (by linarith) hc

theorem cov213 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (761023782583/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3044588050987/2684354560000 : ℝ) with hb | hb
  · exact ival (761023782583/671088640000 : ℝ) (3044588050987/2684354560000 : ℝ) (401335997301/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov214 hρ hρr (by linarith) hc

theorem cov212 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3043602209677/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (761023782583/671088640000 : ℝ) with hb | hb
  · exact ival (3043602209677/2684354560000 : ℝ) (761023782583/671088640000 : ℝ) (321088514667/107374182400 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov213 hρ hρr (by linarith) hc

theorem cov211 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1521554644511/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3043602209677/2684354560000 : ℝ) with hb | hb
  · exact ival (1521554644511/1342177280000 : ℝ) (3043602209677/2684354560000 : ℝ) (802770578733/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov212 hρ hρr (by linarith) hc

theorem cov210 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3042616368367/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1521554644511/1342177280000 : ℝ) with hb | hb
  · exact ival (3042616368367/2684354560000 : ℝ) (1521554644511/1342177280000 : ℝ) (1605639741597/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov211 hρ hρr (by linarith) hc

theorem cov209 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (95066357741/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3042616368367/2684354560000 : ℝ) with hb | hb
  · exact ival (95066357741/83886080000 : ℝ) (3042616368367/2684354560000 : ℝ) (50179322679/16777216000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov210 hρ hρr (by linarith) hc

theorem cov208 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3041630527057/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (95066357741/83886080000 : ℝ) with hb | hb
  · exact ival (3041630527057/2684354560000 : ℝ) (95066357741/83886080000 : ℝ) (1605836909859/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov209 hρ hρr (by linarith) hc

theorem cov207 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1520568803201/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3041630527057/2684354560000 : ℝ) with hb | hb
  · exact ival (1520568803201/1342177280000 : ℝ) (3041630527057/2684354560000 : ℝ) (160593549399/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov208 hρ hρr (by linarith) hc

theorem cov206 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3040644685747/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1520568803201/1342177280000 : ℝ) with hb | hb
  · exact ival (3040644685747/2684354560000 : ℝ) (1520568803201/1342177280000 : ℝ) (1606034078121/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov207 hρ hρr (by linarith) hc

theorem cov205 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (760037941273/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3040644685747/2684354560000 : ℝ) with hb | hb
  · exact ival (760037941273/671088640000 : ℝ) (3040644685747/2684354560000 : ℝ) (401533165563/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov206 hρ hρr (by linarith) hc

theorem cov204 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3039658844437/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (760037941273/671088640000 : ℝ) with hb | hb
  · exact ival (3039658844437/2684354560000 : ℝ) (760037941273/671088640000 : ℝ) (1606231246383/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov205 hρ hρr (by linarith) hc

theorem cov203 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1519582961891/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3039658844437/2684354560000 : ℝ) with hb | hb
  · exact ival (1519582961891/1342177280000 : ℝ) (3039658844437/2684354560000 : ℝ) (803164915257/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov204 hρ hρr (by linarith) hc

theorem cov202 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3038673003127/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1519582961891/1342177280000 : ℝ) with hb | hb
  · exact ival (3038673003127/2684354560000 : ℝ) (1519582961891/1342177280000 : ℝ) (321285682929/107374182400 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov203 hρ hρr (by linarith) hc

theorem cov201 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (379772510309/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3038673003127/2684354560000 : ℝ) with hb | hb
  · exact ival (379772510309/335544320000 : ℝ) (3038673003127/2684354560000 : ℝ) (200815874847/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov202 hρ hρr (by linarith) hc

theorem cov200 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3037687161817/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (379772510309/335544320000 : ℝ) with hb | hb
  · exact ival (3037687161817/2684354560000 : ℝ) (379772510309/335544320000 : ℝ) (1606625582907/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov201 hρ hρr (by linarith) hc

theorem cov199 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1518597120581/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3037687161817/2684354560000 : ℝ) with hb | hb
  · exact ival (1518597120581/1342177280000 : ℝ) (3037687161817/2684354560000 : ℝ) (803362083519/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov200 hρ hρr (by linarith) hc

theorem cov198 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3036701320507/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1518597120581/1342177280000 : ℝ) with hb | hb
  · exact ival (3036701320507/2684354560000 : ℝ) (1518597120581/1342177280000 : ℝ) (1606822751169/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov199 hρ hρr (by linarith) hc

theorem cov197 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (759052099963/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3036701320507/2684354560000 : ℝ) with hb | hb
  · exact ival (759052099963/671088640000 : ℝ) (3036701320507/2684354560000 : ℝ) (16069213353/5368709120 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov198 hρ hρr (by linarith) hc

theorem cov196 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3035715479197/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (759052099963/671088640000 : ℝ) with hb | hb
  · exact ival (3035715479197/2684354560000 : ℝ) (759052099963/671088640000 : ℝ) (1607019919431/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov197 hρ hρr (by linarith) hc

theorem cov195 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1517611279271/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3035715479197/2684354560000 : ℝ) with hb | hb
  · exact ival (1517611279271/1342177280000 : ℝ) (3035715479197/2684354560000 : ℝ) (803559251781/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov196 hρ hρr (by linarith) hc

theorem cov194 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3034729637887/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1517611279271/1342177280000 : ℝ) with hb | hb
  · exact ival (3034729637887/2684354560000 : ℝ) (1517611279271/1342177280000 : ℝ) (1607217087693/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov195 hρ hρr (by linarith) hc

theorem cov193 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (189639794827/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3034729637887/2684354560000 : ℝ) with hb | hb
  · exact ival (189639794827/167772160000 : ℝ) (3034729637887/2684354560000 : ℝ) (100457229489/33554432000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov194 hρ hρr (by linarith) hc

theorem cov192 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3033743796577/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (189639794827/167772160000 : ℝ) with hb | hb
  · exact ival (3033743796577/2684354560000 : ℝ) (189639794827/167772160000 : ℝ) (321482851191/107374182400 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov193 hρ hρr (by linarith) hc

theorem cov191 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1516625437961/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3033743796577/2684354560000 : ℝ) with hb | hb
  · exact ival (1516625437961/1342177280000 : ℝ) (3033743796577/2684354560000 : ℝ) (803756420043/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov192 hρ hρr (by linarith) hc

theorem cov190 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3032757955267/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1516625437961/1342177280000 : ℝ) with hb | hb
  · exact ival (3032757955267/2684354560000 : ℝ) (1516625437961/1342177280000 : ℝ) (1607611424217/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov191 hρ hρr (by linarith) hc

theorem cov189 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (758066258653/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3032757955267/2684354560000 : ℝ) with hb | hb
  · exact ival (758066258653/671088640000 : ℝ) (3032757955267/2684354560000 : ℝ) (401927502087/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov190 hρ hρr (by linarith) hc

theorem cov188 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3031772113957/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (758066258653/671088640000 : ℝ) with hb | hb
  · exact ival (3031772113957/2684354560000 : ℝ) (758066258653/671088640000 : ℝ) (1607808592479/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov189 hρ hρr (by linarith) hc

theorem cov187 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1515639596651/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3031772113957/2684354560000 : ℝ) with hb | hb
  · exact ival (1515639596651/1342177280000 : ℝ) (3031772113957/2684354560000 : ℝ) (160790717661/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov188 hρ hρr (by linarith) hc

theorem cov186 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3030786272647/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1515639596651/1342177280000 : ℝ) with hb | hb
  · exact ival (3030786272647/2684354560000 : ℝ) (1515639596651/1342177280000 : ℝ) (1608005760741/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov187 hρ hρr (by linarith) hc

theorem cov185 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (378786668999/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3030786272647/2684354560000 : ℝ) with hb | hb
  · exact ival (378786668999/335544320000 : ℝ) (3030786272647/2684354560000 : ℝ) (201013043109/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov186 hρ hρr (by linarith) hc

theorem cov184 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3029800431337/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (378786668999/335544320000 : ℝ) with hb | hb
  · exact ival (3029800431337/2684354560000 : ℝ) (378786668999/335544320000 : ℝ) (1608202929003/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov185 hρ hρr (by linarith) hc

theorem cov183 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1514653755341/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3029800431337/2684354560000 : ℝ) with hb | hb
  · exact ival (1514653755341/1342177280000 : ℝ) (3029800431337/2684354560000 : ℝ) (804150756567/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov184 hρ hρr (by linarith) hc

theorem cov182 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3028814590027/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1514653755341/1342177280000 : ℝ) with hb | hb
  · exact ival (3028814590027/2684354560000 : ℝ) (1514653755341/1342177280000 : ℝ) (321680019453/107374182400 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov183 hρ hρr (by linarith) hc

theorem cov181 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (757080417343/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3028814590027/2684354560000 : ℝ) with hb | hb
  · exact ival (757080417343/671088640000 : ℝ) (3028814590027/2684354560000 : ℝ) (402124670349/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov182 hρ hρr (by linarith) hc

theorem cov180 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3027828748717/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (757080417343/671088640000 : ℝ) with hb | hb
  · exact ival (3027828748717/2684354560000 : ℝ) (757080417343/671088640000 : ℝ) (1608597265527/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov181 hρ hρr (by linarith) hc

theorem cov179 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1513667914031/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3027828748717/2684354560000 : ℝ) with hb | hb
  · exact ival (1513667914031/1342177280000 : ℝ) (3027828748717/2684354560000 : ℝ) (804347924829/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov180 hρ hρr (by linarith) hc

theorem cov178 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3026842907407/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1513667914031/1342177280000 : ℝ) with hb | hb
  · exact ival (3026842907407/2684354560000 : ℝ) (1513667914031/1342177280000 : ℝ) (1608794433789/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov179 hρ hρr (by linarith) hc

theorem cov177 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (47286718543/41943040000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3026842907407/2684354560000 : ℝ) with hb | hb
  · exact ival (47286718543/41943040000 : ℝ) (3026842907407/2684354560000 : ℝ) (5027790681/1677721600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov178 hρ hρr (by linarith) hc

theorem cov176 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3025857066097/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (47286718543/41943040000 : ℝ) with hb | hb
  · exact ival (3025857066097/2684354560000 : ℝ) (47286718543/41943040000 : ℝ) (1608991602051/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov177 hρ hρr (by linarith) hc

theorem cov175 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1512682072721/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3025857066097/2684354560000 : ℝ) with hb | hb
  · exact ival (1512682072721/1342177280000 : ℝ) (3025857066097/2684354560000 : ℝ) (804545093091/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov176 hρ hρr (by linarith) hc

theorem cov174 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3024871224787/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1512682072721/1342177280000 : ℝ) with hb | hb
  · exact ival (3024871224787/2684354560000 : ℝ) (1512682072721/1342177280000 : ℝ) (1609188770313/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov175 hρ hρr (by linarith) hc

theorem cov173 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (756094576033/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3024871224787/2684354560000 : ℝ) with hb | hb
  · exact ival (756094576033/671088640000 : ℝ) (3024871224787/2684354560000 : ℝ) (402321838611/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov174 hρ hρr (by linarith) hc

theorem cov172 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3023885383477/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (756094576033/671088640000 : ℝ) with hb | hb
  · exact ival (3023885383477/2684354560000 : ℝ) (756094576033/671088640000 : ℝ) (64375437543/21474836480 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov173 hρ hρr (by linarith) hc

theorem cov171 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1511696231411/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3023885383477/2684354560000 : ℝ) with hb | hb
  · exact ival (1511696231411/1342177280000 : ℝ) (3023885383477/2684354560000 : ℝ) (804742261353/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov172 hρ hρr (by linarith) hc

theorem cov170 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3022899542167/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1511696231411/1342177280000 : ℝ) with hb | hb
  · exact ival (3022899542167/2684354560000 : ℝ) (1511696231411/1342177280000 : ℝ) (1609583106837/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov171 hρ hρr (by linarith) hc

theorem cov169 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (377800827689/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3022899542167/2684354560000 : ℝ) with hb | hb
  · exact ival (377800827689/335544320000 : ℝ) (3022899542167/2684354560000 : ℝ) (201210211371/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov170 hρ hρr (by linarith) hc

theorem cov168 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3021913700857/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (377800827689/335544320000 : ℝ) with hb | hb
  · exact ival (3021913700857/2684354560000 : ℝ) (377800827689/335544320000 : ℝ) (1609780275099/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov169 hρ hρr (by linarith) hc

theorem cov167 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1510710390101/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3021913700857/2684354560000 : ℝ) with hb | hb
  · exact ival (1510710390101/1342177280000 : ℝ) (3021913700857/2684354560000 : ℝ) (160987885923/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov168 hρ hρr (by linarith) hc

theorem cov166 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3020927859547/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1510710390101/1342177280000 : ℝ) with hb | hb
  · exact ival (3020927859547/2684354560000 : ℝ) (1510710390101/1342177280000 : ℝ) (1609977443361/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov167 hρ hρr (by linarith) hc

theorem cov165 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (755108734723/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3020927859547/2684354560000 : ℝ) with hb | hb
  · exact ival (755108734723/671088640000 : ℝ) (3020927859547/2684354560000 : ℝ) (402519006873/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov166 hρ hρr (by linarith) hc

theorem cov164 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3019942018237/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (755108734723/671088640000 : ℝ) with hb | hb
  · exact ival (3019942018237/2684354560000 : ℝ) (755108734723/671088640000 : ℝ) (1610174611623/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov165 hρ hρr (by linarith) hc

theorem cov163 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6039391115819/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3019942018237/2684354560000 : ℝ) with hb | hb
  · exact ival (6039391115819/5368709120000 : ℝ) (3019942018237/2684354560000 : ℝ) (3220447807377/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov164 hρ hρr (by linarith) hc

theorem cov162 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1509724548791/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6039391115819/5368709120000 : ℝ) with hb | hb
  · exact ival (1509724548791/1342177280000 : ℝ) (6039391115819/5368709120000 : ℝ) (805136597877/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov163 hρ hρr (by linarith) hc

theorem cov161 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6038405274509/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1509724548791/1342177280000 : ℝ) with hb | hb
  · exact ival (6038405274509/5368709120000 : ℝ) (1509724548791/1342177280000 : ℝ) (3220644975639/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov162 hρ hρr (by linarith) hc

theorem cov160 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3018956176927/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6038405274509/5368709120000 : ℝ) with hb | hb
  · exact ival (3018956176927/2684354560000 : ℝ) (6038405274509/5368709120000 : ℝ) (322074355977/107374182400 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov161 hρ hρr (by linarith) hc

theorem cov159 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6037419433199/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3018956176927/2684354560000 : ℝ) with hb | hb
  · exact ival (6037419433199/5368709120000 : ℝ) (3018956176927/2684354560000 : ℝ) (3220842143901/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov160 hρ hρr (by linarith) hc

theorem cov158 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (188653953517/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6037419433199/5368709120000 : ℝ) with hb | hb
  · exact ival (188653953517/167772160000 : ℝ) (6037419433199/5368709120000 : ℝ) (100654397751/33554432000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov159 hρ hρr (by linarith) hc

theorem cov157 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6036433591889/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (188653953517/167772160000 : ℝ) with hb | hb
  · exact ival (6036433591889/5368709120000 : ℝ) (188653953517/167772160000 : ℝ) (3221039312163/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov158 hρ hρr (by linarith) hc

theorem cov156 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3017970335617/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6036433591889/5368709120000 : ℝ) with hb | hb
  · exact ival (3017970335617/2684354560000 : ℝ) (6036433591889/5368709120000 : ℝ) (1610568948147/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov157 hρ hρr (by linarith) hc

theorem cov155 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6035447750579/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3017970335617/2684354560000 : ℝ) with hb | hb
  · exact ival (6035447750579/5368709120000 : ℝ) (3017970335617/2684354560000 : ℝ) (128849459217/42949672960 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov156 hρ hρr (by linarith) hc

theorem cov154 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1508738707481/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6035447750579/5368709120000 : ℝ) with hb | hb
  · exact ival (1508738707481/1342177280000 : ℝ) (6035447750579/5368709120000 : ℝ) (805333766139/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov155 hρ hρr (by linarith) hc

theorem cov153 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6034461909269/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1508738707481/1342177280000 : ℝ) with hb | hb
  · exact ival (6034461909269/5368709120000 : ℝ) (1508738707481/1342177280000 : ℝ) (3221433648687/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov154 hρ hρr (by linarith) hc

theorem cov152 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3016984494307/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6034461909269/5368709120000 : ℝ) with hb | hb
  · exact ival (3016984494307/2684354560000 : ℝ) (6034461909269/5368709120000 : ℝ) (1610766116409/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov153 hρ hρr (by linarith) hc

theorem cov151 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6033476067959/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3016984494307/2684354560000 : ℝ) with hb | hb
  · exact ival (6033476067959/5368709120000 : ℝ) (3016984494307/2684354560000 : ℝ) (3221630816949/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov152 hρ hρr (by linarith) hc

theorem cov150 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (754122893413/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6033476067959/5368709120000 : ℝ) with hb | hb
  · exact ival (754122893413/671088640000 : ℝ) (6033476067959/5368709120000 : ℝ) (80543235027/26843545600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov151 hρ hρr (by linarith) hc

theorem cov149 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6032490226649/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (754122893413/671088640000 : ℝ) with hb | hb
  · exact ival (6032490226649/5368709120000 : ℝ) (754122893413/671088640000 : ℝ) (3221827985211/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov150 hρ hρr (by linarith) hc

theorem cov148 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3015998652997/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6032490226649/5368709120000 : ℝ) with hb | hb
  · exact ival (3015998652997/2684354560000 : ℝ) (6032490226649/5368709120000 : ℝ) (1610963284671/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov149 hρ hρr (by linarith) hc

theorem cov147 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6031504385339/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3015998652997/2684354560000 : ℝ) with hb | hb
  · exact ival (6031504385339/5368709120000 : ℝ) (3015998652997/2684354560000 : ℝ) (3222025153473/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov148 hρ hρr (by linarith) hc

theorem cov146 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1507752866171/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6031504385339/5368709120000 : ℝ) with hb | hb
  · exact ival (1507752866171/1342177280000 : ℝ) (6031504385339/5368709120000 : ℝ) (805530934401/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov147 hρ hρr (by linarith) hc

theorem cov145 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6030518544029/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1507752866171/1342177280000 : ℝ) with hb | hb
  · exact ival (6030518544029/5368709120000 : ℝ) (1507752866171/1342177280000 : ℝ) (644444464347/214748364800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov146 hρ hρr (by linarith) hc

theorem cov144 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3015012811687/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6030518544029/5368709120000 : ℝ) with hb | hb
  · exact ival (3015012811687/2684354560000 : ℝ) (6030518544029/5368709120000 : ℝ) (1611160452933/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov145 hρ hρr (by linarith) hc

theorem cov143 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6029532702719/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3015012811687/2684354560000 : ℝ) with hb | hb
  · exact ival (6029532702719/5368709120000 : ℝ) (3015012811687/2684354560000 : ℝ) (3222419489997/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov144 hρ hρr (by linarith) hc

theorem cov142 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (376814986379/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6029532702719/5368709120000 : ℝ) with hb | hb
  · exact ival (376814986379/335544320000 : ℝ) (6029532702719/5368709120000 : ℝ) (201407379633/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov143 hρ hρr (by linarith) hc

theorem cov141 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6028546861409/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (376814986379/335544320000 : ℝ) with hb | hb
  · exact ival (6028546861409/5368709120000 : ℝ) (376814986379/335544320000 : ℝ) (3222616658259/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov142 hρ hρr (by linarith) hc

theorem cov140 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3014026970377/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6028546861409/5368709120000 : ℝ) with hb | hb
  · exact ival (3014026970377/2684354560000 : ℝ) (6028546861409/5368709120000 : ℝ) (322271524239/107374182400 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov141 hρ hρr (by linarith) hc

theorem cov139 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6027561020099/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3014026970377/2684354560000 : ℝ) with hb | hb
  · exact ival (6027561020099/5368709120000 : ℝ) (3014026970377/2684354560000 : ℝ) (3222813826521/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov140 hρ hρr (by linarith) hc

theorem cov138 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1506767024861/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6027561020099/5368709120000 : ℝ) with hb | hb
  · exact ival (1506767024861/1342177280000 : ℝ) (6027561020099/5368709120000 : ℝ) (805728102663/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov139 hρ hρr (by linarith) hc

theorem cov137 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6026575178789/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1506767024861/1342177280000 : ℝ) with hb | hb
  · exact ival (6026575178789/5368709120000 : ℝ) (1506767024861/1342177280000 : ℝ) (3223010994783/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov138 hρ hρr (by linarith) hc

theorem cov136 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3013041129067/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6026575178789/5368709120000 : ℝ) with hb | hb
  · exact ival (3013041129067/2684354560000 : ℝ) (6026575178789/5368709120000 : ℝ) (1611554789457/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov137 hρ hρr (by linarith) hc

theorem cov135 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6025589337479/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3013041129067/2684354560000 : ℝ) with hb | hb
  · exact ival (6025589337479/5368709120000 : ℝ) (3013041129067/2684354560000 : ℝ) (644641632609/214748364800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov136 hρ hρr (by linarith) hc

theorem cov134 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (753137052103/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6025589337479/5368709120000 : ℝ) with hb | hb
  · exact ival (753137052103/671088640000 : ℝ) (6025589337479/5368709120000 : ℝ) (402913343397/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov135 hρ hρr (by linarith) hc

theorem cov133 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6024603496169/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (753137052103/671088640000 : ℝ) with hb | hb
  · exact ival (6024603496169/5368709120000 : ℝ) (753137052103/671088640000 : ℝ) (3223405331307/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov134 hρ hρr (by linarith) hc

theorem cov132 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3012055287757/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6024603496169/5368709120000 : ℝ) with hb | hb
  · exact ival (3012055287757/2684354560000 : ℝ) (6024603496169/5368709120000 : ℝ) (1611751957719/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov133 hρ hρr (by linarith) hc

theorem cov131 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6023617654859/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3012055287757/2684354560000 : ℝ) with hb | hb
  · exact ival (6023617654859/5368709120000 : ℝ) (3012055287757/2684354560000 : ℝ) (3223602499569/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov132 hρ hρr (by linarith) hc

theorem cov130 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1505781183551/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6023617654859/5368709120000 : ℝ) with hb | hb
  · exact ival (1505781183551/1342177280000 : ℝ) (6023617654859/5368709120000 : ℝ) (32237010837/10737418240 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov131 hρ hρr (by linarith) hc

theorem cov129 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6022631813549/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1505781183551/1342177280000 : ℝ) with hb | hb
  · exact ival (6022631813549/5368709120000 : ℝ) (1505781183551/1342177280000 : ℝ) (3223799667831/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov130 hρ hρr (by linarith) hc

theorem cov128 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3011069446447/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6022631813549/5368709120000 : ℝ) with hb | hb
  · exact ival (3011069446447/2684354560000 : ℝ) (6022631813549/5368709120000 : ℝ) (1611949125981/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov129 hρ hρr (by linarith) hc

theorem cov127 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6021645972239/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3011069446447/2684354560000 : ℝ) with hb | hb
  · exact ival (6021645972239/5368709120000 : ℝ) (3011069446447/2684354560000 : ℝ) (3223996836093/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov128 hρ hρr (by linarith) hc

theorem cov126 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (94080516431/83886080000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6021645972239/5368709120000 : ℝ) with hb | hb
  · exact ival (94080516431/83886080000 : ℝ) (6021645972239/5368709120000 : ℝ) (50376490941/16777216000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov127 hρ hρr (by linarith) hc

theorem cov125 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6020660130929/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (94080516431/83886080000 : ℝ) with hb | hb
  · exact ival (6020660130929/5368709120000 : ℝ) (94080516431/83886080000 : ℝ) (644838800871/214748364800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov126 hρ hρr (by linarith) hc

theorem cov124 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3010083605137/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6020660130929/5368709120000 : ℝ) with hb | hb
  · exact ival (3010083605137/2684354560000 : ℝ) (6020660130929/5368709120000 : ℝ) (1612146294243/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov125 hρ hρr (by linarith) hc

theorem cov123 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6019674289619/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3010083605137/2684354560000 : ℝ) with hb | hb
  · exact ival (6019674289619/5368709120000 : ℝ) (3010083605137/2684354560000 : ℝ) (3224391172617/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov124 hρ hρr (by linarith) hc

theorem cov122 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1504795342241/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6019674289619/5368709120000 : ℝ) with hb | hb
  · exact ival (1504795342241/1342177280000 : ℝ) (6019674289619/5368709120000 : ℝ) (806122439187/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov123 hρ hρr (by linarith) hc

theorem cov121 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6018688448309/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1504795342241/1342177280000 : ℝ) with hb | hb
  · exact ival (6018688448309/5368709120000 : ℝ) (1504795342241/1342177280000 : ℝ) (3224588340879/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov122 hρ hρr (by linarith) hc

theorem cov120 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3009097763827/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6018688448309/5368709120000 : ℝ) with hb | hb
  · exact ival (3009097763827/2684354560000 : ℝ) (6018688448309/5368709120000 : ℝ) (322468692501/107374182400 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov121 hρ hρr (by linarith) hc

theorem cov119 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6017702606999/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3009097763827/2684354560000 : ℝ) with hb | hb
  · exact ival (6017702606999/5368709120000 : ℝ) (3009097763827/2684354560000 : ℝ) (3224785509141/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov120 hρ hρr (by linarith) hc

theorem cov118 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (752151210793/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6017702606999/5368709120000 : ℝ) with hb | hb
  · exact ival (752151210793/671088640000 : ℝ) (6017702606999/5368709120000 : ℝ) (403110511659/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov119 hρ hρr (by linarith) hc

theorem cov117 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6016716765689/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (752151210793/671088640000 : ℝ) with hb | hb
  · exact ival (6016716765689/5368709120000 : ℝ) (752151210793/671088640000 : ℝ) (3224982677403/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov118 hρ hρr (by linarith) hc

theorem cov116 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3008111922517/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6016716765689/5368709120000 : ℝ) with hb | hb
  · exact ival (3008111922517/2684354560000 : ℝ) (6016716765689/5368709120000 : ℝ) (1612540630767/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov117 hρ hρr (by linarith) hc

theorem cov115 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6015730924379/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3008111922517/2684354560000 : ℝ) with hb | hb
  · exact ival (6015730924379/5368709120000 : ℝ) (3008111922517/2684354560000 : ℝ) (645035969133/214748364800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov116 hρ hρr (by linarith) hc

theorem cov114 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1503809500931/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6015730924379/5368709120000 : ℝ) with hb | hb
  · exact ival (1503809500931/1342177280000 : ℝ) (6015730924379/5368709120000 : ℝ) (806319607449/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov115 hρ hρr (by linarith) hc

theorem cov113 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6014745083069/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1503809500931/1342177280000 : ℝ) with hb | hb
  · exact ival (6014745083069/5368709120000 : ℝ) (1503809500931/1342177280000 : ℝ) (3225377013927/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov114 hρ hρr (by linarith) hc

theorem cov112 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3007126081207/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6014745083069/5368709120000 : ℝ) with hb | hb
  · exact ival (3007126081207/2684354560000 : ℝ) (6014745083069/5368709120000 : ℝ) (1612737799029/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov113 hρ hρr (by linarith) hc

theorem cov111 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6013759241759/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3007126081207/2684354560000 : ℝ) with hb | hb
  · exact ival (6013759241759/5368709120000 : ℝ) (3007126081207/2684354560000 : ℝ) (3225574182189/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov112 hρ hρr (by linarith) hc

theorem cov110 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (375829145069/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6013759241759/5368709120000 : ℝ) with hb | hb
  · exact ival (375829145069/335544320000 : ℝ) (6013759241759/5368709120000 : ℝ) (40320909579/13421772800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov111 hρ hρr (by linarith) hc

theorem cov109 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6012773400449/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (375829145069/335544320000 : ℝ) with hb | hb
  · exact ival (6012773400449/5368709120000 : ℝ) (375829145069/335544320000 : ℝ) (3225771350451/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov110 hρ hρr (by linarith) hc

theorem cov108 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3006140239897/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6012773400449/5368709120000 : ℝ) with hb | hb
  · exact ival (3006140239897/2684354560000 : ℝ) (6012773400449/5368709120000 : ℝ) (1612934967291/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov109 hρ hρr (by linarith) hc

theorem cov107 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6011787559139/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3006140239897/2684354560000 : ℝ) with hb | hb
  · exact ival (6011787559139/5368709120000 : ℝ) (3006140239897/2684354560000 : ℝ) (3225968518713/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov108 hρ hρr (by linarith) hc

theorem cov106 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1502823659621/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6011787559139/5368709120000 : ℝ) with hb | hb
  · exact ival (1502823659621/1342177280000 : ℝ) (6011787559139/5368709120000 : ℝ) (806516775711/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov107 hρ hρr (by linarith) hc

theorem cov105 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6010801717829/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1502823659621/1342177280000 : ℝ) with hb | hb
  · exact ival (6010801717829/5368709120000 : ℝ) (1502823659621/1342177280000 : ℝ) (129046627479/42949672960 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov106 hρ hρr (by linarith) hc

theorem cov104 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3005154398587/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6010801717829/5368709120000 : ℝ) with hb | hb
  · exact ival (3005154398587/2684354560000 : ℝ) (6010801717829/5368709120000 : ℝ) (1613132135553/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov105 hρ hρr (by linarith) hc

theorem cov103 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6009815876519/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3005154398587/2684354560000 : ℝ) with hb | hb
  · exact ival (6009815876519/5368709120000 : ℝ) (3005154398587/2684354560000 : ℝ) (3226362855237/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov104 hρ hρr (by linarith) hc

theorem cov102 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (751165369483/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6009815876519/5368709120000 : ℝ) with hb | hb
  · exact ival (751165369483/671088640000 : ℝ) (6009815876519/5368709120000 : ℝ) (403307679921/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov103 hρ hρr (by linarith) hc

theorem cov101 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12018152991073/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (751165369483/671088640000 : ℝ) with hb | hb
  · exact ival (12018152991073/10737418240000 : ℝ) (751165369483/671088640000 : ℝ) (6453021462867/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov102 hρ hρr (by linarith) hc

theorem cov100 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6008830035209/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12018152991073/10737418240000 : ℝ) with hb | hb
  · exact ival (6008830035209/5368709120000 : ℝ) (12018152991073/10737418240000 : ℝ) (3226560023499/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov101 hρ hρr (by linarith) hc

theorem cov99 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12017167149763/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6008830035209/5368709120000 : ℝ) with hb | hb
  · exact ival (12017167149763/10737418240000 : ℝ) (6008830035209/5368709120000 : ℝ) (6453218631129/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov100 hρ hρr (by linarith) hc

theorem cov98 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3004168557277/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12017167149763/10737418240000 : ℝ) with hb | hb
  · exact ival (3004168557277/2684354560000 : ℝ) (12017167149763/10737418240000 : ℝ) (322665860763/107374182400 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov99 hρ hρr (by linarith) hc

theorem cov97 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12016181308453/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3004168557277/2684354560000 : ℝ) with hb | hb
  · exact ival (12016181308453/10737418240000 : ℝ) (3004168557277/2684354560000 : ℝ) (6453415799391/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov98 hρ hρr (by linarith) hc

theorem cov96 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6007844193899/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12016181308453/10737418240000 : ℝ) with hb | hb
  · exact ival (6007844193899/5368709120000 : ℝ) (12016181308453/10737418240000 : ℝ) (3226757191761/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov97 hρ hρr (by linarith) hc

theorem cov95 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12015195467143/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6007844193899/5368709120000 : ℝ) with hb | hb
  · exact ival (12015195467143/10737418240000 : ℝ) (6007844193899/5368709120000 : ℝ) (6453612967653/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov96 hρ hρr (by linarith) hc

theorem cov94 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1501837818311/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12015195467143/10737418240000 : ℝ) with hb | hb
  · exact ival (1501837818311/1342177280000 : ℝ) (12015195467143/10737418240000 : ℝ) (806713943973/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov95 hρ hρr (by linarith) hc

theorem cov93 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12014209625833/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1501837818311/1342177280000 : ℝ) with hb | hb
  · exact ival (12014209625833/10737418240000 : ℝ) (1501837818311/1342177280000 : ℝ) (1290762027183/429496729600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov94 hρ hρr (by linarith) hc

theorem cov92 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6006858352589/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12014209625833/10737418240000 : ℝ) with hb | hb
  · exact ival (6006858352589/5368709120000 : ℝ) (12014209625833/10737418240000 : ℝ) (3226954360023/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov93 hρ hρr (by linarith) hc

theorem cov91 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12013223784523/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6006858352589/5368709120000 : ℝ) with hb | hb
  · exact ival (12013223784523/10737418240000 : ℝ) (6006858352589/5368709120000 : ℝ) (6454007304177/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov92 hρ hρr (by linarith) hc

theorem cov90 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3003182715967/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12013223784523/10737418240000 : ℝ) with hb | hb
  · exact ival (3003182715967/2684354560000 : ℝ) (12013223784523/10737418240000 : ℝ) (1613526472077/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov91 hρ hρr (by linarith) hc

theorem cov89 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12012237943213/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3003182715967/2684354560000 : ℝ) with hb | hb
  · exact ival (12012237943213/10737418240000 : ℝ) (3003182715967/2684354560000 : ℝ) (6454204472439/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov90 hρ hρr (by linarith) hc

theorem cov88 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6005872511279/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12012237943213/10737418240000 : ℝ) with hb | hb
  · exact ival (6005872511279/5368709120000 : ℝ) (12012237943213/10737418240000 : ℝ) (645430305657/214748364800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov89 hρ hρr (by linarith) hc

theorem cov87 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12011252101903/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6005872511279/5368709120000 : ℝ) with hb | hb
  · exact ival (12011252101903/10737418240000 : ℝ) (6005872511279/5368709120000 : ℝ) (6454401640701/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov88 hρ hρr (by linarith) hc

theorem cov86 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (187668112207/167772160000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12011252101903/10737418240000 : ℝ) with hb | hb
  · exact ival (187668112207/167772160000 : ℝ) (12011252101903/10737418240000 : ℝ) (100851566013/33554432000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov87 hρ hρr (by linarith) hc

theorem cov85 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12010266260593/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (187668112207/167772160000 : ℝ) with hb | hb
  · exact ival (12010266260593/10737418240000 : ℝ) (187668112207/167772160000 : ℝ) (6454598808963/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov86 hρ hρr (by linarith) hc

theorem cov84 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6004886669969/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12010266260593/10737418240000 : ℝ) with hb | hb
  · exact ival (6004886669969/5368709120000 : ℝ) (12010266260593/10737418240000 : ℝ) (3227348696547/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov85 hρ hρr (by linarith) hc

theorem cov83 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12009280419283/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6004886669969/5368709120000 : ℝ) with hb | hb
  · exact ival (12009280419283/10737418240000 : ℝ) (6004886669969/5368709120000 : ℝ) (258191839089/85899345920 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov84 hρ hρr (by linarith) hc

theorem cov82 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3002196874657/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12009280419283/10737418240000 : ℝ) with hb | hb
  · exact ival (3002196874657/2684354560000 : ℝ) (12009280419283/10737418240000 : ℝ) (1613723640339/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov83 hρ hρr (by linarith) hc

theorem cov81 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12008294577973/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3002196874657/2684354560000 : ℝ) with hb | hb
  · exact ival (12008294577973/10737418240000 : ℝ) (3002196874657/2684354560000 : ℝ) (6454993145487/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov82 hρ hρr (by linarith) hc

theorem cov80 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6003900828659/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12008294577973/10737418240000 : ℝ) with hb | hb
  · exact ival (6003900828659/5368709120000 : ℝ) (12008294577973/10737418240000 : ℝ) (3227545864809/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov81 hρ hρr (by linarith) hc

theorem cov79 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12007308736663/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6003900828659/5368709120000 : ℝ) with hb | hb
  · exact ival (12007308736663/10737418240000 : ℝ) (6003900828659/5368709120000 : ℝ) (6455190313749/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov80 hρ hρr (by linarith) hc

theorem cov78 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1500851977001/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12007308736663/10737418240000 : ℝ) with hb | hb
  · exact ival (1500851977001/1342177280000 : ℝ) (12007308736663/10737418240000 : ℝ) (161382222447/53687091200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov79 hρ hρr (by linarith) hc

theorem cov77 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12006322895353/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1500851977001/1342177280000 : ℝ) with hb | hb
  · exact ival (12006322895353/10737418240000 : ℝ) (1500851977001/1342177280000 : ℝ) (6455387482011/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov78 hρ hρr (by linarith) hc

theorem cov76 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6002914987349/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12006322895353/10737418240000 : ℝ) with hb | hb
  · exact ival (6002914987349/5368709120000 : ℝ) (12006322895353/10737418240000 : ℝ) (3227743033071/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov77 hρ hρr (by linarith) hc

theorem cov75 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12005337054043/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6002914987349/5368709120000 : ℝ) with hb | hb
  · exact ival (12005337054043/10737418240000 : ℝ) (6002914987349/5368709120000 : ℝ) (6455584650273/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov76 hρ hρr (by linarith) hc

theorem cov74 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3001211033347/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12005337054043/10737418240000 : ℝ) with hb | hb
  · exact ival (3001211033347/2684354560000 : ℝ) (12005337054043/10737418240000 : ℝ) (1613920808601/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov75 hρ hρr (by linarith) hc

theorem cov73 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12004351212733/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3001211033347/2684354560000 : ℝ) with hb | hb
  · exact ival (12004351212733/10737418240000 : ℝ) (3001211033347/2684354560000 : ℝ) (1291156363707/429496729600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov74 hρ hρr (by linarith) hc

theorem cov72 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6001929146039/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12004351212733/10737418240000 : ℝ) with hb | hb
  · exact ival (6001929146039/5368709120000 : ℝ) (12004351212733/10737418240000 : ℝ) (3227940201333/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov73 hρ hρr (by linarith) hc

theorem cov71 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12003365371423/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6001929146039/5368709120000 : ℝ) with hb | hb
  · exact ival (12003365371423/10737418240000 : ℝ) (6001929146039/5368709120000 : ℝ) (6455978986797/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov72 hρ hρr (by linarith) hc

theorem cov70 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (750179528173/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12003365371423/10737418240000 : ℝ) with hb | hb
  · exact ival (750179528173/671088640000 : ℝ) (12003365371423/10737418240000 : ℝ) (403504848183/134217728000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov71 hρ hρr (by linarith) hc

theorem cov69 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12002379530113/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (750179528173/671088640000 : ℝ) with hb | hb
  · exact ival (12002379530113/10737418240000 : ℝ) (750179528173/671088640000 : ℝ) (6456176155059/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov70 hρ hρr (by linarith) hc

theorem cov68 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6000943304729/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12002379530113/10737418240000 : ℝ) with hb | hb
  · exact ival (6000943304729/5368709120000 : ℝ) (12002379530113/10737418240000 : ℝ) (645627473919/214748364800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov69 hρ hρr (by linarith) hc

theorem cov67 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12001393688803/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6000943304729/5368709120000 : ℝ) with hb | hb
  · exact ival (12001393688803/10737418240000 : ℝ) (6000943304729/5368709120000 : ℝ) (6456373323321/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov68 hρ hρr (by linarith) hc

theorem cov66 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3000225192037/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12001393688803/10737418240000 : ℝ) with hb | hb
  · exact ival (3000225192037/2684354560000 : ℝ) (12001393688803/10737418240000 : ℝ) (1614117976863/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov67 hρ hρr (by linarith) hc

theorem cov65 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12000407847493/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3000225192037/2684354560000 : ℝ) with hb | hb
  · exact ival (12000407847493/10737418240000 : ℝ) (3000225192037/2684354560000 : ℝ) (6456570491583/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov66 hρ hρr (by linarith) hc

theorem cov64 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5999957463419/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12000407847493/10737418240000 : ℝ) with hb | hb
  · exact ival (5999957463419/5368709120000 : ℝ) (12000407847493/10737418240000 : ℝ) (3228334537857/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov65 hρ hρr (by linarith) hc

theorem cov63 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11999422006183/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5999957463419/5368709120000 : ℝ) with hb | hb
  · exact ival (11999422006183/10737418240000 : ℝ) (5999957463419/5368709120000 : ℝ) (1291353531969/429496729600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov64 hρ hρr (by linarith) hc

theorem cov62 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1499866135691/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11999422006183/10737418240000 : ℝ) with hb | hb
  · exact ival (1499866135691/1342177280000 : ℝ) (11999422006183/10737418240000 : ℝ) (807108280497/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov63 hρ hρr (by linarith) hc

theorem cov61 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11998436164873/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1499866135691/1342177280000 : ℝ) with hb | hb
  · exact ival (11998436164873/10737418240000 : ℝ) (1499866135691/1342177280000 : ℝ) (6456964828107/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov62 hρ hρr (by linarith) hc

theorem cov60 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5998971622109/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11998436164873/10737418240000 : ℝ) with hb | hb
  · exact ival (5998971622109/5368709120000 : ℝ) (11998436164873/10737418240000 : ℝ) (3228531706119/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov61 hρ hρr (by linarith) hc

theorem cov59 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11997450323563/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5998971622109/5368709120000 : ℝ) with hb | hb
  · exact ival (11997450323563/10737418240000 : ℝ) (5998971622109/5368709120000 : ℝ) (6457161996369/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov60 hρ hρr (by linarith) hc

theorem cov58 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2999239350727/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11997450323563/10737418240000 : ℝ) with hb | hb
  · exact ival (2999239350727/2684354560000 : ℝ) (11997450323563/10737418240000 : ℝ) (12914521161/4294967296 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov59 hρ hρr (by linarith) hc

theorem cov57 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11996464482253/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2999239350727/2684354560000 : ℝ) with hb | hb
  · exact ival (11996464482253/10737418240000 : ℝ) (2999239350727/2684354560000 : ℝ) (6457359164631/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov58 hρ hρr (by linarith) hc

theorem cov56 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5997985780799/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11996464482253/10737418240000 : ℝ) with hb | hb
  · exact ival (5997985780799/5368709120000 : ℝ) (11996464482253/10737418240000 : ℝ) (3228728874381/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov57 hρ hρr (by linarith) hc

theorem cov55 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11995478640943/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5997985780799/5368709120000 : ℝ) with hb | hb
  · exact ival (11995478640943/10737418240000 : ℝ) (5997985780799/5368709120000 : ℝ) (6457556332893/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov56 hρ hρr (by linarith) hc

theorem cov54 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (374843303759/335544320000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11995478640943/10737418240000 : ℝ) with hb | hb
  · exact ival (374843303759/335544320000 : ℝ) (11995478640943/10737418240000 : ℝ) (201801716157/67108864000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov55 hρ hρr (by linarith) hc

theorem cov53 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11994492799633/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (374843303759/335544320000 : ℝ) with hb | hb
  · exact ival (11994492799633/10737418240000 : ℝ) (374843303759/335544320000 : ℝ) (1291550700231/429496729600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov54 hρ hρr (by linarith) hc

theorem cov52 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5996999939489/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11994492799633/10737418240000 : ℝ) with hb | hb
  · exact ival (5996999939489/5368709120000 : ℝ) (11994492799633/10737418240000 : ℝ) (3228926042643/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov53 hρ hρr (by linarith) hc

theorem cov51 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11993506958323/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5996999939489/5368709120000 : ℝ) with hb | hb
  · exact ival (11993506958323/10737418240000 : ℝ) (5996999939489/5368709120000 : ℝ) (6457950669417/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov52 hρ hρr (by linarith) hc

theorem cov50 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2998253509417/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11993506958323/10737418240000 : ℝ) with hb | hb
  · exact ival (2998253509417/2684354560000 : ℝ) (11993506958323/10737418240000 : ℝ) (1614512313387/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov51 hρ hρr (by linarith) hc

theorem cov49 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11992521117013/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2998253509417/2684354560000 : ℝ) with hb | hb
  · exact ival (11992521117013/10737418240000 : ℝ) (2998253509417/2684354560000 : ℝ) (6458147837679/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov50 hρ hρr (by linarith) hc

theorem cov48 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5996014098179/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11992521117013/10737418240000 : ℝ) with hb | hb
  · exact ival (5996014098179/5368709120000 : ℝ) (11992521117013/10737418240000 : ℝ) (645824642181/214748364800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov49 hρ hρr (by linarith) hc

theorem cov47 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11991535275703/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5996014098179/5368709120000 : ℝ) with hb | hb
  · exact ival (11991535275703/10737418240000 : ℝ) (5996014098179/5368709120000 : ℝ) (6458345005941/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov48 hρ hρr (by linarith) hc

theorem cov46 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1498880294381/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11991535275703/10737418240000 : ℝ) with hb | hb
  · exact ival (1498880294381/1342177280000 : ℝ) (11991535275703/10737418240000 : ℝ) (807305448759/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov47 hρ hρr (by linarith) hc

theorem cov45 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11990549434393/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1498880294381/1342177280000 : ℝ) with hb | hb
  · exact ival (11990549434393/10737418240000 : ℝ) (1498880294381/1342177280000 : ℝ) (6458542174203/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov46 hρ hρr (by linarith) hc

theorem cov44 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5995028256869/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11990549434393/10737418240000 : ℝ) with hb | hb
  · exact ival (5995028256869/5368709120000 : ℝ) (11990549434393/10737418240000 : ℝ) (3229320379167/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov45 hρ hρr (by linarith) hc

theorem cov43 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23979620106821/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5995028256869/5368709120000 : ℝ) with hb | hb
  · exact ival (23979620106821/21474836480000 : ℝ) (5995028256869/5368709120000 : ℝ) (12917380100799/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov44 hρ hρr (by linarith) hc

theorem cov42 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11989563593083/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23979620106821/21474836480000 : ℝ) with hb | hb
  · exact ival (11989563593083/10737418240000 : ℝ) (23979620106821/21474836480000 : ℝ) (1291747868493/429496729600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov43 hρ hρr (by linarith) hc

theorem cov41 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23978634265511/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11989563593083/10737418240000 : ℝ) with hb | hb
  · exact ival (23978634265511/21474836480000 : ℝ) (11989563593083/10737418240000 : ℝ) (12917577269061/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov42 hρ hρr (by linarith) hc

theorem cov40 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2997267668107/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23978634265511/21474836480000 : ℝ) with hb | hb
  · exact ival (2997267668107/2684354560000 : ℝ) (23978634265511/21474836480000 : ℝ) (1614709481649/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov41 hρ hρr (by linarith) hc

theorem cov39 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23977648424201/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2997267668107/2684354560000 : ℝ) with hb | hb
  · exact ival (23977648424201/21474836480000 : ℝ) (2997267668107/2684354560000 : ℝ) (12917774437323/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov40 hρ hρr (by linarith) hc

theorem cov38 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11988577751773/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23977648424201/21474836480000 : ℝ) with hb | hb
  · exact ival (11988577751773/10737418240000 : ℝ) (23977648424201/21474836480000 : ℝ) (6458936510727/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov39 hρ hρr (by linarith) hc

theorem cov37 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23976662582891/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11988577751773/10737418240000 : ℝ) with hb | hb
  · exact ival (23976662582891/21474836480000 : ℝ) (11988577751773/10737418240000 : ℝ) (2583594321117/858993459200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov38 hρ hρr (by linarith) hc

theorem cov36 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5994042415559/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23976662582891/21474836480000 : ℝ) with hb | hb
  · exact ival (5994042415559/5368709120000 : ℝ) (23976662582891/21474836480000 : ℝ) (3229517547429/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov37 hρ hρr (by linarith) hc

theorem cov35 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23975676741581/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5994042415559/5368709120000 : ℝ) with hb | hb
  · exact ival (23975676741581/21474836480000 : ℝ) (5994042415559/5368709120000 : ℝ) (12918168773847/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov36 hρ hρr (by linarith) hc

theorem cov34 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11987591910463/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23975676741581/21474836480000 : ℝ) with hb | hb
  · exact ival (11987591910463/10737418240000 : ℝ) (23975676741581/21474836480000 : ℝ) (6459133678989/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov35 hρ hρr (by linarith) hc

theorem cov33 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23974690900271/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11987591910463/10737418240000 : ℝ) with hb | hb
  · exact ival (23974690900271/21474836480000 : ℝ) (11987591910463/10737418240000 : ℝ) (12918365942109/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov34 hρ hρr (by linarith) hc

theorem cov32 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (749193686863/671088640000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23974690900271/21474836480000 : ℝ) with hb | hb
  · exact ival (749193686863/671088640000 : ℝ) (23974690900271/21474836480000 : ℝ) (80740403289/26843545600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov33 hρ hρr (by linarith) hc

theorem cov31 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23973705058961/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (749193686863/671088640000 : ℝ) with hb | hb
  · exact ival (23973705058961/21474836480000 : ℝ) (749193686863/671088640000 : ℝ) (12918563110371/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov32 hρ hρr (by linarith) hc

theorem cov30 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11986606069153/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23973705058961/21474836480000 : ℝ) with hb | hb
  · exact ival (11986606069153/10737418240000 : ℝ) (23973705058961/21474836480000 : ℝ) (6459330847251/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov31 hρ hρr (by linarith) hc

theorem cov29 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23972719217651/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11986606069153/10737418240000 : ℝ) with hb | hb
  · exact ival (23972719217651/21474836480000 : ℝ) (11986606069153/10737418240000 : ℝ) (12918760278633/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov30 hρ hρr (by linarith) hc

theorem cov28 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5993056574249/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23972719217651/21474836480000 : ℝ) with hb | hb
  · exact ival (5993056574249/5368709120000 : ℝ) (23972719217651/21474836480000 : ℝ) (3229714715691/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov29 hρ hρr (by linarith) hc

theorem cov27 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23971733376341/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5993056574249/5368709120000 : ℝ) with hb | hb
  · exact ival (23971733376341/21474836480000 : ℝ) (5993056574249/5368709120000 : ℝ) (2583791489379/858993459200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov28 hρ hρr (by linarith) hc

theorem cov26 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11985620227843/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23971733376341/21474836480000 : ℝ) with hb | hb
  · exact ival (11985620227843/10737418240000 : ℝ) (23971733376341/21474836480000 : ℝ) (6459528015513/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov27 hρ hρr (by linarith) hc

theorem cov25 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23970747535031/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11985620227843/10737418240000 : ℝ) with hb | hb
  · exact ival (23970747535031/21474836480000 : ℝ) (11985620227843/10737418240000 : ℝ) (12919154615157/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov26 hρ hρr (by linarith) hc

theorem cov24 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2996281826797/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23970747535031/21474836480000 : ℝ) with hb | hb
  · exact ival (2996281826797/2684354560000 : ℝ) (23970747535031/21474836480000 : ℝ) (1614906649911/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov25 hρ hρr (by linarith) hc

theorem cov23 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23969761693721/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2996281826797/2684354560000 : ℝ) with hb | hb
  · exact ival (23969761693721/21474836480000 : ℝ) (2996281826797/2684354560000 : ℝ) (12919351783419/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov24 hρ hρr (by linarith) hc

theorem cov22 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11984634386533/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23969761693721/21474836480000 : ℝ) with hb | hb
  · exact ival (11984634386533/10737418240000 : ℝ) (23969761693721/21474836480000 : ℝ) (258389007351/85899345920 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov23 hρ hρr (by linarith) hc

theorem cov21 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23968775852411/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11984634386533/10737418240000 : ℝ) with hb | hb
  · exact ival (23968775852411/21474836480000 : ℝ) (11984634386533/10737418240000 : ℝ) (12919548951681/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov22 hρ hρr (by linarith) hc

theorem cov20 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5992070732939/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23968775852411/21474836480000 : ℝ) with hb | hb
  · exact ival (5992070732939/5368709120000 : ℝ) (23968775852411/21474836480000 : ℝ) (3229911883953/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov21 hρ hρr (by linarith) hc

theorem cov19 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23967790011101/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5992070732939/5368709120000 : ℝ) with hb | hb
  · exact ival (23967790011101/21474836480000 : ℝ) (5992070732939/5368709120000 : ℝ) (12919746119943/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov20 hρ hρr (by linarith) hc

theorem cov18 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11983648545223/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23967790011101/21474836480000 : ℝ) with hb | hb
  · exact ival (11983648545223/10737418240000 : ℝ) (23967790011101/21474836480000 : ℝ) (6459922352037/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov19 hρ hρr (by linarith) hc

theorem cov17 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23966804169791/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11983648545223/10737418240000 : ℝ) with hb | hb
  · exact ival (23966804169791/21474836480000 : ℝ) (11983648545223/10737418240000 : ℝ) (2583988657641/858993459200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov18 hρ hρr (by linarith) hc

theorem cov16 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1497894453071/1342177280000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23966804169791/21474836480000 : ℝ) with hb | hb
  · exact ival (1497894453071/1342177280000 : ℝ) (23966804169791/21474836480000 : ℝ) (807502617021/268435456000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov17 hρ hρr (by linarith) hc

theorem cov15 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23965818328481/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1497894453071/1342177280000 : ℝ) with hb | hb
  · exact ival (23965818328481/21474836480000 : ℝ) (1497894453071/1342177280000 : ℝ) (12920140456467/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov16 hρ hρr (by linarith) hc

theorem cov14 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11982662703913/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23965818328481/21474836480000 : ℝ) with hb | hb
  · exact ival (11982662703913/10737418240000 : ℝ) (23965818328481/21474836480000 : ℝ) (6460119520299/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov15 hρ hρr (by linarith) hc

theorem cov13 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23964832487171/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11982662703913/10737418240000 : ℝ) with hb | hb
  · exact ival (23964832487171/21474836480000 : ℝ) (11982662703913/10737418240000 : ℝ) (12920337624729/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov14 hρ hρr (by linarith) hc

theorem cov12 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5991084891629/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23964832487171/21474836480000 : ℝ) with hb | hb
  · exact ival (5991084891629/5368709120000 : ℝ) (23964832487171/21474836480000 : ℝ) (646021810443/214748364800 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov13 hρ hρr (by linarith) hc

theorem cov11 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23963846645861/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5991084891629/5368709120000 : ℝ) with hb | hb
  · exact ival (23963846645861/21474836480000 : ℝ) (5991084891629/5368709120000 : ℝ) (12920534792991/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov12 hρ hρr (by linarith) hc

theorem cov10 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11981676862603/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23963846645861/21474836480000 : ℝ) with hb | hb
  · exact ival (11981676862603/10737418240000 : ℝ) (23963846645861/21474836480000 : ℝ) (6460316688561/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov11 hρ hρr (by linarith) hc

theorem cov9 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23962860804551/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11981676862603/10737418240000 : ℝ) with hb | hb
  · exact ival (23962860804551/21474836480000 : ℝ) (11981676862603/10737418240000 : ℝ) (12920731961253/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov10 hρ hρr (by linarith) hc

theorem cov8 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2995295985487/2684354560000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23962860804551/21474836480000 : ℝ) with hb | hb
  · exact ival (2995295985487/2684354560000 : ℝ) (23962860804551/21474836480000 : ℝ) (1615103818173/536870912000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov9 hρ hρr (by linarith) hc

theorem cov7 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23961874963241/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2995295985487/2684354560000 : ℝ) with hb | hb
  · exact ival (23961874963241/21474836480000 : ℝ) (2995295985487/2684354560000 : ℝ) (2584185825903/858993459200 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov8 hρ hρr (by linarith) hc

theorem cov6 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11980691021293/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23961874963241/21474836480000 : ℝ) with hb | hb
  · exact ival (11980691021293/10737418240000 : ℝ) (23961874963241/21474836480000 : ℝ) (6460513856823/2147483648000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov7 hρ hρr (by linarith) hc

theorem cov5 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23960889121931/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11980691021293/10737418240000 : ℝ) with hb | hb
  · exact ival (23960889121931/21474836480000 : ℝ) (11980691021293/10737418240000 : ℝ) (12921126297777/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov6 hρ hρr (by linarith) hc

theorem cov4 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5990099050319/5368709120000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23960889121931/21474836480000 : ℝ) with hb | hb
  · exact ival (5990099050319/5368709120000 : ℝ) (23960889121931/21474836480000 : ℝ) (3230306220477/1073741824000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov5 hρ hρr (by linarith) hc

theorem cov3 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23959903280621/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5990099050319/5368709120000 : ℝ) with hb | hb
  · exact ival (23959903280621/21474836480000 : ℝ) (5990099050319/5368709120000 : ℝ) (12921323466039/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov4 hρ hρr (by linarith) hc

theorem cov2 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11979705179983/10737418240000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23959903280621/21474836480000 : ℝ) with hb | hb
  · exact ival (11979705179983/10737418240000 : ℝ) (23959903280621/21474836480000 : ℝ) (1292142205017/429496729600 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov3 hρ hρr (by linarith) hc

theorem cov1 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (23958917439311/21474836480000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11979705179983/10737418240000 : ℝ) with hb | hb
  · exact ival (23958917439311/21474836480000 : ℝ) (11979705179983/10737418240000 : ℝ) (12921520634301/4294967296000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov2 hρ hρr (by linarith) hc

theorem cov0 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182788273/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (20621/5000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (23958917439311/21474836480000 : ℝ) with hb | hb
  · exact ival (182788273/163840000 : ℝ) (23958917439311/21474836480000 : ℝ) (98584131/32768000 : ℝ) (9/8 : ℝ) (3 : ℝ) (1177830357/10000000000 : ℝ) (10986122881/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov1 hρ hρr (by linarith) hc

end L41

open L41

theorem solution : ∀ ρ r : ℝ, 1 < ρ → ρ < r → (182788273/163840000 : ℝ) ≤ ρ → ρ ≤ (20621/5000 : ℝ) →
    (4.1242 : ℝ) ≤ ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by
  intro ρ r hρ hρr ha hb
  have := cov0 hρ hρr ha hb
  have e : (4.1242 : ℝ) = 20621 / 5000 := by norm_num
  rw [e]; exact this
