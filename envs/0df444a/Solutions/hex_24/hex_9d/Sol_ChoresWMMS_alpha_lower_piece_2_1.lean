-- Prove2me | solution 1 for ChoresWMMS.alpha_lower_piece_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:55:27.24446+00:00
-- url     : https://prove2.me/submissions/8c2470ce-087e-4829-80eb-10f7d68077f2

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


theorem lg0 : (1029161241/10000000000 : ℝ) ≤ Real.log (1135/1024 : ℝ) ∧ Real.log (1135/1024 : ℝ) ≤ (257290311/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (111/1135 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (111/1135 : ℝ)) = - Real.log (1135/1024 : ℝ) := by
    rw [show (1 : ℝ) - (111/1135 : ℝ) = ((1135/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg1 : (518983967/5000000000 : ℝ) ≤ Real.log (71/64 : ℝ) ∧ Real.log (71/64 : ℝ) ≤ (518983969/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (7/71 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (7/71 : ℝ)) = - Real.log (71/64 : ℝ) := by
    rw [show (1 : ℝ) - (7/71 : ℝ) = ((71/64 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg2 : (1046766879/10000000000 : ℝ) ≤ Real.log (1137/1024 : ℝ) ∧ Real.log (1137/1024 : ℝ) ≤ (1046766883/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (113/1137 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (113/1137 : ℝ)) = - Real.log (1137/1024 : ℝ) := by
    rw [show (1 : ℝ) - (113/1137 : ℝ) = ((1137/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg3 : (131944761/1250000000 : ℝ) ≤ Real.log (569/512 : ℝ) ∧ Real.log (569/512 : ℝ) ≤ (263889523/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (57/569 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (57/569 : ℝ)) = - Real.log (569/512 : ℝ) := by
    rw [show (1 : ℝ) - (57/569 : ℝ) = ((569/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg4 : (133042697/1250000000 : ℝ) ≤ Real.log (1139/1024 : ℝ) ∧ Real.log (1139/1024 : ℝ) ≤ (53217079/500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (115/1139 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (115/1139 : ℝ)) = - Real.log (1139/1024 : ℝ) := by
    rw [show (1 : ℝ) - (115/1139 : ℝ) = ((1139/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg5 : (214623471/2000000000 : ℝ) ≤ Real.log (285/256 : ℝ) ∧ Real.log (285/256 : ℝ) ≤ (13413967/125000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (29/285 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (29/285 : ℝ)) = - Real.log (285/256 : ℝ) := by
    rw [show (1 : ℝ) - (29/285 : ℝ) = ((285/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg6 : (845223/7812500 : ℝ) ≤ Real.log (1141/1024 : ℝ) ∧ Real.log (1141/1024 : ℝ) ≤ (270471361/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (117/1141 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (117/1141 : ℝ)) = - Real.log (1141/1024 : ℝ) := by
    rw [show (1 : ℝ) - (117/1141 : ℝ) = ((1141/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg7 : (1090645843/10000000000 : ℝ) ≤ Real.log (571/512 : ℝ) ∧ Real.log (571/512 : ℝ) ≤ (136330731/1250000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (59/571 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (59/571 : ℝ)) = - Real.log (571/512 : ℝ) := by
    rw [show (1 : ℝ) - (59/571 : ℝ) = ((571/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg8 : (5506065349/5000000000 : ℝ) ≤ Real.log (385/128 : ℝ) ∧ Real.log (385/128 : ℝ) ≤ (2753032677/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (129/385 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (129/385 : ℝ)) = - Real.log (385/256 : ℝ) := by
    rw [show (1 : ℝ) - (129/385 : ℝ) = ((385/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (385/128 : ℝ) = 1 * Real.log 2 + Real.log (385/256 : ℝ) := by
    rw [show (385/128 : ℝ) = (2:ℝ) ^ 1 * (385/256 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg9 : (11018622097/10000000000 : ℝ) ≤ Real.log (1541/512 : ℝ) ∧ Real.log (1541/512 : ℝ) ≤ (11018622107/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (517/1541 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (517/1541 : ℝ)) = - Real.log (1541/1024 : ℝ) := by
    rw [show (1 : ℝ) - (517/1541 : ℝ) = ((1541/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1541/512 : ℝ) = 1 * Real.log 2 + Real.log (1541/1024 : ℝ) := by
    rw [show (1541/512 : ℝ) = (2:ℝ) ^ 1 * (1541/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg10 : (2205021857/2000000000 : ℝ) ≤ Real.log (771/256 : ℝ) ∧ Real.log (771/256 : ℝ) ≤ (2205021859/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (259/771 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (259/771 : ℝ)) = - Real.log (771/512 : ℝ) := by
    rw [show (1 : ℝ) - (259/771 : ℝ) = ((771/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (771/256 : ℝ) = 1 * Real.log 2 + Real.log (771/512 : ℝ) := by
    rw [show (771/256 : ℝ) = (2:ℝ) ^ 1 * (771/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg11 : (11031592267/10000000000 : ℝ) ≤ Real.log (1543/512 : ℝ) ∧ Real.log (1543/512 : ℝ) ≤ (5515796139/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (519/1543 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (519/1543 : ℝ)) = - Real.log (1543/1024 : ℝ) := by
    rw [show (1 : ℝ) - (519/1543 : ℝ) = ((1543/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1543/512 : ℝ) = 1 * Real.log 2 + Real.log (1543/1024 : ℝ) := by
    rw [show (1543/512 : ℝ) = (2:ℝ) ^ 1 * (1543/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg12 : (11038071049/10000000000 : ℝ) ≤ Real.log (193/64 : ℝ) ∧ Real.log (193/64 : ℝ) ≤ (551903553/500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (65/193 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (65/193 : ℝ)) = - Real.log (193/128 : ℝ) := by
    rw [show (1 : ℝ) - (65/193 : ℝ) = ((193/128 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (193/64 : ℝ) = 1 * Real.log 2 + Real.log (193/128 : ℝ) := by
    rw [show (193/64 : ℝ) = (2:ℝ) ^ 1 * (193/128 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem cov312 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14622437/13107200 : ℝ) ≤ ρ) (hb : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r :=
  ival (14622437/13107200 : ℝ) (182788273/163840000 : ℝ) (985856931/327680000 : ℝ) (571/512 : ℝ) (385/128 : ℝ) (136330731/1250000000 : ℝ) (5506065349/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg8.1 (by norm_num) (by norm_num)

theorem cov311 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45693163/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14622437/13107200 : ℝ) with hb | hb
  · exact ival (45693163/40960000 : ℝ) (14622437/13107200 : ℝ) (123234069/40960000 : ℝ) (571/512 : ℝ) (385/128 : ℝ) (136330731/1250000000 : ℝ) (5506065349/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov312 hρ hρr (by linarith) hc

theorem cov310 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365529683/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45693163/40960000 : ℝ) with hb | hb
  · exact ival (365529683/327680000 : ℝ) (45693163/40960000 : ℝ) (985888173/327680000 : ℝ) (571/512 : ℝ) (385/128 : ℝ) (136330731/1250000000 : ℝ) (5506065349/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov311 hρ hρr (by linarith) hc

theorem cov309 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182757031/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365529683/327680000 : ℝ) with hb | hb
  · exact ival (182757031/163840000 : ℝ) (365529683/327680000 : ℝ) (492951897/163840000 : ℝ) (571/512 : ℝ) (385/128 : ℝ) (136330731/1250000000 : ℝ) (5506065349/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov310 hρ hρr (by linarith) hc

theorem cov308 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365498441/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182757031/163840000 : ℝ) with hb | hb
  · exact ival (365498441/327680000 : ℝ) (182757031/163840000 : ℝ) (197183883/65536000 : ℝ) (571/512 : ℝ) (385/128 : ℝ) (136330731/1250000000 : ℝ) (5506065349/5000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg8.1 (by norm_num) (by norm_num)
  · exact cov309 hρ hρr (by linarith) hc

theorem cov307 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (18274141/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365498441/327680000 : ℝ) with hb | hb
  · exact ival (18274141/16384000 : ℝ) (365498441/327680000 : ℝ) (246483759/81920000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov308 hρ hρr (by linarith) hc

theorem cov306 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365467199/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (18274141/16384000 : ℝ) with hb | hb
  · exact ival (365467199/327680000 : ℝ) (18274141/16384000 : ℝ) (985950657/327680000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov307 hρ hρr (by linarith) hc

theorem cov305 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182725789/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365467199/327680000 : ℝ) with hb | hb
  · exact ival (182725789/163840000 : ℝ) (365467199/327680000 : ℝ) (492983139/163840000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov306 hρ hρr (by linarith) hc

theorem cov304 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365435957/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182725789/163840000 : ℝ) with hb | hb
  · exact ival (365435957/327680000 : ℝ) (182725789/163840000 : ℝ) (985981899/327680000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov305 hρ hρr (by linarith) hc

theorem cov303 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22838771/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365435957/327680000 : ℝ) with hb | hb
  · exact ival (22838771/20480000 : ℝ) (365435957/327680000 : ℝ) (12324969/4096000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov304 hρ hρr (by linarith) hc

theorem cov302 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (73080943/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22838771/20480000 : ℝ) with hb | hb
  · exact ival (73080943/65536000 : ℝ) (22838771/20480000 : ℝ) (986013141/327680000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov303 hρ hρr (by linarith) hc

theorem cov301 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182694547/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (73080943/65536000 : ℝ) with hb | hb
  · exact ival (182694547/163840000 : ℝ) (73080943/65536000 : ℝ) (493014381/163840000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov302 hρ hρr (by linarith) hc

theorem cov300 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365373473/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182694547/163840000 : ℝ) with hb | hb
  · exact ival (365373473/327680000 : ℝ) (182694547/163840000 : ℝ) (986044383/327680000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov301 hρ hρr (by linarith) hc

theorem cov299 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (91339463/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365373473/327680000 : ℝ) with hb | hb
  · exact ival (91339463/81920000 : ℝ) (365373473/327680000 : ℝ) (246515001/81920000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov300 hρ hρr (by linarith) hc

theorem cov298 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365342231/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (91339463/81920000 : ℝ) with hb | hb
  · exact ival (365342231/327680000 : ℝ) (91339463/81920000 : ℝ) (1577721/524288 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov299 hρ hρr (by linarith) hc

theorem cov297 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36532661/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365342231/327680000 : ℝ) with hb | hb
  · exact ival (36532661/32768000 : ℝ) (365342231/327680000 : ℝ) (493045623/163840000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov298 hρ hρr (by linarith) hc

theorem cov296 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365310989/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36532661/32768000 : ℝ) with hb | hb
  · exact ival (365310989/327680000 : ℝ) (36532661/32768000 : ℝ) (986106867/327680000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov297 hρ hρr (by linarith) hc

theorem cov295 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45661921/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365310989/327680000 : ℝ) with hb | hb
  · exact ival (45661921/40960000 : ℝ) (365310989/327680000 : ℝ) (123265311/40960000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov296 hρ hρr (by linarith) hc

theorem cov294 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365279747/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45661921/40960000 : ℝ) with hb | hb
  · exact ival (365279747/327680000 : ℝ) (45661921/40960000 : ℝ) (986138109/327680000 : ℝ) (571/512 : ℝ) (1541/512 : ℝ) (136330731/1250000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov295 hρ hρr (by linarith) hc

theorem cov293 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182632063/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365279747/327680000 : ℝ) with hb | hb
  · exact ival (182632063/163840000 : ℝ) (365279747/327680000 : ℝ) (98615373/32768000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov294 hρ hρr (by linarith) hc

theorem cov292 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (73049701/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182632063/163840000 : ℝ) with hb | hb
  · exact ival (73049701/65536000 : ℝ) (182632063/163840000 : ℝ) (986169351/327680000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov293 hρ hρr (by linarith) hc

theorem cov291 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (91308221/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (73049701/65536000 : ℝ) with hb | hb
  · exact ival (91308221/81920000 : ℝ) (73049701/65536000 : ℝ) (246546243/81920000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov292 hρ hρr (by linarith) hc

theorem cov290 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365217263/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (91308221/81920000 : ℝ) with hb | hb
  · exact ival (365217263/327680000 : ℝ) (91308221/81920000 : ℝ) (986200593/327680000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov291 hρ hρr (by linarith) hc

theorem cov289 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182600821/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365217263/327680000 : ℝ) with hb | hb
  · exact ival (182600821/163840000 : ℝ) (365217263/327680000 : ℝ) (493108107/163840000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov290 hρ hρr (by linarith) hc

theorem cov288 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365186021/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182600821/163840000 : ℝ) with hb | hb
  · exact ival (365186021/327680000 : ℝ) (182600821/163840000 : ℝ) (197246367/65536000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov289 hρ hρr (by linarith) hc

theorem cov287 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (456463/409600 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365186021/327680000 : ℝ) with hb | hb
  · exact ival (456463/409600 : ℝ) (365186021/327680000 : ℝ) (30820233/10240000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov288 hρ hρr (by linarith) hc

theorem cov286 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365154779/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (456463/409600 : ℝ) with hb | hb
  · exact ival (365154779/327680000 : ℝ) (456463/409600 : ℝ) (986263077/327680000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov287 hρ hρr (by linarith) hc

theorem cov285 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182569579/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365154779/327680000 : ℝ) with hb | hb
  · exact ival (182569579/163840000 : ℝ) (365154779/327680000 : ℝ) (493139349/163840000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov286 hρ hρr (by linarith) hc

theorem cov284 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365123537/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182569579/163840000 : ℝ) with hb | hb
  · exact ival (365123537/327680000 : ℝ) (182569579/163840000 : ℝ) (986294319/327680000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov285 hρ hρr (by linarith) hc

theorem cov283 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (91276979/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365123537/327680000 : ℝ) with hb | hb
  · exact ival (91276979/81920000 : ℝ) (365123537/327680000 : ℝ) (49315497/16384000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov284 hρ hρr (by linarith) hc

theorem cov282 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (73018459/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (91276979/81920000 : ℝ) with hb | hb
  · exact ival (73018459/65536000 : ℝ) (91276979/81920000 : ℝ) (986325561/327680000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov283 hρ hρr (by linarith) hc

theorem cov281 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182538337/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (73018459/65536000 : ℝ) with hb | hb
  · exact ival (182538337/163840000 : ℝ) (73018459/65536000 : ℝ) (493170591/163840000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov282 hρ hρr (by linarith) hc

theorem cov280 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365061053/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182538337/163840000 : ℝ) with hb | hb
  · exact ival (365061053/327680000 : ℝ) (182538337/163840000 : ℝ) (986356803/327680000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov281 hρ hρr (by linarith) hc

theorem cov279 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45630679/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365061053/327680000 : ℝ) with hb | hb
  · exact ival (45630679/40960000 : ℝ) (365061053/327680000 : ℝ) (123296553/40960000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov280 hρ hρr (by linarith) hc

theorem cov278 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (365029811/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45630679/40960000 : ℝ) with hb | hb
  · exact ival (365029811/327680000 : ℝ) (45630679/40960000 : ℝ) (197277609/65536000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov279 hρ hρr (by linarith) hc

theorem cov277 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36501419/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (365029811/327680000 : ℝ) with hb | hb
  · exact ival (36501419/32768000 : ℝ) (365029811/327680000 : ℝ) (493201833/163840000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov278 hρ hρr (by linarith) hc

theorem cov276 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364998569/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36501419/32768000 : ℝ) with hb | hb
  · exact ival (364998569/327680000 : ℝ) (36501419/32768000 : ℝ) (986419287/327680000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov277 hρ hρr (by linarith) hc

theorem cov275 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (91245737/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364998569/327680000 : ℝ) with hb | hb
  · exact ival (91245737/81920000 : ℝ) (364998569/327680000 : ℝ) (246608727/81920000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov276 hρ hρr (by linarith) hc

theorem cov274 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364967327/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (91245737/81920000 : ℝ) with hb | hb
  · exact ival (364967327/327680000 : ℝ) (91245737/81920000 : ℝ) (986450529/327680000 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov275 hρ hρr (by linarith) hc

theorem cov273 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182475853/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364967327/327680000 : ℝ) with hb | hb
  · exact ival (182475853/163840000 : ℝ) (364967327/327680000 : ℝ) (19729323/6553600 : ℝ) (1141/1024 : ℝ) (1541/512 : ℝ) (270471361/2500000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov274 hρ hρr (by linarith) hc

theorem cov272 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72987217/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182475853/163840000 : ℝ) with hb | hb
  · exact ival (72987217/65536000 : ℝ) (182475853/163840000 : ℝ) (986481771/327680000 : ℝ) (285/256 : ℝ) (1541/512 : ℝ) (13413967/125000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov273 hρ hρr (by linarith) hc

theorem cov271 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22807529/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72987217/65536000 : ℝ) with hb | hb
  · exact ival (22807529/20480000 : ℝ) (72987217/65536000 : ℝ) (61656087/20480000 : ℝ) (285/256 : ℝ) (1541/512 : ℝ) (13413967/125000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov272 hρ hρr (by linarith) hc

theorem cov270 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364904843/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22807529/20480000 : ℝ) with hb | hb
  · exact ival (364904843/327680000 : ℝ) (22807529/20480000 : ℝ) (986513013/327680000 : ℝ) (285/256 : ℝ) (1541/512 : ℝ) (13413967/125000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov271 hρ hρr (by linarith) hc

theorem cov269 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182444611/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364904843/327680000 : ℝ) with hb | hb
  · exact ival (182444611/163840000 : ℝ) (364904843/327680000 : ℝ) (493264317/163840000 : ℝ) (285/256 : ℝ) (1541/512 : ℝ) (13413967/125000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov270 hρ hρr (by linarith) hc

theorem cov268 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364873601/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182444611/163840000 : ℝ) with hb | hb
  · exact ival (364873601/327680000 : ℝ) (182444611/163840000 : ℝ) (197308851/65536000 : ℝ) (285/256 : ℝ) (1541/512 : ℝ) (13413967/125000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov269 hρ hρr (by linarith) hc

theorem cov267 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (18242899/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364873601/327680000 : ℝ) with hb | hb
  · exact ival (18242899/16384000 : ℝ) (364873601/327680000 : ℝ) (246639969/81920000 : ℝ) (285/256 : ℝ) (1541/512 : ℝ) (13413967/125000000 : ℝ) (11018622097/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg9.1 (by norm_num) (by norm_num)
  · exact cov268 hρ hρr (by linarith) hc

theorem cov266 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364842359/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (18242899/16384000 : ℝ) with hb | hb
  · exact ival (364842359/327680000 : ℝ) (18242899/16384000 : ℝ) (986575497/327680000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov267 hρ hρr (by linarith) hc

theorem cov265 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182413369/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364842359/327680000 : ℝ) with hb | hb
  · exact ival (182413369/163840000 : ℝ) (364842359/327680000 : ℝ) (493295559/163840000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov266 hρ hρr (by linarith) hc

theorem cov264 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364811117/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182413369/163840000 : ℝ) with hb | hb
  · exact ival (364811117/327680000 : ℝ) (182413369/163840000 : ℝ) (986606739/327680000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov265 hρ hρr (by linarith) hc

theorem cov263 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45599437/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364811117/327680000 : ℝ) with hb | hb
  · exact ival (45599437/40960000 : ℝ) (364811117/327680000 : ℝ) (24665559/8192000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov264 hρ hρr (by linarith) hc

theorem cov262 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729575371/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45599437/40960000 : ℝ) with hb | hb
  · exact ival (729575371/655360000 : ℝ) (45599437/40960000 : ℝ) (1973260341/655360000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov263 hρ hρr (by linarith) hc

theorem cov261 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2918239/2621440 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729575371/655360000 : ℝ) with hb | hb
  · exact ival (2918239/2621440 : ℝ) (729575371/655360000 : ℝ) (986637981/327680000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov262 hρ hρr (by linarith) hc

theorem cov260 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729544129/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2918239/2621440 : ℝ) with hb | hb
  · exact ival (729544129/655360000 : ℝ) (2918239/2621440 : ℝ) (1973291583/655360000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov261 hρ hρr (by linarith) hc

theorem cov259 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182382127/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729544129/655360000 : ℝ) with hb | hb
  · exact ival (182382127/163840000 : ℝ) (729544129/655360000 : ℝ) (493326801/163840000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov260 hρ hρr (by linarith) hc

theorem cov258 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729512887/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182382127/163840000 : ℝ) with hb | hb
  · exact ival (729512887/655360000 : ℝ) (182382127/163840000 : ℝ) (78932913/26214400 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov259 hρ hρr (by linarith) hc

theorem cov257 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364748633/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729512887/655360000 : ℝ) with hb | hb
  · exact ival (364748633/327680000 : ℝ) (729512887/655360000 : ℝ) (986669223/327680000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov258 hρ hρr (by linarith) hc

theorem cov256 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145896329/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364748633/327680000 : ℝ) with hb | hb
  · exact ival (145896329/131072000 : ℝ) (364748633/327680000 : ℝ) (1973354067/655360000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov257 hρ hρr (by linarith) hc

theorem cov255 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (91183253/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145896329/131072000 : ℝ) with hb | hb
  · exact ival (91183253/81920000 : ℝ) (145896329/131072000 : ℝ) (246671211/81920000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov256 hρ hρr (by linarith) hc

theorem cov254 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729450403/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (91183253/81920000 : ℝ) with hb | hb
  · exact ival (729450403/655360000 : ℝ) (91183253/81920000 : ℝ) (1973385309/655360000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov255 hρ hρr (by linarith) hc

theorem cov253 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364717391/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729450403/655360000 : ℝ) with hb | hb
  · exact ival (364717391/327680000 : ℝ) (729450403/655360000 : ℝ) (197340093/65536000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov254 hρ hρr (by linarith) hc

theorem cov252 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729419161/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364717391/327680000 : ℝ) with hb | hb
  · exact ival (729419161/655360000 : ℝ) (364717391/327680000 : ℝ) (1973416551/655360000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov253 hρ hρr (by linarith) hc

theorem cov251 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36470177/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729419161/655360000 : ℝ) with hb | hb
  · exact ival (36470177/32768000 : ℝ) (729419161/655360000 : ℝ) (493358043/163840000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov252 hρ hρr (by linarith) hc

theorem cov250 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729387919/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36470177/32768000 : ℝ) with hb | hb
  · exact ival (729387919/655360000 : ℝ) (36470177/32768000 : ℝ) (1973447793/655360000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov251 hρ hρr (by linarith) hc

theorem cov249 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364686149/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729387919/655360000 : ℝ) with hb | hb
  · exact ival (364686149/327680000 : ℝ) (729387919/655360000 : ℝ) (986731707/327680000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov250 hρ hρr (by linarith) hc

theorem cov248 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729356677/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364686149/327680000 : ℝ) with hb | hb
  · exact ival (729356677/655360000 : ℝ) (364686149/327680000 : ℝ) (394695807/131072000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov249 hρ hρr (by linarith) hc

theorem cov247 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5697977/5120000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729356677/655360000 : ℝ) with hb | hb
  · exact ival (5697977/5120000 : ℝ) (729356677/655360000 : ℝ) (15417927/5120000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov248 hρ hρr (by linarith) hc

theorem cov246 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145865087/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5697977/5120000 : ℝ) with hb | hb
  · exact ival (145865087/131072000 : ℝ) (5697977/5120000 : ℝ) (1973510277/655360000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov247 hρ hρr (by linarith) hc

theorem cov245 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364654907/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145865087/131072000 : ℝ) with hb | hb
  · exact ival (364654907/327680000 : ℝ) (145865087/131072000 : ℝ) (986762949/327680000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov246 hρ hρr (by linarith) hc

theorem cov244 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729294193/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364654907/327680000 : ℝ) with hb | hb
  · exact ival (729294193/655360000 : ℝ) (364654907/327680000 : ℝ) (1973541519/655360000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov245 hρ hρr (by linarith) hc

theorem cov243 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182319643/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729294193/655360000 : ℝ) with hb | hb
  · exact ival (182319643/163840000 : ℝ) (729294193/655360000 : ℝ) (98677857/32768000 : ℝ) (285/256 : ℝ) (771/256 : ℝ) (13413967/125000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov244 hρ hρr (by linarith) hc

theorem cov242 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729262951/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182319643/163840000 : ℝ) with hb | hb
  · exact ival (729262951/655360000 : ℝ) (182319643/163840000 : ℝ) (1973572761/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov243 hρ hρr (by linarith) hc

theorem cov241 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72924733/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729262951/655360000 : ℝ) with hb | hb
  · exact ival (72924733/65536000 : ℝ) (729262951/655360000 : ℝ) (986794191/327680000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov242 hρ hρr (by linarith) hc

theorem cov240 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729231709/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72924733/65536000 : ℝ) with hb | hb
  · exact ival (729231709/655360000 : ℝ) (72924733/65536000 : ℝ) (1973604003/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov241 hρ hρr (by linarith) hc

theorem cov239 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (91152011/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729231709/655360000 : ℝ) with hb | hb
  · exact ival (91152011/81920000 : ℝ) (729231709/655360000 : ℝ) (246702453/81920000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov240 hρ hρr (by linarith) hc

theorem cov238 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729200467/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (91152011/81920000 : ℝ) with hb | hb
  · exact ival (729200467/655360000 : ℝ) (91152011/81920000 : ℝ) (394727049/131072000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov239 hρ hρr (by linarith) hc

theorem cov237 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364592423/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729200467/655360000 : ℝ) with hb | hb
  · exact ival (364592423/327680000 : ℝ) (729200467/655360000 : ℝ) (986825433/327680000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov238 hρ hρr (by linarith) hc

theorem cov236 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29166769/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364592423/327680000 : ℝ) with hb | hb
  · exact ival (29166769/26214400 : ℝ) (364592423/327680000 : ℝ) (1973666487/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov237 hρ hρr (by linarith) hc

theorem cov235 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182288401/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29166769/26214400 : ℝ) with hb | hb
  · exact ival (182288401/163840000 : ℝ) (29166769/26214400 : ℝ) (493420527/163840000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov236 hρ hρr (by linarith) hc

theorem cov234 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729137983/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182288401/163840000 : ℝ) with hb | hb
  · exact ival (729137983/655360000 : ℝ) (182288401/163840000 : ℝ) (1973697729/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov235 hρ hρr (by linarith) hc

theorem cov233 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364561181/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729137983/655360000 : ℝ) with hb | hb
  · exact ival (364561181/327680000 : ℝ) (729137983/655360000 : ℝ) (39474267/13107200 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov234 hρ hρr (by linarith) hc

theorem cov232 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729106741/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364561181/327680000 : ℝ) with hb | hb
  · exact ival (729106741/655360000 : ℝ) (364561181/327680000 : ℝ) (1973728971/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov233 hρ hρr (by linarith) hc

theorem cov231 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (9113639/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729106741/655360000 : ℝ) with hb | hb
  · exact ival (9113639/8192000 : ℝ) (729106741/655360000 : ℝ) (123359037/40960000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov232 hρ hρr (by linarith) hc

theorem cov230 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729075499/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (9113639/8192000 : ℝ) with hb | hb
  · exact ival (729075499/655360000 : ℝ) (9113639/8192000 : ℝ) (1973760213/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov231 hρ hρr (by linarith) hc

theorem cov229 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364529939/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729075499/655360000 : ℝ) with hb | hb
  · exact ival (364529939/327680000 : ℝ) (729075499/655360000 : ℝ) (986887917/327680000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov230 hρ hρr (by linarith) hc

theorem cov228 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (729044257/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364529939/327680000 : ℝ) with hb | hb
  · exact ival (729044257/655360000 : ℝ) (364529939/327680000 : ℝ) (394758291/131072000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov229 hρ hρr (by linarith) hc

theorem cov227 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182257159/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (729044257/655360000 : ℝ) with hb | hb
  · exact ival (182257159/163840000 : ℝ) (729044257/655360000 : ℝ) (493451769/163840000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov228 hρ hρr (by linarith) hc

theorem cov226 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145802603/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182257159/163840000 : ℝ) with hb | hb
  · exact ival (145802603/131072000 : ℝ) (182257159/163840000 : ℝ) (1973822697/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov227 hρ hρr (by linarith) hc

theorem cov225 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364498697/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145802603/131072000 : ℝ) with hb | hb
  · exact ival (364498697/327680000 : ℝ) (145802603/131072000 : ℝ) (986919159/327680000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov226 hρ hρr (by linarith) hc

theorem cov224 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728981773/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364498697/327680000 : ℝ) with hb | hb
  · exact ival (728981773/655360000 : ℝ) (364498697/327680000 : ℝ) (1973853939/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov225 hρ hρr (by linarith) hc

theorem cov223 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (91120769/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728981773/655360000 : ℝ) with hb | hb
  · exact ival (91120769/81920000 : ℝ) (728981773/655360000 : ℝ) (49346739/16384000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov224 hρ hρr (by linarith) hc

theorem cov222 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728950531/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (91120769/81920000 : ℝ) with hb | hb
  · exact ival (728950531/655360000 : ℝ) (91120769/81920000 : ℝ) (1973885181/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov223 hρ hρr (by linarith) hc

theorem cov221 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72893491/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728950531/655360000 : ℝ) with hb | hb
  · exact ival (72893491/65536000 : ℝ) (728950531/655360000 : ℝ) (986950401/327680000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov222 hρ hρr (by linarith) hc

theorem cov220 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728919289/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72893491/65536000 : ℝ) with hb | hb
  · exact ival (728919289/655360000 : ℝ) (72893491/65536000 : ℝ) (1973916423/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov221 hρ hρr (by linarith) hc

theorem cov219 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182225917/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728919289/655360000 : ℝ) with hb | hb
  · exact ival (182225917/163840000 : ℝ) (728919289/655360000 : ℝ) (493483011/163840000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov220 hρ hρr (by linarith) hc

theorem cov218 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728888047/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182225917/163840000 : ℝ) with hb | hb
  · exact ival (728888047/655360000 : ℝ) (182225917/163840000 : ℝ) (394789533/131072000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov219 hρ hρr (by linarith) hc

theorem cov217 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364436213/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728888047/655360000 : ℝ) with hb | hb
  · exact ival (364436213/327680000 : ℝ) (728888047/655360000 : ℝ) (986981643/327680000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov218 hρ hρr (by linarith) hc

theorem cov216 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145771361/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364436213/327680000 : ℝ) with hb | hb
  · exact ival (145771361/131072000 : ℝ) (364436213/327680000 : ℝ) (1973978907/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov217 hρ hρr (by linarith) hc

theorem cov215 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22776287/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145771361/131072000 : ℝ) with hb | hb
  · exact ival (22776287/20480000 : ℝ) (145771361/131072000 : ℝ) (61687329/20480000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov216 hρ hρr (by linarith) hc

theorem cov214 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728825563/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22776287/20480000 : ℝ) with hb | hb
  · exact ival (728825563/655360000 : ℝ) (22776287/20480000 : ℝ) (1974010149/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov215 hρ hρr (by linarith) hc

theorem cov213 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364404971/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728825563/655360000 : ℝ) with hb | hb
  · exact ival (364404971/327680000 : ℝ) (728825563/655360000 : ℝ) (197402577/65536000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov214 hρ hρr (by linarith) hc

theorem cov212 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728794321/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364404971/327680000 : ℝ) with hb | hb
  · exact ival (728794321/655360000 : ℝ) (364404971/327680000 : ℝ) (1974041391/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov213 hρ hρr (by linarith) hc

theorem cov211 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7287787/6553600 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728794321/655360000 : ℝ) with hb | hb
  · exact ival (7287787/6553600 : ℝ) (728794321/655360000 : ℝ) (493514253/163840000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov212 hρ hρr (by linarith) hc

theorem cov210 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728763079/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7287787/6553600 : ℝ) with hb | hb
  · exact ival (728763079/655360000 : ℝ) (7287787/6553600 : ℝ) (1974072633/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov211 hρ hρr (by linarith) hc

theorem cov209 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364373729/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728763079/655360000 : ℝ) with hb | hb
  · exact ival (364373729/327680000 : ℝ) (728763079/655360000 : ℝ) (987044127/327680000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov210 hρ hρr (by linarith) hc

theorem cov208 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728731837/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364373729/327680000 : ℝ) with hb | hb
  · exact ival (728731837/655360000 : ℝ) (364373729/327680000 : ℝ) (15792831/5242880 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov209 hρ hρr (by linarith) hc

theorem cov207 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (91089527/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728731837/655360000 : ℝ) with hb | hb
  · exact ival (91089527/81920000 : ℝ) (728731837/655360000 : ℝ) (246764937/81920000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov208 hρ hρr (by linarith) hc

theorem cov206 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145740119/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (91089527/81920000 : ℝ) with hb | hb
  · exact ival (145740119/131072000 : ℝ) (91089527/81920000 : ℝ) (1974135117/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov207 hρ hρr (by linarith) hc

theorem cov205 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364342487/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145740119/131072000 : ℝ) with hb | hb
  · exact ival (364342487/327680000 : ℝ) (145740119/131072000 : ℝ) (987075369/327680000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov206 hρ hρr (by linarith) hc

theorem cov204 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728669353/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364342487/327680000 : ℝ) with hb | hb
  · exact ival (728669353/655360000 : ℝ) (364342487/327680000 : ℝ) (1974166359/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov205 hρ hρr (by linarith) hc

theorem cov203 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182163433/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728669353/655360000 : ℝ) with hb | hb
  · exact ival (182163433/163840000 : ℝ) (728669353/655360000 : ℝ) (98709099/32768000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov204 hρ hρr (by linarith) hc

theorem cov202 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728638111/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182163433/163840000 : ℝ) with hb | hb
  · exact ival (728638111/655360000 : ℝ) (182163433/163840000 : ℝ) (1974197601/655360000 : ℝ) (1139/1024 : ℝ) (771/256 : ℝ) (53217079/500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov203 hρ hρr (by linarith) hc

theorem cov201 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72862249/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728638111/655360000 : ℝ) with hb | hb
  · exact ival (72862249/65536000 : ℝ) (728638111/655360000 : ℝ) (987106611/327680000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov202 hρ hρr (by linarith) hc

theorem cov200 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728606869/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72862249/65536000 : ℝ) with hb | hb
  · exact ival (728606869/655360000 : ℝ) (72862249/65536000 : ℝ) (1974228843/655360000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov201 hρ hρr (by linarith) hc

theorem cov199 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45536953/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728606869/655360000 : ℝ) with hb | hb
  · exact ival (45536953/40960000 : ℝ) (728606869/655360000 : ℝ) (123390279/40960000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov200 hρ hρr (by linarith) hc

theorem cov198 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728575627/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45536953/40960000 : ℝ) with hb | hb
  · exact ival (728575627/655360000 : ℝ) (45536953/40960000 : ℝ) (394852017/131072000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov199 hρ hρr (by linarith) hc

theorem cov197 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364280003/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728575627/655360000 : ℝ) with hb | hb
  · exact ival (364280003/327680000 : ℝ) (728575627/655360000 : ℝ) (987137853/327680000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov198 hρ hρr (by linarith) hc

theorem cov196 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145708877/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364280003/327680000 : ℝ) with hb | hb
  · exact ival (145708877/131072000 : ℝ) (364280003/327680000 : ℝ) (1974291327/655360000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov197 hρ hρr (by linarith) hc

theorem cov195 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182132191/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145708877/131072000 : ℝ) with hb | hb
  · exact ival (182132191/163840000 : ℝ) (145708877/131072000 : ℝ) (493576737/163840000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov196 hρ hρr (by linarith) hc

theorem cov194 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728513143/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182132191/163840000 : ℝ) with hb | hb
  · exact ival (728513143/655360000 : ℝ) (182132191/163840000 : ℝ) (1974322569/655360000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov195 hρ hρr (by linarith) hc

theorem cov193 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364248761/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728513143/655360000 : ℝ) with hb | hb
  · exact ival (364248761/327680000 : ℝ) (728513143/655360000 : ℝ) (197433819/65536000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov194 hρ hρr (by linarith) hc

theorem cov192 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728481901/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364248761/327680000 : ℝ) with hb | hb
  · exact ival (728481901/655360000 : ℝ) (364248761/327680000 : ℝ) (1974353811/655360000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov193 hρ hρr (by linarith) hc

theorem cov191 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (18211657/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728481901/655360000 : ℝ) with hb | hb
  · exact ival (18211657/16384000 : ℝ) (728481901/655360000 : ℝ) (246796179/81920000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov192 hρ hρr (by linarith) hc

theorem cov190 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728450659/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (18211657/16384000 : ℝ) with hb | hb
  · exact ival (728450659/655360000 : ℝ) (18211657/16384000 : ℝ) (1974385053/655360000 : ℝ) (569/512 : ℝ) (771/256 : ℝ) (263889523/2500000000 : ℝ) (2205021857/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg10.1 (by norm_num) (by norm_num)
  · exact cov191 hρ hρr (by linarith) hc

theorem cov189 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364217519/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728450659/655360000 : ℝ) with hb | hb
  · exact ival (364217519/327680000 : ℝ) (728450659/655360000 : ℝ) (987200337/327680000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov190 hρ hρr (by linarith) hc

theorem cov188 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728419417/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364217519/327680000 : ℝ) with hb | hb
  · exact ival (728419417/655360000 : ℝ) (364217519/327680000 : ℝ) (394883259/131072000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov189 hρ hρr (by linarith) hc

theorem cov187 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182100949/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728419417/655360000 : ℝ) with hb | hb
  · exact ival (182100949/163840000 : ℝ) (728419417/655360000 : ℝ) (493607979/163840000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov188 hρ hρr (by linarith) hc

theorem cov186 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29135527/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182100949/163840000 : ℝ) with hb | hb
  · exact ival (29135527/26214400 : ℝ) (182100949/163840000 : ℝ) (1974447537/655360000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov187 hρ hρr (by linarith) hc

theorem cov185 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364186277/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29135527/26214400 : ℝ) with hb | hb
  · exact ival (364186277/327680000 : ℝ) (29135527/26214400 : ℝ) (987231579/327680000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov186 hρ hρr (by linarith) hc

theorem cov184 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728356933/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364186277/327680000 : ℝ) with hb | hb
  · exact ival (728356933/655360000 : ℝ) (364186277/327680000 : ℝ) (1974478779/655360000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov185 hρ hρr (by linarith) hc

theorem cov183 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11380333/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728356933/655360000 : ℝ) with hb | hb
  · exact ival (11380333/10240000 : ℝ) (728356933/655360000 : ℝ) (1234059/409600 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov184 hρ hρr (by linarith) hc

theorem cov182 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728325691/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11380333/10240000 : ℝ) with hb | hb
  · exact ival (728325691/655360000 : ℝ) (11380333/10240000 : ℝ) (1974510021/655360000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov183 hρ hρr (by linarith) hc

theorem cov181 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72831007/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728325691/655360000 : ℝ) with hb | hb
  · exact ival (72831007/65536000 : ℝ) (728325691/655360000 : ℝ) (987262821/327680000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov182 hρ hρr (by linarith) hc

theorem cov180 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728294449/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72831007/65536000 : ℝ) with hb | hb
  · exact ival (728294449/655360000 : ℝ) (72831007/65536000 : ℝ) (1974541263/655360000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov181 hρ hρr (by linarith) hc

theorem cov179 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182069707/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728294449/655360000 : ℝ) with hb | hb
  · exact ival (182069707/163840000 : ℝ) (728294449/655360000 : ℝ) (493639221/163840000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov180 hρ hρr (by linarith) hc

theorem cov178 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728263207/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182069707/163840000 : ℝ) with hb | hb
  · exact ival (728263207/655360000 : ℝ) (182069707/163840000 : ℝ) (394914501/131072000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov179 hρ hρr (by linarith) hc

theorem cov177 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364123793/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728263207/655360000 : ℝ) with hb | hb
  · exact ival (364123793/327680000 : ℝ) (728263207/655360000 : ℝ) (987294063/327680000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov178 hρ hρr (by linarith) hc

theorem cov176 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145646393/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364123793/327680000 : ℝ) with hb | hb
  · exact ival (145646393/131072000 : ℝ) (364123793/327680000 : ℝ) (1974603747/655360000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov177 hρ hρr (by linarith) hc

theorem cov175 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (91027043/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145646393/131072000 : ℝ) with hb | hb
  · exact ival (91027043/81920000 : ℝ) (145646393/131072000 : ℝ) (246827421/81920000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov176 hρ hρr (by linarith) hc

theorem cov174 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728200723/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (91027043/81920000 : ℝ) with hb | hb
  · exact ival (728200723/655360000 : ℝ) (91027043/81920000 : ℝ) (1974634989/655360000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov175 hρ hρr (by linarith) hc

theorem cov173 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364092551/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728200723/655360000 : ℝ) with hb | hb
  · exact ival (364092551/327680000 : ℝ) (728200723/655360000 : ℝ) (197465061/65536000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov174 hρ hρr (by linarith) hc

theorem cov172 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728169481/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364092551/327680000 : ℝ) with hb | hb
  · exact ival (728169481/655360000 : ℝ) (364092551/327680000 : ℝ) (1974666231/655360000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov173 hρ hρr (by linarith) hc

theorem cov171 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36407693/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728169481/655360000 : ℝ) with hb | hb
  · exact ival (36407693/32768000 : ℝ) (728169481/655360000 : ℝ) (493670463/163840000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov172 hρ hρr (by linarith) hc

theorem cov170 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728138239/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36407693/32768000 : ℝ) with hb | hb
  · exact ival (728138239/655360000 : ℝ) (36407693/32768000 : ℝ) (1974697473/655360000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov171 hρ hρr (by linarith) hc

theorem cov169 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364061309/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728138239/655360000 : ℝ) with hb | hb
  · exact ival (364061309/327680000 : ℝ) (728138239/655360000 : ℝ) (987356547/327680000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov170 hρ hρr (by linarith) hc

theorem cov168 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728106997/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364061309/327680000 : ℝ) with hb | hb
  · exact ival (728106997/655360000 : ℝ) (364061309/327680000 : ℝ) (394945743/131072000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov169 hρ hρr (by linarith) hc

theorem cov167 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45505711/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728106997/655360000 : ℝ) with hb | hb
  · exact ival (45505711/40960000 : ℝ) (728106997/655360000 : ℝ) (123421521/40960000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov168 hρ hρr (by linarith) hc

theorem cov166 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145615151/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45505711/40960000 : ℝ) with hb | hb
  · exact ival (145615151/131072000 : ℝ) (45505711/40960000 : ℝ) (1974759957/655360000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov167 hρ hρr (by linarith) hc

theorem cov165 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (364030067/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145615151/131072000 : ℝ) with hb | hb
  · exact ival (364030067/327680000 : ℝ) (145615151/131072000 : ℝ) (987387789/327680000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov166 hρ hρr (by linarith) hc

theorem cov164 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728044513/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (364030067/327680000 : ℝ) with hb | hb
  · exact ival (728044513/655360000 : ℝ) (364030067/327680000 : ℝ) (1974791199/655360000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov165 hρ hρr (by linarith) hc

theorem cov163 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (182007223/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728044513/655360000 : ℝ) with hb | hb
  · exact ival (182007223/163840000 : ℝ) (728044513/655360000 : ℝ) (98740341/32768000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov164 hρ hρr (by linarith) hc

theorem cov162 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (728013271/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (182007223/163840000 : ℝ) with hb | hb
  · exact ival (728013271/655360000 : ℝ) (182007223/163840000 : ℝ) (1974822441/655360000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov163 hρ hρr (by linarith) hc

theorem cov161 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14559953/13107200 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (728013271/655360000 : ℝ) with hb | hb
  · exact ival (14559953/13107200 : ℝ) (728013271/655360000 : ℝ) (987419031/327680000 : ℝ) (569/512 : ℝ) (1543/512 : ℝ) (263889523/2500000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov162 hρ hρr (by linarith) hc

theorem cov160 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727982029/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14559953/13107200 : ℝ) with hb | hb
  · exact ival (727982029/655360000 : ℝ) (14559953/13107200 : ℝ) (1974853683/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov161 hρ hρr (by linarith) hc

theorem cov159 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90995801/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727982029/655360000 : ℝ) with hb | hb
  · exact ival (90995801/81920000 : ℝ) (727982029/655360000 : ℝ) (246858663/81920000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov160 hρ hρr (by linarith) hc

theorem cov158 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727950787/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90995801/81920000 : ℝ) with hb | hb
  · exact ival (727950787/655360000 : ℝ) (90995801/81920000 : ℝ) (78995397/26214400 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov159 hρ hρr (by linarith) hc

theorem cov157 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363967583/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727950787/655360000 : ℝ) with hb | hb
  · exact ival (363967583/327680000 : ℝ) (727950787/655360000 : ℝ) (987450273/327680000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov158 hρ hρr (by linarith) hc

theorem cov156 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145583909/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363967583/327680000 : ℝ) with hb | hb
  · exact ival (145583909/131072000 : ℝ) (363967583/327680000 : ℝ) (1974916167/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov157 hρ hρr (by linarith) hc

theorem cov155 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181975981/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145583909/131072000 : ℝ) with hb | hb
  · exact ival (181975981/163840000 : ℝ) (145583909/131072000 : ℝ) (493732947/163840000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov156 hρ hρr (by linarith) hc

theorem cov154 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727888303/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181975981/163840000 : ℝ) with hb | hb
  · exact ival (727888303/655360000 : ℝ) (181975981/163840000 : ℝ) (1974947409/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov155 hρ hρr (by linarith) hc

theorem cov153 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363936341/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727888303/655360000 : ℝ) with hb | hb
  · exact ival (363936341/327680000 : ℝ) (727888303/655360000 : ℝ) (197496303/65536000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov154 hρ hρr (by linarith) hc

theorem cov152 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727857061/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363936341/327680000 : ℝ) with hb | hb
  · exact ival (727857061/655360000 : ℝ) (363936341/327680000 : ℝ) (1974978651/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov153 hρ hρr (by linarith) hc

theorem cov151 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4549009/4096000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727857061/655360000 : ℝ) with hb | hb
  · exact ival (4549009/4096000 : ℝ) (727857061/655360000 : ℝ) (61718571/20480000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov152 hρ hρr (by linarith) hc

theorem cov150 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727825819/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4549009/4096000 : ℝ) with hb | hb
  · exact ival (727825819/655360000 : ℝ) (4549009/4096000 : ℝ) (1975009893/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov151 hρ hρr (by linarith) hc

theorem cov149 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363905099/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727825819/655360000 : ℝ) with hb | hb
  · exact ival (363905099/327680000 : ℝ) (727825819/655360000 : ℝ) (987512757/327680000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov150 hρ hρr (by linarith) hc

theorem cov148 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727794577/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363905099/327680000 : ℝ) with hb | hb
  · exact ival (727794577/655360000 : ℝ) (363905099/327680000 : ℝ) (395008227/131072000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov149 hρ hρr (by linarith) hc

theorem cov147 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181944739/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727794577/655360000 : ℝ) with hb | hb
  · exact ival (181944739/163840000 : ℝ) (727794577/655360000 : ℝ) (493764189/163840000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov148 hρ hρr (by linarith) hc

theorem cov146 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145552667/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181944739/163840000 : ℝ) with hb | hb
  · exact ival (145552667/131072000 : ℝ) (181944739/163840000 : ℝ) (1975072377/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov147 hρ hρr (by linarith) hc

theorem cov145 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363873857/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145552667/131072000 : ℝ) with hb | hb
  · exact ival (363873857/327680000 : ℝ) (145552667/131072000 : ℝ) (987543999/327680000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov146 hρ hρr (by linarith) hc

theorem cov144 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727732093/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363873857/327680000 : ℝ) with hb | hb
  · exact ival (727732093/655360000 : ℝ) (363873857/327680000 : ℝ) (1975103619/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov145 hρ hρr (by linarith) hc

theorem cov143 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90964559/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727732093/655360000 : ℝ) with hb | hb
  · exact ival (90964559/81920000 : ℝ) (727732093/655360000 : ℝ) (49377981/16384000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov144 hρ hρr (by linarith) hc

theorem cov142 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727700851/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90964559/81920000 : ℝ) with hb | hb
  · exact ival (727700851/655360000 : ℝ) (90964559/81920000 : ℝ) (1975134861/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov143 hρ hρr (by linarith) hc

theorem cov141 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72768523/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727700851/655360000 : ℝ) with hb | hb
  · exact ival (72768523/65536000 : ℝ) (727700851/655360000 : ℝ) (987575241/327680000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov142 hρ hρr (by linarith) hc

theorem cov140 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727669609/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72768523/65536000 : ℝ) with hb | hb
  · exact ival (727669609/655360000 : ℝ) (72768523/65536000 : ℝ) (1975166103/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov141 hρ hρr (by linarith) hc

theorem cov139 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181913497/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727669609/655360000 : ℝ) with hb | hb
  · exact ival (181913497/163840000 : ℝ) (727669609/655360000 : ℝ) (493795431/163840000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov140 hρ hρr (by linarith) hc

theorem cov138 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727638367/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181913497/163840000 : ℝ) with hb | hb
  · exact ival (727638367/655360000 : ℝ) (181913497/163840000 : ℝ) (395039469/131072000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov139 hρ hρr (by linarith) hc

theorem cov137 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363811373/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727638367/655360000 : ℝ) with hb | hb
  · exact ival (363811373/327680000 : ℝ) (727638367/655360000 : ℝ) (987606483/327680000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov138 hρ hρr (by linarith) hc

theorem cov136 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5820857/5242880 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363811373/327680000 : ℝ) with hb | hb
  · exact ival (5820857/5242880 : ℝ) (363811373/327680000 : ℝ) (1975228587/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov137 hρ hρr (by linarith) hc

theorem cov135 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45474469/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5820857/5242880 : ℝ) with hb | hb
  · exact ival (45474469/40960000 : ℝ) (5820857/5242880 : ℝ) (123452763/40960000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov136 hρ hρr (by linarith) hc

theorem cov134 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727575883/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45474469/40960000 : ℝ) with hb | hb
  · exact ival (727575883/655360000 : ℝ) (45474469/40960000 : ℝ) (1975259829/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov135 hρ hρr (by linarith) hc

theorem cov133 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363780131/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727575883/655360000 : ℝ) with hb | hb
  · exact ival (363780131/327680000 : ℝ) (727575883/655360000 : ℝ) (39505509/13107200 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov134 hρ hρr (by linarith) hc

theorem cov132 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727544641/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363780131/327680000 : ℝ) with hb | hb
  · exact ival (727544641/655360000 : ℝ) (363780131/327680000 : ℝ) (1975291071/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov133 hρ hρr (by linarith) hc

theorem cov131 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36376451/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727544641/655360000 : ℝ) with hb | hb
  · exact ival (36376451/32768000 : ℝ) (727544641/655360000 : ℝ) (493826673/163840000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov132 hρ hρr (by linarith) hc

theorem cov130 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727513399/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36376451/32768000 : ℝ) with hb | hb
  · exact ival (727513399/655360000 : ℝ) (36376451/32768000 : ℝ) (1975322313/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov131 hρ hρr (by linarith) hc

theorem cov129 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363748889/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727513399/655360000 : ℝ) with hb | hb
  · exact ival (363748889/327680000 : ℝ) (727513399/655360000 : ℝ) (987668967/327680000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov130 hρ hρr (by linarith) hc

theorem cov128 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727482157/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363748889/327680000 : ℝ) with hb | hb
  · exact ival (727482157/655360000 : ℝ) (363748889/327680000 : ℝ) (395070711/131072000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov129 hρ hρr (by linarith) hc

theorem cov127 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90933317/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727482157/655360000 : ℝ) with hb | hb
  · exact ival (90933317/81920000 : ℝ) (727482157/655360000 : ℝ) (246921147/81920000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov128 hρ hρr (by linarith) hc

theorem cov126 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145490183/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90933317/81920000 : ℝ) with hb | hb
  · exact ival (145490183/131072000 : ℝ) (90933317/81920000 : ℝ) (1975384797/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov127 hρ hρr (by linarith) hc

theorem cov125 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363717647/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145490183/131072000 : ℝ) with hb | hb
  · exact ival (363717647/327680000 : ℝ) (145490183/131072000 : ℝ) (987700209/327680000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov126 hρ hρr (by linarith) hc

theorem cov124 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727419673/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363717647/327680000 : ℝ) with hb | hb
  · exact ival (727419673/655360000 : ℝ) (363717647/327680000 : ℝ) (1975416039/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov125 hρ hρr (by linarith) hc

theorem cov123 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181851013/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727419673/655360000 : ℝ) with hb | hb
  · exact ival (181851013/163840000 : ℝ) (727419673/655360000 : ℝ) (98771583/32768000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov124 hρ hρr (by linarith) hc

theorem cov122 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727388431/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181851013/163840000 : ℝ) with hb | hb
  · exact ival (727388431/655360000 : ℝ) (181851013/163840000 : ℝ) (1975447281/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov123 hρ hρr (by linarith) hc

theorem cov121 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72737281/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727388431/655360000 : ℝ) with hb | hb
  · exact ival (72737281/65536000 : ℝ) (727388431/655360000 : ℝ) (987731451/327680000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov122 hρ hρr (by linarith) hc

theorem cov120 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727357189/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72737281/65536000 : ℝ) with hb | hb
  · exact ival (727357189/655360000 : ℝ) (72737281/65536000 : ℝ) (1975478523/655360000 : ℝ) (1137/1024 : ℝ) (1543/512 : ℝ) (1046766883/10000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov121 hρ hρr (by linarith) hc

theorem cov119 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1420589/1280000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727357189/655360000 : ℝ) with hb | hb
  · exact ival (1420589/1280000 : ℝ) (727357189/655360000 : ℝ) (3858387/1280000 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov120 hρ hρr (by linarith) hc

theorem cov118 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727325947/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1420589/1280000 : ℝ) with hb | hb
  · exact ival (727325947/655360000 : ℝ) (1420589/1280000 : ℝ) (395101953/131072000 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov119 hρ hρr (by linarith) hc

theorem cov117 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363655163/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727325947/655360000 : ℝ) with hb | hb
  · exact ival (363655163/327680000 : ℝ) (727325947/655360000 : ℝ) (987762693/327680000 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov118 hρ hρr (by linarith) hc

theorem cov116 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145458941/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363655163/327680000 : ℝ) with hb | hb
  · exact ival (145458941/131072000 : ℝ) (363655163/327680000 : ℝ) (1975541007/655360000 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov117 hρ hρr (by linarith) hc

theorem cov115 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181819771/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145458941/131072000 : ℝ) with hb | hb
  · exact ival (181819771/163840000 : ℝ) (145458941/131072000 : ℝ) (493889157/163840000 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov116 hρ hρr (by linarith) hc

theorem cov114 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727263463/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181819771/163840000 : ℝ) with hb | hb
  · exact ival (727263463/655360000 : ℝ) (181819771/163840000 : ℝ) (1975572249/655360000 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov115 hρ hρr (by linarith) hc

theorem cov113 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363623921/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727263463/655360000 : ℝ) with hb | hb
  · exact ival (363623921/327680000 : ℝ) (727263463/655360000 : ℝ) (197558787/65536000 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov114 hρ hρr (by linarith) hc

theorem cov112 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727232221/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363623921/327680000 : ℝ) with hb | hb
  · exact ival (727232221/655360000 : ℝ) (363623921/327680000 : ℝ) (1975603491/655360000 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov113 hρ hρr (by linarith) hc

theorem cov111 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3636083/3276800 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727232221/655360000 : ℝ) with hb | hb
  · exact ival (3636083/3276800 : ℝ) (727232221/655360000 : ℝ) (246952389/81920000 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov112 hρ hρr (by linarith) hc

theorem cov110 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727200979/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3636083/3276800 : ℝ) with hb | hb
  · exact ival (727200979/655360000 : ℝ) (3636083/3276800 : ℝ) (1975634733/655360000 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov111 hρ hρr (by linarith) hc

theorem cov109 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363592679/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727200979/655360000 : ℝ) with hb | hb
  · exact ival (363592679/327680000 : ℝ) (727200979/655360000 : ℝ) (987825177/327680000 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov110 hρ hρr (by linarith) hc

theorem cov108 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727169737/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363592679/327680000 : ℝ) with hb | hb
  · exact ival (727169737/655360000 : ℝ) (363592679/327680000 : ℝ) (79026639/26214400 : ℝ) (71/64 : ℝ) (1543/512 : ℝ) (518983969/5000000000 : ℝ) (11031592267/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov109 hρ hρr (by linarith) hc

theorem cov107 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181788529/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727169737/655360000 : ℝ) with hb | hb
  · exact ival (181788529/163840000 : ℝ) (727169737/655360000 : ℝ) (493920399/163840000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov108 hρ hρr (by linarith) hc

theorem cov106 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145427699/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181788529/163840000 : ℝ) with hb | hb
  · exact ival (145427699/131072000 : ℝ) (181788529/163840000 : ℝ) (1975697217/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov107 hρ hρr (by linarith) hc

theorem cov105 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363561437/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145427699/131072000 : ℝ) with hb | hb
  · exact ival (363561437/327680000 : ℝ) (145427699/131072000 : ℝ) (987856419/327680000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov106 hρ hρr (by linarith) hc

theorem cov104 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727107253/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363561437/327680000 : ℝ) with hb | hb
  · exact ival (727107253/655360000 : ℝ) (363561437/327680000 : ℝ) (1975728459/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov105 hρ hρr (by linarith) hc

theorem cov103 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45443227/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727107253/655360000 : ℝ) with hb | hb
  · exact ival (45443227/40960000 : ℝ) (727107253/655360000 : ℝ) (24696801/8192000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov104 hρ hρr (by linarith) hc

theorem cov102 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727076011/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45443227/40960000 : ℝ) with hb | hb
  · exact ival (727076011/655360000 : ℝ) (45443227/40960000 : ℝ) (1975759701/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov103 hρ hρr (by linarith) hc

theorem cov101 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1454136401/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727076011/655360000 : ℝ) with hb | hb
  · exact ival (1454136401/1310720000 : ℝ) (727076011/655360000 : ℝ) (3951535023/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov102 hρ hρr (by linarith) hc

theorem cov100 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72706039/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1454136401/1310720000 : ℝ) with hb | hb
  · exact ival (72706039/65536000 : ℝ) (1454136401/1310720000 : ℝ) (987887661/327680000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov101 hρ hρr (by linarith) hc

theorem cov99 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1454105159/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72706039/65536000 : ℝ) with hb | hb
  · exact ival (1454105159/1310720000 : ℝ) (72706039/65536000 : ℝ) (790313253/262144000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov100 hρ hρr (by linarith) hc

theorem cov98 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727044769/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1454105159/1310720000 : ℝ) with hb | hb
  · exact ival (727044769/655360000 : ℝ) (1454105159/1310720000 : ℝ) (1975790943/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov99 hρ hρr (by linarith) hc

theorem cov97 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1454073917/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727044769/655360000 : ℝ) with hb | hb
  · exact ival (1454073917/1310720000 : ℝ) (727044769/655360000 : ℝ) (3951597507/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov98 hρ hρr (by linarith) hc

theorem cov96 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181757287/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1454073917/1310720000 : ℝ) with hb | hb
  · exact ival (181757287/163840000 : ℝ) (1454073917/1310720000 : ℝ) (493951641/163840000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov97 hρ hρr (by linarith) hc

theorem cov95 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58161707/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181757287/163840000 : ℝ) with hb | hb
  · exact ival (58161707/52428800 : ℝ) (181757287/163840000 : ℝ) (3951628749/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov96 hρ hρr (by linarith) hc

theorem cov94 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (727013527/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58161707/52428800 : ℝ) with hb | hb
  · exact ival (727013527/655360000 : ℝ) (58161707/52428800 : ℝ) (395164437/131072000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov95 hρ hρr (by linarith) hc

theorem cov93 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1454011433/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (727013527/655360000 : ℝ) with hb | hb
  · exact ival (1454011433/1310720000 : ℝ) (727013527/655360000 : ℝ) (3951659991/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov94 hρ hρr (by linarith) hc

theorem cov92 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363498953/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1454011433/1310720000 : ℝ) with hb | hb
  · exact ival (363498953/327680000 : ℝ) (1454011433/1310720000 : ℝ) (987918903/327680000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov93 hρ hρr (by linarith) hc

theorem cov91 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453980191/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363498953/327680000 : ℝ) with hb | hb
  · exact ival (1453980191/1310720000 : ℝ) (363498953/327680000 : ℝ) (3951691233/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov92 hρ hρr (by linarith) hc

theorem cov90 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145396457/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453980191/1310720000 : ℝ) with hb | hb
  · exact ival (145396457/131072000 : ℝ) (1453980191/1310720000 : ℝ) (1975853427/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov91 hρ hρr (by linarith) hc

theorem cov89 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453948949/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145396457/131072000 : ℝ) with hb | hb
  · exact ival (1453948949/1310720000 : ℝ) (145396457/131072000 : ℝ) (158068899/52428800 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov90 hρ hρr (by linarith) hc

theorem cov88 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90870833/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453948949/1310720000 : ℝ) with hb | hb
  · exact ival (90870833/81920000 : ℝ) (1453948949/1310720000 : ℝ) (246983631/81920000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov89 hρ hρr (by linarith) hc

theorem cov87 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453917707/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90870833/81920000 : ℝ) with hb | hb
  · exact ival (1453917707/1310720000 : ℝ) (90870833/81920000 : ℝ) (3951753717/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov88 hρ hρr (by linarith) hc

theorem cov86 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726951043/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453917707/1310720000 : ℝ) with hb | hb
  · exact ival (726951043/655360000 : ℝ) (1453917707/1310720000 : ℝ) (1975884669/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov87 hρ hρr (by linarith) hc

theorem cov85 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290777293/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726951043/655360000 : ℝ) with hb | hb
  · exact ival (290777293/262144000 : ℝ) (726951043/655360000 : ℝ) (3951784959/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov86 hρ hρr (by linarith) hc

theorem cov84 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363467711/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290777293/262144000 : ℝ) with hb | hb
  · exact ival (363467711/327680000 : ℝ) (290777293/262144000 : ℝ) (197590029/65536000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov85 hρ hρr (by linarith) hc

theorem cov83 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453855223/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363467711/327680000 : ℝ) with hb | hb
  · exact ival (1453855223/1310720000 : ℝ) (363467711/327680000 : ℝ) (3951816201/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov84 hρ hρr (by linarith) hc

theorem cov82 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726919801/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453855223/1310720000 : ℝ) with hb | hb
  · exact ival (726919801/655360000 : ℝ) (1453855223/1310720000 : ℝ) (1975915911/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov83 hρ hρr (by linarith) hc

theorem cov81 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453823981/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726919801/655360000 : ℝ) with hb | hb
  · exact ival (1453823981/1310720000 : ℝ) (726919801/655360000 : ℝ) (3951847443/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov82 hρ hρr (by linarith) hc

theorem cov80 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36345209/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453823981/1310720000 : ℝ) with hb | hb
  · exact ival (36345209/32768000 : ℝ) (1453823981/1310720000 : ℝ) (493982883/163840000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov81 hρ hρr (by linarith) hc

theorem cov79 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453792739/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36345209/32768000 : ℝ) with hb | hb
  · exact ival (1453792739/1310720000 : ℝ) (36345209/32768000 : ℝ) (790375737/262144000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov80 hρ hρr (by linarith) hc

theorem cov78 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726888559/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453792739/1310720000 : ℝ) with hb | hb
  · exact ival (726888559/655360000 : ℝ) (1453792739/1310720000 : ℝ) (1975947153/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov79 hρ hρr (by linarith) hc

theorem cov77 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453761497/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726888559/655360000 : ℝ) with hb | hb
  · exact ival (1453761497/1310720000 : ℝ) (726888559/655360000 : ℝ) (3951909927/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov78 hρ hρr (by linarith) hc

theorem cov76 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363436469/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453761497/1310720000 : ℝ) with hb | hb
  · exact ival (363436469/327680000 : ℝ) (1453761497/1310720000 : ℝ) (987981387/327680000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov77 hρ hρr (by linarith) hc

theorem cov75 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290746051/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363436469/327680000 : ℝ) with hb | hb
  · exact ival (290746051/262144000 : ℝ) (363436469/327680000 : ℝ) (3951941169/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov76 hρ hρr (by linarith) hc

theorem cov74 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726857317/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290746051/262144000 : ℝ) with hb | hb
  · exact ival (726857317/655360000 : ℝ) (290746051/262144000 : ℝ) (395195679/131072000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov75 hρ hρr (by linarith) hc

theorem cov73 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453699013/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726857317/655360000 : ℝ) with hb | hb
  · exact ival (1453699013/1310720000 : ℝ) (726857317/655360000 : ℝ) (3951972411/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov74 hρ hρr (by linarith) hc

theorem cov72 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22713803/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453699013/1310720000 : ℝ) with hb | hb
  · exact ival (22713803/20480000 : ℝ) (1453699013/1310720000 : ℝ) (61749813/20480000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov73 hρ hρr (by linarith) hc

theorem cov71 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453667771/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22713803/20480000 : ℝ) with hb | hb
  · exact ival (1453667771/1310720000 : ℝ) (22713803/20480000 : ℝ) (3952003653/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov72 hρ hρr (by linarith) hc

theorem cov70 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29073043/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453667771/1310720000 : ℝ) with hb | hb
  · exact ival (29073043/26214400 : ℝ) (1453667771/1310720000 : ℝ) (1976009637/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov71 hρ hρr (by linarith) hc

theorem cov69 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453636529/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29073043/26214400 : ℝ) with hb | hb
  · exact ival (1453636529/1310720000 : ℝ) (29073043/26214400 : ℝ) (790406979/262144000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov70 hρ hρr (by linarith) hc

theorem cov68 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363405227/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453636529/1310720000 : ℝ) with hb | hb
  · exact ival (363405227/327680000 : ℝ) (1453636529/1310720000 : ℝ) (988012629/327680000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov69 hρ hρr (by linarith) hc

theorem cov67 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453605287/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363405227/327680000 : ℝ) with hb | hb
  · exact ival (1453605287/1310720000 : ℝ) (363405227/327680000 : ℝ) (3952066137/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov68 hρ hρr (by linarith) hc

theorem cov66 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726794833/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453605287/1310720000 : ℝ) with hb | hb
  · exact ival (726794833/655360000 : ℝ) (1453605287/1310720000 : ℝ) (1976040879/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov67 hρ hρr (by linarith) hc

theorem cov65 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290714809/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726794833/655360000 : ℝ) with hb | hb
  · exact ival (290714809/262144000 : ℝ) (726794833/655360000 : ℝ) (3952097379/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov66 hρ hρr (by linarith) hc

theorem cov64 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181694803/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290714809/262144000 : ℝ) with hb | hb
  · exact ival (181694803/163840000 : ℝ) (290714809/262144000 : ℝ) (3952113/1310720 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov65 hρ hρr (by linarith) hc

theorem cov63 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453542803/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181694803/163840000 : ℝ) with hb | hb
  · exact ival (1453542803/1310720000 : ℝ) (181694803/163840000 : ℝ) (3952128621/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov64 hρ hρr (by linarith) hc

theorem cov62 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726763591/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453542803/1310720000 : ℝ) with hb | hb
  · exact ival (726763591/655360000 : ℝ) (1453542803/1310720000 : ℝ) (1976072121/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov63 hρ hρr (by linarith) hc

theorem cov61 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453511561/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726763591/655360000 : ℝ) with hb | hb
  · exact ival (1453511561/1310720000 : ℝ) (726763591/655360000 : ℝ) (3952159863/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov62 hρ hρr (by linarith) hc

theorem cov60 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72674797/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453511561/1310720000 : ℝ) with hb | hb
  · exact ival (72674797/65536000 : ℝ) (1453511561/1310720000 : ℝ) (988043871/327680000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov61 hρ hρr (by linarith) hc

theorem cov59 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453480319/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72674797/65536000 : ℝ) with hb | hb
  · exact ival (1453480319/1310720000 : ℝ) (72674797/65536000 : ℝ) (790438221/262144000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov60 hρ hρr (by linarith) hc

theorem cov58 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726732349/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453480319/1310720000 : ℝ) with hb | hb
  · exact ival (726732349/655360000 : ℝ) (1453480319/1310720000 : ℝ) (1976103363/655360000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov59 hρ hρr (by linarith) hc

theorem cov57 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453449077/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726732349/655360000 : ℝ) with hb | hb
  · exact ival (1453449077/1310720000 : ℝ) (726732349/655360000 : ℝ) (3952222347/1310720000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov58 hρ hρr (by linarith) hc

theorem cov56 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90839591/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453449077/1310720000 : ℝ) with hb | hb
  · exact ival (90839591/81920000 : ℝ) (1453449077/1310720000 : ℝ) (247014873/81920000 : ℝ) (71/64 : ℝ) (193/64 : ℝ) (518983969/5000000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov57 hρ hρr (by linarith) hc

theorem cov55 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290683567/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90839591/81920000 : ℝ) with hb | hb
  · exact ival (290683567/262144000 : ℝ) (90839591/81920000 : ℝ) (3952253589/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov56 hρ hρr (by linarith) hc

theorem cov54 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726701107/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290683567/262144000 : ℝ) with hb | hb
  · exact ival (726701107/655360000 : ℝ) (290683567/262144000 : ℝ) (395226921/131072000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov55 hρ hρr (by linarith) hc

theorem cov53 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453386593/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726701107/655360000 : ℝ) with hb | hb
  · exact ival (1453386593/1310720000 : ℝ) (726701107/655360000 : ℝ) (3952284831/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov54 hρ hρr (by linarith) hc

theorem cov52 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363342743/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453386593/1310720000 : ℝ) with hb | hb
  · exact ival (363342743/327680000 : ℝ) (1453386593/1310720000 : ℝ) (988075113/327680000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov53 hρ hρr (by linarith) hc

theorem cov51 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453355351/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363342743/327680000 : ℝ) with hb | hb
  · exact ival (1453355351/1310720000 : ℝ) (363342743/327680000 : ℝ) (3952316073/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov52 hρ hρr (by linarith) hc

theorem cov50 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145333973/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453355351/1310720000 : ℝ) with hb | hb
  · exact ival (145333973/131072000 : ℝ) (1453355351/1310720000 : ℝ) (1976165847/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov51 hρ hρr (by linarith) hc

theorem cov49 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453324109/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145333973/131072000 : ℝ) with hb | hb
  · exact ival (1453324109/1310720000 : ℝ) (145333973/131072000 : ℝ) (790469463/262144000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov50 hρ hρr (by linarith) hc

theorem cov48 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181663561/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453324109/1310720000 : ℝ) with hb | hb
  · exact ival (181663561/163840000 : ℝ) (1453324109/1310720000 : ℝ) (494045367/163840000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov49 hρ hρr (by linarith) hc

theorem cov47 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453292867/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181663561/163840000 : ℝ) with hb | hb
  · exact ival (1453292867/1310720000 : ℝ) (181663561/163840000 : ℝ) (3952378557/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov48 hρ hρr (by linarith) hc

theorem cov46 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726638623/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453292867/1310720000 : ℝ) with hb | hb
  · exact ival (726638623/655360000 : ℝ) (1453292867/1310720000 : ℝ) (1976197089/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov47 hρ hρr (by linarith) hc

theorem cov45 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11626093/10485760 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726638623/655360000 : ℝ) with hb | hb
  · exact ival (11626093/10485760 : ℝ) (726638623/655360000 : ℝ) (3952409799/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov46 hρ hρr (by linarith) hc

theorem cov44 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363311501/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11626093/10485760 : ℝ) with hb | hb
  · exact ival (363311501/327680000 : ℝ) (11626093/10485760 : ℝ) (197621271/65536000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov45 hρ hρr (by linarith) hc

theorem cov43 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453230383/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363311501/327680000 : ℝ) with hb | hb
  · exact ival (1453230383/1310720000 : ℝ) (363311501/327680000 : ℝ) (3952441041/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov44 hρ hρr (by linarith) hc

theorem cov42 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726607381/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453230383/1310720000 : ℝ) with hb | hb
  · exact ival (726607381/655360000 : ℝ) (1453230383/1310720000 : ℝ) (1976228331/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov43 hρ hρr (by linarith) hc

theorem cov41 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453199141/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726607381/655360000 : ℝ) with hb | hb
  · exact ival (1453199141/1310720000 : ℝ) (726607381/655360000 : ℝ) (3952472283/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov42 hρ hρr (by linarith) hc

theorem cov40 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (9082397/8192000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453199141/1310720000 : ℝ) with hb | hb
  · exact ival (9082397/8192000 : ℝ) (1453199141/1310720000 : ℝ) (123515247/40960000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov41 hρ hρr (by linarith) hc

theorem cov39 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453167899/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (9082397/8192000 : ℝ) with hb | hb
  · exact ival (1453167899/1310720000 : ℝ) (9082397/8192000 : ℝ) (158100141/52428800 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov40 hρ hρr (by linarith) hc

theorem cov38 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726576139/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453167899/1310720000 : ℝ) with hb | hb
  · exact ival (726576139/655360000 : ℝ) (1453167899/1310720000 : ℝ) (1976259573/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov39 hρ hρr (by linarith) hc

theorem cov37 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453136657/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726576139/655360000 : ℝ) with hb | hb
  · exact ival (1453136657/1310720000 : ℝ) (726576139/655360000 : ℝ) (3952534767/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov38 hρ hρr (by linarith) hc

theorem cov36 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363280259/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453136657/1310720000 : ℝ) with hb | hb
  · exact ival (363280259/327680000 : ℝ) (1453136657/1310720000 : ℝ) (988137597/327680000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov37 hρ hρr (by linarith) hc

theorem cov35 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290621083/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363280259/327680000 : ℝ) with hb | hb
  · exact ival (290621083/262144000 : ℝ) (363280259/327680000 : ℝ) (3952566009/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov36 hρ hρr (by linarith) hc

theorem cov34 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726544897/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290621083/262144000 : ℝ) with hb | hb
  · exact ival (726544897/655360000 : ℝ) (290621083/262144000 : ℝ) (395258163/131072000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov35 hρ hρr (by linarith) hc

theorem cov33 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453074173/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726544897/655360000 : ℝ) with hb | hb
  · exact ival (1453074173/1310720000 : ℝ) (726544897/655360000 : ℝ) (3952597251/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov34 hρ hρr (by linarith) hc

theorem cov32 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181632319/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453074173/1310720000 : ℝ) with hb | hb
  · exact ival (181632319/163840000 : ℝ) (1453074173/1310720000 : ℝ) (494076609/163840000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov33 hρ hρr (by linarith) hc

theorem cov31 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453042931/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181632319/163840000 : ℝ) with hb | hb
  · exact ival (1453042931/1310720000 : ℝ) (181632319/163840000 : ℝ) (3952628493/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov32 hρ hρr (by linarith) hc

theorem cov30 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145302731/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453042931/1310720000 : ℝ) with hb | hb
  · exact ival (145302731/131072000 : ℝ) (1453042931/1310720000 : ℝ) (1976322057/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov31 hρ hρr (by linarith) hc

theorem cov29 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1453011689/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145302731/131072000 : ℝ) with hb | hb
  · exact ival (1453011689/1310720000 : ℝ) (145302731/131072000 : ℝ) (790531947/262144000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov30 hρ hρr (by linarith) hc

theorem cov28 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363249017/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1453011689/1310720000 : ℝ) with hb | hb
  · exact ival (363249017/327680000 : ℝ) (1453011689/1310720000 : ℝ) (988168839/327680000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov29 hρ hρr (by linarith) hc

theorem cov27 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452980447/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363249017/327680000 : ℝ) with hb | hb
  · exact ival (1452980447/1310720000 : ℝ) (363249017/327680000 : ℝ) (3952690977/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov28 hρ hρr (by linarith) hc

theorem cov26 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726482413/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452980447/1310720000 : ℝ) with hb | hb
  · exact ival (726482413/655360000 : ℝ) (1452980447/1310720000 : ℝ) (1976353299/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov27 hρ hρr (by linarith) hc

theorem cov25 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290589841/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726482413/655360000 : ℝ) with hb | hb
  · exact ival (290589841/262144000 : ℝ) (726482413/655360000 : ℝ) (3952722219/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov26 hρ hρr (by linarith) hc

theorem cov24 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90808349/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290589841/262144000 : ℝ) with hb | hb
  · exact ival (90808349/81920000 : ℝ) (290589841/262144000 : ℝ) (49409223/16384000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov25 hρ hρr (by linarith) hc

theorem cov23 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452917963/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90808349/81920000 : ℝ) with hb | hb
  · exact ival (1452917963/1310720000 : ℝ) (90808349/81920000 : ℝ) (3952753461/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov24 hρ hρr (by linarith) hc

theorem cov22 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726451171/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452917963/1310720000 : ℝ) with hb | hb
  · exact ival (726451171/655360000 : ℝ) (1452917963/1310720000 : ℝ) (1976384541/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov23 hρ hρr (by linarith) hc

theorem cov21 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452886721/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726451171/655360000 : ℝ) with hb | hb
  · exact ival (1452886721/1310720000 : ℝ) (726451171/655360000 : ℝ) (3952784703/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov22 hρ hρr (by linarith) hc

theorem cov20 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14528711/13107200 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452886721/1310720000 : ℝ) with hb | hb
  · exact ival (14528711/13107200 : ℝ) (1452886721/1310720000 : ℝ) (988200081/327680000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov21 hρ hρr (by linarith) hc

theorem cov19 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452855479/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14528711/13107200 : ℝ) with hb | hb
  · exact ival (1452855479/1310720000 : ℝ) (14528711/13107200 : ℝ) (790563189/262144000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov20 hρ hρr (by linarith) hc

theorem cov18 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726419929/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452855479/1310720000 : ℝ) with hb | hb
  · exact ival (726419929/655360000 : ℝ) (1452855479/1310720000 : ℝ) (1976415783/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov19 hρ hρr (by linarith) hc

theorem cov17 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452824237/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726419929/655360000 : ℝ) with hb | hb
  · exact ival (1452824237/1310720000 : ℝ) (726419929/655360000 : ℝ) (3952847187/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov18 hρ hρr (by linarith) hc

theorem cov16 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181601077/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452824237/1310720000 : ℝ) with hb | hb
  · exact ival (181601077/163840000 : ℝ) (1452824237/1310720000 : ℝ) (494107851/163840000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov17 hρ hρr (by linarith) hc

theorem cov15 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290558599/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181601077/163840000 : ℝ) with hb | hb
  · exact ival (290558599/262144000 : ℝ) (181601077/163840000 : ℝ) (3952878429/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov16 hρ hρr (by linarith) hc

theorem cov14 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726388687/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290558599/262144000 : ℝ) with hb | hb
  · exact ival (726388687/655360000 : ℝ) (290558599/262144000 : ℝ) (79057881/26214400 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov15 hρ hρr (by linarith) hc

theorem cov13 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452761753/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726388687/655360000 : ℝ) with hb | hb
  · exact ival (1452761753/1310720000 : ℝ) (726388687/655360000 : ℝ) (3952909671/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov14 hρ hρr (by linarith) hc

theorem cov12 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363186533/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452761753/1310720000 : ℝ) with hb | hb
  · exact ival (363186533/327680000 : ℝ) (1452761753/1310720000 : ℝ) (988231323/327680000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov13 hρ hρr (by linarith) hc

theorem cov11 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452730511/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363186533/327680000 : ℝ) with hb | hb
  · exact ival (1452730511/1310720000 : ℝ) (363186533/327680000 : ℝ) (3952940913/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov12 hρ hρr (by linarith) hc

theorem cov10 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145271489/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452730511/1310720000 : ℝ) with hb | hb
  · exact ival (145271489/131072000 : ℝ) (1452730511/1310720000 : ℝ) (1976478267/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov11 hρ hρr (by linarith) hc

theorem cov9 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452699269/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145271489/131072000 : ℝ) with hb | hb
  · exact ival (1452699269/1310720000 : ℝ) (145271489/131072000 : ℝ) (790594431/262144000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov10 hρ hρr (by linarith) hc

theorem cov8 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11349091/10240000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452699269/1310720000 : ℝ) with hb | hb
  · exact ival (11349091/10240000 : ℝ) (1452699269/1310720000 : ℝ) (30882717/10240000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov9 hρ hρr (by linarith) hc

theorem cov7 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452668027/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11349091/10240000 : ℝ) with hb | hb
  · exact ival (1452668027/1310720000 : ℝ) (11349091/10240000 : ℝ) (3953003397/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov8 hρ hρr (by linarith) hc

theorem cov6 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726326203/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452668027/1310720000 : ℝ) with hb | hb
  · exact ival (726326203/655360000 : ℝ) (1452668027/1310720000 : ℝ) (1976509509/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov7 hρ hρr (by linarith) hc

theorem cov5 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290527357/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726326203/655360000 : ℝ) with hb | hb
  · exact ival (290527357/262144000 : ℝ) (726326203/655360000 : ℝ) (3953034639/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov6 hρ hρr (by linarith) hc

theorem cov4 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363155291/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290527357/262144000 : ℝ) with hb | hb
  · exact ival (363155291/327680000 : ℝ) (290527357/262144000 : ℝ) (197652513/65536000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov5 hρ hρr (by linarith) hc

theorem cov3 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452605543/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363155291/327680000 : ℝ) with hb | hb
  · exact ival (1452605543/1310720000 : ℝ) (363155291/327680000 : ℝ) (3953065881/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov4 hρ hρr (by linarith) hc

theorem cov2 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726294961/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452605543/1310720000 : ℝ) with hb | hb
  · exact ival (726294961/655360000 : ℝ) (1452605543/1310720000 : ℝ) (1976540751/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov3 hρ hρr (by linarith) hc

theorem cov1 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452574301/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726294961/655360000 : ℝ) with hb | hb
  · exact ival (1452574301/1310720000 : ℝ) (726294961/655360000 : ℝ) (3953097123/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov2 hρ hρr (by linarith) hc

theorem cov0 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36313967/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (182788273/163840000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452574301/1310720000 : ℝ) with hb | hb
  · exact ival (36313967/32768000 : ℝ) (1452574301/1310720000 : ℝ) (494139093/163840000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg12.1 (by norm_num) (by norm_num)
  · exact cov1 hρ hρr (by linarith) hc

end L41

open L41

theorem solution : ∀ ρ r : ℝ, 1 < ρ → ρ < r → (36313967/32768000 : ℝ) ≤ ρ → ρ ≤ (182788273/163840000 : ℝ) →
    (4.1242 : ℝ) ≤ ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by
  intro ρ r hρ hρr ha hb
  have := cov0 hρ hρr ha hb
  have e : (4.1242 : ℝ) = 20621 / 5000 := by norm_num
  rw [e]; exact this
