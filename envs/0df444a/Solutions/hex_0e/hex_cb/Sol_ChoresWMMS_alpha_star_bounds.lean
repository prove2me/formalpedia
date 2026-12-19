-- Prove2me | solution 1 for ChoresWMMS.alpha_star_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:26:07.904841+00:00
-- url     : https://prove2.me/submissions/2abd7e75-8612-423a-bee0-43f30045532a

import Mathlib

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
    (hma : (103/25 : ℝ) - a ≤ m) (hUgb : Real.log gb ≤ Ugb) (hLgm : Lgm ≤ Real.log gm)
    (hU0 : 0 ≤ Ugb + b / gb - 1)
    (hchk : m * (1 + (Ugb + b / gb - 1)) / a ≤ 2 + (Lgm + 1 - gm / m) - (Ugb + b / gb - 1)) :
    (103/25 : ℝ) ≤ α ρ r := by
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

theorem lg0 : (0 : ℝ) ≤ Real.log (1 : ℝ) ∧ Real.log (1 : ℝ) ≤ (0 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have e : Real.log (1 : ℝ) = 0 * Real.log 2 := by
    rw [show (1 : ℝ) = (2:ℝ) ^ 0 by norm_num, Real.log_pow]; norm_num
  rw [e]; constructor <;> nlinarith

theorem lg1 : (769291/25000000 : ℝ) ≤ Real.log (33/32 : ℝ) ∧ Real.log (33/32 : ℝ) ≤ (1538583/50000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/33 : ℝ)) (by norm_num [abs_of_pos]) 5
  have h1 : Real.log (1 - (1/33 : ℝ)) = - Real.log (33/32 : ℝ) := by
    rw [show (1 : ℝ) - (1/33 : ℝ) = ((33/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg2 : (303123/5000000 : ℝ) ≤ Real.log (17/16 : ℝ) ∧ Real.log (17/16 : ℝ) ≤ (6062463/100000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/17 : ℝ)) (by norm_num [abs_of_pos]) 6
  have h1 : Real.log (1 - (1/17 : ℝ)) = - Real.log (17/16 : ℝ) := by
    rw [show (1 : ℝ) - (1/17 : ℝ) = ((17/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg3 : (4480607/50000000 : ℝ) ≤ Real.log (35/32 : ℝ) ∧ Real.log (35/32 : ℝ) ≤ (8961217/100000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/35 : ℝ)) (by norm_num [abs_of_pos]) 7
  have h1 : Real.log (1 - (3/35 : ℝ)) = - Real.log (35/32 : ℝ) := by
    rw [show (1 : ℝ) - (3/35 : ℝ) = ((35/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg4 : (5889151/50000000 : ℝ) ≤ Real.log (9/8 : ℝ) ∧ Real.log (9/8 : ℝ) ≤ (46009/390625 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/9 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (1/9 : ℝ)) = - Real.log (9/8 : ℝ) := by
    rw [show (1 : ℝ) - (1/9 : ℝ) = ((9/8 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg5 : (7259099/50000000 : ℝ) ≤ Real.log (37/32 : ℝ) ∧ Real.log (37/32 : ℝ) ≤ (14518203/100000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (5/37 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (5/37 : ℝ)) = - Real.log (37/32 : ℝ) := by
    rw [show (1 : ℝ) - (5/37 : ℝ) = ((37/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg6 : (17185023/100000000 : ℝ) ≤ Real.log (19/16 : ℝ) ∧ Real.log (19/16 : ℝ) ≤ (17185027/100000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/19 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (3/19 : ℝ)) = - Real.log (19/16 : ℝ) := by
    rw [show (1 : ℝ) - (3/19 : ℝ) = ((19/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg7 : (4945643/25000000 : ℝ) ≤ Real.log (39/32 : ℝ) ∧ Real.log (39/32 : ℝ) ≤ (1236411/6250000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (7/39 : ℝ)) (by norm_num [abs_of_pos]) 10
  have h1 : Real.log (1 - (7/39 : ℝ)) = - Real.log (39/32 : ℝ) := by
    rw [show (1 : ℝ) - (7/39 : ℝ) = ((39/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg8 : (22314353/100000000 : ℝ) ≤ Real.log (5/4 : ℝ) ∧ Real.log (5/4 : ℝ) ≤ (5578589/25000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/5 : ℝ)) (by norm_num [abs_of_pos]) 11
  have h1 : Real.log (1 - (1/5 : ℝ)) = - Real.log (5/4 : ℝ) := by
    rw [show (1 : ℝ) - (1/5 : ℝ) = ((5/4 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg9 : (24783613/100000000 : ℝ) ≤ Real.log (41/32 : ℝ) ∧ Real.log (41/32 : ℝ) ≤ (12391809/50000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (9/41 : ℝ)) (by norm_num [abs_of_pos]) 11
  have h1 : Real.log (1 - (9/41 : ℝ)) = - Real.log (41/32 : ℝ) := by
    rw [show (1 : ℝ) - (9/41 : ℝ) = ((41/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg10 : (27193369/100000000 : ℝ) ≤ Real.log (21/16 : ℝ) ∧ Real.log (21/16 : ℝ) ≤ (27193373/100000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (5/21 : ℝ)) (by norm_num [abs_of_pos]) 12
  have h1 : Real.log (1 - (5/21 : ℝ)) = - Real.log (21/16 : ℝ) := by
    rw [show (1 : ℝ) - (5/21 : ℝ) = ((21/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg11 : (29546419/100000000 : ℝ) ≤ Real.log (43/32 : ℝ) ∧ Real.log (43/32 : ℝ) ≤ (14773211/50000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (11/43 : ℝ)) (by norm_num [abs_of_pos]) 13
  have h1 : Real.log (1 - (11/43 : ℝ)) = - Real.log (43/32 : ℝ) := by
    rw [show (1 : ℝ) - (11/43 : ℝ) = ((43/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg12 : (3184537/10000000 : ℝ) ≤ Real.log (11/8 : ℝ) ∧ Real.log (11/8 : ℝ) ≤ (254763/800000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/11 : ℝ)) (by norm_num [abs_of_pos]) 13
  have h1 : Real.log (1 - (3/11 : ℝ)) = - Real.log (11/8 : ℝ) := by
    rw [show (1 : ℝ) - (3/11 : ℝ) = ((11/8 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg13 : (2130791/6250000 : ℝ) ≤ Real.log (45/32 : ℝ) ∧ Real.log (45/32 : ℝ) ≤ (1704633/5000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (13/45 : ℝ)) (by norm_num [abs_of_pos]) 14
  have h1 : Real.log (1 - (13/45 : ℝ)) = - Real.log (45/32 : ℝ) := by
    rw [show (1 : ℝ) - (13/45 : ℝ) = ((45/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg14 : (36290547/100000000 : ℝ) ≤ Real.log (23/16 : ℝ) ∧ Real.log (23/16 : ℝ) ≤ (36290551/100000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (7/23 : ℝ)) (by norm_num [abs_of_pos]) 15
  have h1 : Real.log (1 - (7/23 : ℝ)) = - Real.log (23/16 : ℝ) := by
    rw [show (1 : ℝ) - (7/23 : ℝ) = ((23/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg15 : (38441167/100000000 : ℝ) ≤ Real.log (47/32 : ℝ) ∧ Real.log (47/32 : ℝ) ≤ (9610293/25000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (15/47 : ℝ)) (by norm_num [abs_of_pos]) 15
  have h1 : Real.log (1 - (15/47 : ℝ)) = - Real.log (47/32 : ℝ) := by
    rw [show (1 : ℝ) - (15/47 : ℝ) = ((47/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg16 : (10136627/25000000 : ℝ) ≤ Real.log (3/2 : ℝ) ∧ Real.log (3/2 : ℝ) ≤ (2534157/6250000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/3 : ℝ)) (by norm_num [abs_of_pos]) 16
  have h1 : Real.log (1 - (1/3 : ℝ)) = - Real.log (3/2 : ℝ) := by
    rw [show (1 : ℝ) - (1/3 : ℝ) = ((3/2 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg17 : (42608437/100000000 : ℝ) ≤ Real.log (49/32 : ℝ) ∧ Real.log (49/32 : ℝ) ≤ (42608441/100000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (17/49 : ℝ)) (by norm_num [abs_of_pos]) 17
  have h1 : Real.log (1 - (17/49 : ℝ)) = - Real.log (49/32 : ℝ) := by
    rw [show (1 : ℝ) - (17/49 : ℝ) = ((49/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg18 : (44628707/100000000 : ℝ) ≤ Real.log (25/16 : ℝ) ∧ Real.log (25/16 : ℝ) ≤ (5578589/12500000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (9/25 : ℝ)) (by norm_num [abs_of_pos]) 17
  have h1 : Real.log (1 - (9/25 : ℝ)) = - Real.log (25/16 : ℝ) := by
    rw [show (1 : ℝ) - (9/25 : ℝ) = ((25/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg19 : (4660897/10000000 : ℝ) ≤ Real.log (51/32 : ℝ) ∧ Real.log (51/32 : ℝ) ≤ (1864359/4000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (19/51 : ℝ)) (by norm_num [abs_of_pos]) 18
  have h1 : Real.log (1 - (19/51 : ℝ)) = - Real.log (51/32 : ℝ) := by
    rw [show (1 : ℝ) - (19/51 : ℝ) = ((51/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg20 : (48550779/100000000 : ℝ) ≤ Real.log (13/8 : ℝ) ∧ Real.log (13/8 : ℝ) ≤ (48550783/100000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (5/13 : ℝ)) (by norm_num [abs_of_pos]) 19
  have h1 : Real.log (1 - (5/13 : ℝ)) = - Real.log (13/8 : ℝ) := by
    rw [show (1 : ℝ) - (5/13 : ℝ) = ((13/8 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg21 : (13081203/25000000 : ℝ) ≤ Real.log (27/16 : ℝ) ∧ Real.log (27/16 : ℝ) ≤ (3270301/6250000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (11/27 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (11/27 : ℝ)) = - Real.log (27/16 : ℝ) := by
    rw [show (1 : ℝ) - (11/27 : ℝ) = ((27/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg22 : (6995197/12500000 : ℝ) ≤ Real.log (7/4 : ℝ) ∧ Real.log (7/4 : ℝ) ≤ (55961581/100000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/7 : ℝ)) (by norm_num [abs_of_pos]) 21
  have h1 : Real.log (1 - (3/7 : ℝ)) = - Real.log (7/4 : ℝ) := by
    rw [show (1 : ℝ) - (3/7 : ℝ) = ((7/4 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg23 : (28865767/50000000 : ℝ) ≤ Real.log (57/32 : ℝ) ∧ Real.log (57/32 : ℝ) ≤ (28865769/50000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (25/57 : ℝ)) (by norm_num [abs_of_pos]) 22
  have h1 : Real.log (1 - (25/57 : ℝ)) = - Real.log (57/32 : ℝ) := by
    rw [show (1 : ℝ) - (25/57 : ℝ) = ((57/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg24 : (62860863/100000000 : ℝ) ≤ Real.log (15/8 : ℝ) ∧ Real.log (15/8 : ℝ) ≤ (62860867/100000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (7/15 : ℝ)) (by norm_num [abs_of_pos]) 24
  have h1 : Real.log (1 - (7/15 : ℝ)) = - Real.log (15/8 : ℝ) := by
    rw [show (1 : ℝ) - (7/15 : ℝ) = ((15/8 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg25 : (13227969/20000000 : ℝ) ≤ Real.log (31/16 : ℝ) ∧ Real.log (31/16 : ℝ) ≤ (1322797/2000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (15/31 : ℝ)) (by norm_num [abs_of_pos]) 25
  have h1 : Real.log (1 - (15/31 : ℝ)) = - Real.log (31/16 : ℝ) := by
    rw [show (1 : ℝ) - (15/31 : ℝ) = ((31/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg26 : (67739879/100000000 : ℝ) ≤ Real.log (63/32 : ℝ) ∧ Real.log (63/32 : ℝ) ≤ (13547977/20000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (31/63 : ℝ)) (by norm_num [abs_of_pos]) 25
  have h1 : Real.log (1 - (31/63 : ℝ)) = - Real.log (63/32 : ℝ) := by
    rw [show (1 : ℝ) - (31/63 : ℝ) = ((63/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg27 : (7537717803/10000000000 : ℝ) ≤ Real.log (17/8 : ℝ) ∧ Real.log (17/8 : ℝ) ≤ (1884429527/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/17 : ℝ)) (by norm_num [abs_of_pos]) 6
  have h1 : Real.log (1 - (1/17 : ℝ)) = - Real.log (17/16 : ℝ) := by
    rw [show (1 : ℝ) - (1/17 : ℝ) = ((17/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (17/8 : ℝ) = 1 * Real.log 2 + Real.log (17/16 : ℝ) := by
    rw [show (17/8 : ℝ) = (2:ℝ) ^ 1 * (17/16 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg28 : (7827593203/10000000000 : ℝ) ≤ Real.log (35/16 : ℝ) ∧ Real.log (35/16 : ℝ) ≤ (1956898377/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/35 : ℝ)) (by norm_num [abs_of_pos]) 7
  have h1 : Real.log (1 - (3/35 : ℝ)) = - Real.log (35/32 : ℝ) := by
    rw [show (1 : ℝ) - (3/35 : ℝ) = ((35/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (35/16 : ℝ) = 1 * Real.log 2 + Real.log (35/32 : ℝ) := by
    rw [show (35/16 : ℝ) = (2:ℝ) ^ 1 * (35/32 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg29 : (8109302003/10000000000 : ℝ) ≤ Real.log (9/4 : ℝ) ∧ Real.log (9/4 : ℝ) ≤ (126707847/156250000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/9 : ℝ)) (by norm_num [abs_of_pos]) 8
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

theorem lg30 : (8383291603/10000000000 : ℝ) ≤ Real.log (37/16 : ℝ) ∧ Real.log (37/16 : ℝ) ≤ (2095823027/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (5/37 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (5/37 : ℝ)) = - Real.log (37/32 : ℝ) := by
    rw [show (1 : ℝ) - (5/37 : ℝ) = ((37/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (37/16 : ℝ) = 1 * Real.log 2 + Real.log (37/32 : ℝ) := by
    rw [show (37/16 : ℝ) = (2:ℝ) ^ 1 * (37/32 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg31 : (8649974103/10000000000 : ℝ) ≤ Real.log (19/8 : ℝ) ∧ Real.log (19/8 : ℝ) ≤ (2162493627/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/19 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (3/19 : ℝ)) = - Real.log (19/16 : ℝ) := by
    rw [show (1 : ℝ) - (3/19 : ℝ) = ((19/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (19/8 : ℝ) = 1 * Real.log 2 + Real.log (19/16 : ℝ) := by
    rw [show (19/8 : ℝ) = (2:ℝ) ^ 1 * (19/16 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg32 : (8909729003/10000000000 : ℝ) ≤ Real.log (39/16 : ℝ) ∧ Real.log (39/16 : ℝ) ≤ (69607261/78125000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (7/39 : ℝ)) (by norm_num [abs_of_pos]) 10
  have h1 : Real.log (1 - (7/39 : ℝ)) = - Real.log (39/32 : ℝ) := by
    rw [show (1 : ℝ) - (7/39 : ℝ) = ((39/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (39/16 : ℝ) = 1 * Real.log 2 + Real.log (39/32 : ℝ) := by
    rw [show (39/16 : ℝ) = (2:ℝ) ^ 1 * (39/32 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg33 : (9162907103/10000000000 : ℝ) ≤ Real.log (5/2 : ℝ) ∧ Real.log (5/2 : ℝ) ≤ (572681713/625000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/5 : ℝ)) (by norm_num [abs_of_pos]) 11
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

theorem lg34 : (9409833103/10000000000 : ℝ) ≤ Real.log (41/16 : ℝ) ∧ Real.log (41/16 : ℝ) ≤ (1176229201/1250000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (9/41 : ℝ)) (by norm_num [abs_of_pos]) 11
  have h1 : Real.log (1 - (9/41 : ℝ)) = - Real.log (41/32 : ℝ) := by
    rw [show (1 : ℝ) - (9/41 : ℝ) = ((41/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (41/16 : ℝ) = 1 * Real.log 2 + Real.log (41/32 : ℝ) := by
    rw [show (41/16 : ℝ) = (2:ℝ) ^ 1 * (41/32 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg35 : (9650808703/10000000000 : ℝ) ≤ Real.log (21/8 : ℝ) ∧ Real.log (21/8 : ℝ) ≤ (2412702277/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (5/21 : ℝ)) (by norm_num [abs_of_pos]) 12
  have h1 : Real.log (1 - (5/21 : ℝ)) = - Real.log (21/16 : ℝ) := by
    rw [show (1 : ℝ) - (5/21 : ℝ) = ((21/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (21/8 : ℝ) = 1 * Real.log 2 + Real.log (21/16 : ℝ) := by
    rw [show (21/8 : ℝ) = (2:ℝ) ^ 1 * (21/16 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg36 : (9886113703/10000000000 : ℝ) ≤ Real.log (43/16 : ℝ) ∧ Real.log (43/16 : ℝ) ≤ (1235764251/1250000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (11/43 : ℝ)) (by norm_num [abs_of_pos]) 13
  have h1 : Real.log (1 - (11/43 : ℝ)) = - Real.log (43/32 : ℝ) := by
    rw [show (1 : ℝ) - (11/43 : ℝ) = ((43/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (43/16 : ℝ) = 1 * Real.log 2 + Real.log (43/32 : ℝ) := by
    rw [show (43/16 : ℝ) = (2:ℝ) ^ 1 * (43/32 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg37 : (10116008803/10000000000 : ℝ) ≤ Real.log (11/4 : ℝ) ∧ Real.log (11/4 : ℝ) ≤ (2529002327/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3/11 : ℝ)) (by norm_num [abs_of_pos]) 13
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

theorem lg38 : (10340737403/10000000000 : ℝ) ≤ Real.log (45/16 : ℝ) ∧ Real.log (45/16 : ℝ) ≤ (646296113/625000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (13/45 : ℝ)) (by norm_num [abs_of_pos]) 14
  have h1 : Real.log (1 - (13/45 : ℝ)) = - Real.log (45/32 : ℝ) := by
    rw [show (1 : ℝ) - (13/45 : ℝ) = ((45/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (45/16 : ℝ) = 1 * Real.log 2 + Real.log (45/32 : ℝ) := by
    rw [show (45/16 : ℝ) = (2:ℝ) ^ 1 * (45/32 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg39 : (10560526503/10000000000 : ℝ) ≤ Real.log (23/8 : ℝ) ∧ Real.log (23/8 : ℝ) ≤ (2640131727/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (7/23 : ℝ)) (by norm_num [abs_of_pos]) 15
  have h1 : Real.log (1 - (7/23 : ℝ)) = - Real.log (23/16 : ℝ) := by
    rw [show (1 : ℝ) - (7/23 : ℝ) = ((23/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (23/8 : ℝ) = 1 * Real.log 2 + Real.log (23/16 : ℝ) := by
    rw [show (23/8 : ℝ) = (2:ℝ) ^ 1 * (23/16 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg40 : (10775588503/10000000000 : ℝ) ≤ Real.log (47/16 : ℝ) ∧ Real.log (47/16 : ℝ) ≤ (673474313/625000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (15/47 : ℝ)) (by norm_num [abs_of_pos]) 15
  have h1 : Real.log (1 - (15/47 : ℝ)) = - Real.log (47/32 : ℝ) := by
    rw [show (1 : ℝ) - (15/47 : ℝ) = ((47/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (47/16 : ℝ) = 1 * Real.log 2 + Real.log (47/32 : ℝ) := by
    rw [show (47/16 : ℝ) = (2:ℝ) ^ 1 * (47/32 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg41 : (10986122603/10000000000 : ℝ) ≤ Real.log (3 : ℝ) ∧ Real.log (3 : ℝ) ≤ (42914543/39062500 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/3 : ℝ)) (by norm_num [abs_of_pos]) 16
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

theorem lg42 : (11192315503/10000000000 : ℝ) ≤ Real.log (49/16 : ℝ) ∧ Real.log (49/16 : ℝ) ≤ (2798078977/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (17/49 : ℝ)) (by norm_num [abs_of_pos]) 17
  have h1 : Real.log (1 - (17/49 : ℝ)) = - Real.log (49/32 : ℝ) := by
    rw [show (1 : ℝ) - (17/49 : ℝ) = ((49/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (49/16 : ℝ) = 1 * Real.log 2 + Real.log (49/32 : ℝ) := by
    rw [show (49/16 : ℝ) = (2:ℝ) ^ 1 * (49/32 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg43 : (11394342503/10000000000 : ℝ) ≤ Real.log (25/8 : ℝ) ∧ Real.log (25/8 : ℝ) ≤ (356073219/312500000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (9/25 : ℝ)) (by norm_num [abs_of_pos]) 17
  have h1 : Real.log (1 - (9/25 : ℝ)) = - Real.log (25/16 : ℝ) := by
    rw [show (1 : ℝ) - (9/25 : ℝ) = ((25/16 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (25/8 : ℝ) = 1 * Real.log 2 + Real.log (25/16 : ℝ) := by
    rw [show (25/8 : ℝ) = (2:ℝ) ^ 1 * (25/16 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg44 : (11977031603/10000000000 : ℝ) ≤ Real.log (53/16 : ℝ) ∧ Real.log (53/16 : ℝ) ≤ (2994258027/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (21/53 : ℝ)) (by norm_num [abs_of_pos]) 19
  have h1 : Real.log (1 - (21/53 : ℝ)) = - Real.log (53/32 : ℝ) := by
    rw [show (1 : ℝ) - (21/53 : ℝ) = ((53/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (53/16 : ℝ) = 1 * Real.log 2 + Real.log (53/32 : ℝ) := by
    rw [show (53/16 : ℝ) = (2:ℝ) ^ 1 * (53/32 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg45 : (13217558103/10000000000 : ℝ) ≤ Real.log (15/4 : ℝ) ∧ Real.log (15/4 : ℝ) ≤ (3304389627/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (7/15 : ℝ)) (by norm_num [abs_of_pos]) 24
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

theorem lg46 : (7085330003/5000000000 : ℝ) ≤ Real.log (33/8 : ℝ) ∧ Real.log (33/8 : ℝ) ≤ (1771332527/1250000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/33 : ℝ)) (by norm_num [abs_of_pos]) 5
  have h1 : Real.log (1 - (1/33 : ℝ)) = - Real.log (33/32 : ℝ) := by
    rw [show (1 : ℝ) - (1/33 : ℝ) = ((33/32 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (33/8 : ℝ) = 2 * Real.log 2 + Real.log (33/32 : ℝ) := by
    rw [show (33/8 : ℝ) = (2:ℝ) ^ 2 * (33/32 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem cov227 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (373/100 : ℝ) ≤ ρ) (hb : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r :=
  ival (373/100 : ℝ) (103/25 : ℝ) (88/57 : ℝ) (33/8 : ℝ) (49/32 : ℝ) (1771332527/1250000000 : ℝ) (42608437/100000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg46.2 lg17.1 (by norm_num) (by norm_num)

theorem cov226 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (167/50 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (373/100 : ℝ) with hb | hb
  · exact ival (167/50 : ℝ) (373/100 : ℝ) (62/43 : ℝ) (15/4 : ℝ) (23/16 : ℝ) (3304389627/2500000000 : ℝ) (36290547/100000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg45.2 lg14.1 (by norm_num) (by norm_num)
  · exact cov227 hρ hρr (by linarith) hc

theorem cov225 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (59/20 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (167/50 : ℝ) with hb | hb
  · exact ival (59/20 : ℝ) (167/50 : ℝ) (83/62 : ℝ) (53/16 : ℝ) (43/32 : ℝ) (2994258027/2500000000 : ℝ) (29546419/100000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg44.2 lg11.1 (by norm_num) (by norm_num)
  · exact cov226 hρ hρr (by linarith) hc

theorem cov224 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (64/25 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (59/20 : ℝ) with hb | hb
  · exact ival (64/25 : ℝ) (59/20 : ℝ) (39/25 : ℝ) (47/16 : ℝ) (25/16 : ℝ) (673474313/625000000 : ℝ) (44628707/100000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg40.2 lg18.1 (by norm_num) (by norm_num)
  · exact cov225 hρ hρr (by linarith) hc

theorem cov223 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (473/200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (64/25 : ℝ) with hb | hb
  · exact ival (473/200 : ℝ) (64/25 : ℝ) (351/200 : ℝ) (41/16 : ℝ) (7/4 : ℝ) (1176229201/1250000000 : ℝ) (6995197/12500000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg34.2 lg22.1 (by norm_num) (by norm_num)
  · exact cov224 hρ hρr (by linarith) hc

theorem cov222 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (217/100 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (473/200 : ℝ) with hb | hb
  · exact ival (217/100 : ℝ) (473/200 : ℝ) (39/20 : ℝ) (19/8 : ℝ) (31/16 : ℝ) (2162493627/2500000000 : ℝ) (13227969/20000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg31.2 lg25.1 (by norm_num) (by norm_num)
  · exact cov223 hρ hρr (by linarith) hc

theorem cov221 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (79/40 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (217/100 : ℝ) with hb | hb
  · exact ival (79/40 : ℝ) (217/100 : ℝ) (429/200 : ℝ) (35/16 : ℝ) (17/8 : ℝ) (1956898377/2500000000 : ℝ) (7537717803/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg28.2 lg27.1 (by norm_num) (by norm_num)
  · exact cov222 hρ hρr (by linarith) hc

theorem cov220 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (751/400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (79/40 : ℝ) with hb | hb
  · exact ival (751/400 : ℝ) (79/40 : ℝ) (897/400 : ℝ) (63/32 : ℝ) (9/4 : ℝ) (13547977/20000000 : ℝ) (8109302003/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg26.2 lg29.1 (by norm_num) (by norm_num)
  · exact cov221 hρ hρr (by linarith) hc

theorem cov219 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (89/50 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (751/400 : ℝ) with hb | hb
  · exact ival (89/50 : ℝ) (751/400 : ℝ) (117/50 : ℝ) (15/8 : ℝ) (37/16 : ℝ) (62860867/100000000 : ℝ) (8383291603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg24.2 lg30.1 (by norm_num) (by norm_num)
  · exact cov220 hρ hρr (by linarith) hc

theorem cov218 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (673/400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (89/50 : ℝ) with hb | hb
  · exact ival (673/400 : ℝ) (89/50 : ℝ) (39/16 : ℝ) (57/32 : ℝ) (39/16 : ℝ) (28865769/50000000 : ℝ) (8909729003/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg23.2 lg32.1 (by norm_num) (by norm_num)
  · exact cov219 hρ hρr (by linarith) hc

theorem cov217 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1307/800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (673/400 : ℝ) with hb | hb
  · exact ival (1307/800 : ℝ) (673/400 : ℝ) (1989/800 : ℝ) (27/16 : ℝ) (5/2 : ℝ) (3270301/6250000 : ℝ) (9162907103/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg21.2 lg33.1 (by norm_num) (by norm_num)
  · exact cov218 hρ hρr (by linarith) hc

theorem cov216 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (317/200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1307/800 : ℝ) with hb | hb
  · exact ival (317/200 : ℝ) (1307/800 : ℝ) (507/200 : ℝ) (13/8 : ℝ) (41/16 : ℝ) (48550783/100000000 : ℝ) (9409833103/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg20.2 lg34.1 (by norm_num) (by norm_num)
  · exact cov217 hρ hρr (by linarith) hc

theorem cov215 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1229/800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (317/200 : ℝ) with hb | hb
  · exact ival (1229/800 : ℝ) (317/200 : ℝ) (2067/800 : ℝ) (51/32 : ℝ) (41/16 : ℝ) (1864359/4000000 : ℝ) (9409833103/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg19.2 lg34.1 (by norm_num) (by norm_num)
  · exact cov216 hρ hρr (by linarith) hc

theorem cov214 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (119/80 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1229/800 : ℝ) with hb | hb
  · exact ival (119/80 : ℝ) (1229/800 : ℝ) (1053/400 : ℝ) (49/32 : ℝ) (21/8 : ℝ) (42608441/100000000 : ℝ) (9650808703/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg17.2 lg35.1 (by norm_num) (by norm_num)
  · exact cov215 hρ hρr (by linarith) hc

theorem cov213 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2341/1600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (119/80 : ℝ) with hb | hb
  · exact ival (2341/1600 : ℝ) (119/80 : ℝ) (4251/1600 : ℝ) (3/2 : ℝ) (43/16 : ℝ) (2534157/6250000 : ℝ) (9886113703/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg16.2 lg36.1 (by norm_num) (by norm_num)
  · exact cov214 hρ hρr (by linarith) hc

theorem cov212 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1151/800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2341/1600 : ℝ) with hb | hb
  · exact ival (1151/800 : ℝ) (2341/1600 : ℝ) (429/160 : ℝ) (47/32 : ℝ) (43/16 : ℝ) (9610293/25000000 : ℝ) (9886113703/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg15.2 lg36.1 (by norm_num) (by norm_num)
  · exact cov213 hρ hρr (by linarith) hc

theorem cov211 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2263/1600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1151/800 : ℝ) with hb | hb
  · exact ival (2263/1600 : ℝ) (1151/800 : ℝ) (4329/1600 : ℝ) (23/16 : ℝ) (43/16 : ℝ) (36290551/100000000 : ℝ) (9886113703/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg14.2 lg36.1 (by norm_num) (by norm_num)
  · exact cov212 hρ hρr (by linarith) hc

theorem cov210 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (139/100 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2263/1600 : ℝ) with hb | hb
  · exact ival (139/100 : ℝ) (2263/1600 : ℝ) (273/100 : ℝ) (45/32 : ℝ) (11/4 : ℝ) (1704633/5000000 : ℝ) (10116008803/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg13.2 lg37.1 (by norm_num) (by norm_num)
  · exact cov211 hρ hρr (by linarith) hc

theorem cov209 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (437/320 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (139/100 : ℝ) with hb | hb
  · exact ival (437/320 : ℝ) (139/100 : ℝ) (4407/1600 : ℝ) (11/8 : ℝ) (11/4 : ℝ) (254763/800000 : ℝ) (10116008803/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg12.2 lg37.1 (by norm_num) (by norm_num)
  · exact cov210 hρ hρr (by linarith) hc

theorem cov208 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4331/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (437/320 : ℝ) with hb | hb
  · exact ival (4331/3200 : ℝ) (437/320 : ℝ) (8853/3200 : ℝ) (11/8 : ℝ) (11/4 : ℝ) (254763/800000 : ℝ) (10116008803/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg12.2 lg37.1 (by norm_num) (by norm_num)
  · exact cov209 hρ hρr (by linarith) hc

theorem cov207 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1073/800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4331/3200 : ℝ) with hb | hb
  · exact ival (1073/800 : ℝ) (4331/3200 : ℝ) (2223/800 : ℝ) (43/32 : ℝ) (11/4 : ℝ) (14773211/50000000 : ℝ) (10116008803/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg11.2 lg37.1 (by norm_num) (by norm_num)
  · exact cov208 hρ hρr (by linarith) hc

theorem cov206 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4253/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1073/800 : ℝ) with hb | hb
  · exact ival (4253/3200 : ℝ) (1073/800 : ℝ) (8931/3200 : ℝ) (43/32 : ℝ) (45/16 : ℝ) (14773211/50000000 : ℝ) (10340737403/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg11.2 lg38.1 (by norm_num) (by norm_num)
  · exact cov207 hρ hρr (by linarith) hc

theorem cov205 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2107/1600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4253/3200 : ℝ) with hb | hb
  · exact ival (2107/1600 : ℝ) (4253/3200 : ℝ) (897/320 : ℝ) (43/32 : ℝ) (45/16 : ℝ) (14773211/50000000 : ℝ) (10340737403/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg11.2 lg38.1 (by norm_num) (by norm_num)
  · exact cov206 hρ hρr (by linarith) hc

theorem cov204 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (167/128 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2107/1600 : ℝ) with hb | hb
  · exact ival (167/128 : ℝ) (2107/1600 : ℝ) (9009/3200 : ℝ) (21/16 : ℝ) (45/16 : ℝ) (27193373/100000000 : ℝ) (10340737403/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg10.2 lg38.1 (by norm_num) (by norm_num)
  · exact cov205 hρ hρr (by linarith) hc

theorem cov203 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (517/400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (167/128 : ℝ) with hb | hb
  · exact ival (517/400 : ℝ) (167/128 : ℝ) (1131/400 : ℝ) (21/16 : ℝ) (45/16 : ℝ) (27193373/100000000 : ℝ) (10340737403/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg10.2 lg38.1 (by norm_num) (by norm_num)
  · exact cov204 hρ hρr (by linarith) hc

theorem cov202 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8233/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (517/400 : ℝ) with hb | hb
  · exact ival (8233/6400 : ℝ) (517/400 : ℝ) (3627/1280 : ℝ) (41/32 : ℝ) (45/16 : ℝ) (12391809/50000000 : ℝ) (10340737403/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg9.2 lg38.1 (by norm_num) (by norm_num)
  · exact cov203 hρ hρr (by linarith) hc

theorem cov201 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4097/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8233/6400 : ℝ) with hb | hb
  · exact ival (4097/3200 : ℝ) (8233/6400 : ℝ) (9087/3200 : ℝ) (41/32 : ℝ) (45/16 : ℝ) (12391809/50000000 : ℝ) (10340737403/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg9.2 lg38.1 (by norm_num) (by norm_num)
  · exact cov202 hρ hρr (by linarith) hc

theorem cov200 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1631/1280 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4097/3200 : ℝ) with hb | hb
  · exact ival (1631/1280 : ℝ) (4097/3200 : ℝ) (18213/6400 : ℝ) (41/32 : ℝ) (23/8 : ℝ) (12391809/50000000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg9.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov201 hρ hρr (by linarith) hc

theorem cov199 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2029/1600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1631/1280 : ℝ) with hb | hb
  · exact ival (2029/1600 : ℝ) (1631/1280 : ℝ) (4563/1600 : ℝ) (41/32 : ℝ) (23/8 : ℝ) (12391809/50000000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg9.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov200 hρ hρr (by linarith) hc

theorem cov198 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (8077/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2029/1600 : ℝ) with hb | hb
  · exact ival (8077/6400 : ℝ) (2029/1600 : ℝ) (18291/6400 : ℝ) (41/32 : ℝ) (23/8 : ℝ) (12391809/50000000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg9.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov199 hρ hρr (by linarith) hc

theorem cov197 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (4019/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (8077/6400 : ℝ) with hb | hb
  · exact ival (4019/3200 : ℝ) (8077/6400 : ℝ) (1833/640 : ℝ) (5/4 : ℝ) (23/8 : ℝ) (5578589/25000000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg8.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov198 hρ hρr (by linarith) hc

theorem cov196 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7999/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (4019/3200 : ℝ) with hb | hb
  · exact ival (7999/6400 : ℝ) (4019/3200 : ℝ) (18369/6400 : ℝ) (5/4 : ℝ) (23/8 : ℝ) (5578589/25000000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg8.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov197 hρ hρr (by linarith) hc

theorem cov195 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (199/160 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7999/6400 : ℝ) with hb | hb
  · exact ival (199/160 : ℝ) (7999/6400 : ℝ) (2301/800 : ℝ) (5/4 : ℝ) (23/8 : ℝ) (5578589/25000000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg8.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov196 hρ hρr (by linarith) hc

theorem cov194 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7921/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (199/160 : ℝ) with hb | hb
  · exact ival (7921/6400 : ℝ) (199/160 : ℝ) (18447/6400 : ℝ) (5/4 : ℝ) (23/8 : ℝ) (5578589/25000000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg8.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov195 hρ hρr (by linarith) hc

theorem cov193 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3941/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7921/6400 : ℝ) with hb | hb
  · exact ival (3941/3200 : ℝ) (7921/6400 : ℝ) (9243/3200 : ℝ) (5/4 : ℝ) (23/8 : ℝ) (5578589/25000000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg8.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov194 hρ hρr (by linarith) hc

theorem cov192 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7843/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3941/3200 : ℝ) with hb | hb
  · exact ival (7843/6400 : ℝ) (3941/3200 : ℝ) (741/256 : ℝ) (39/32 : ℝ) (23/8 : ℝ) (1236411/6250000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov193 hρ hρr (by linarith) hc

theorem cov191 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (15647/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7843/6400 : ℝ) with hb | hb
  · exact ival (15647/12800 : ℝ) (7843/6400 : ℝ) (37089/12800 : ℝ) (39/32 : ℝ) (23/8 : ℝ) (1236411/6250000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov192 hρ hρr (by linarith) hc

theorem cov190 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1951/1600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (15647/12800 : ℝ) with hb | hb
  · exact ival (1951/1600 : ℝ) (15647/12800 : ℝ) (4641/1600 : ℝ) (39/32 : ℝ) (23/8 : ℝ) (1236411/6250000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov191 hρ hρr (by linarith) hc

theorem cov189 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (15569/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1951/1600 : ℝ) with hb | hb
  · exact ival (15569/12800 : ℝ) (1951/1600 : ℝ) (37167/12800 : ℝ) (39/32 : ℝ) (23/8 : ℝ) (1236411/6250000 : ℝ) (10560526503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg39.1 (by norm_num) (by norm_num)
  · exact cov190 hρ hρr (by linarith) hc

theorem cov188 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1553/1280 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (15569/12800 : ℝ) with hb | hb
  · exact ival (1553/1280 : ℝ) (15569/12800 : ℝ) (18603/6400 : ℝ) (39/32 : ℝ) (47/16 : ℝ) (1236411/6250000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov189 hρ hρr (by linarith) hc

theorem cov187 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (15491/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1553/1280 : ℝ) with hb | hb
  · exact ival (15491/12800 : ℝ) (1553/1280 : ℝ) (7449/2560 : ℝ) (39/32 : ℝ) (47/16 : ℝ) (1236411/6250000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov188 hρ hρr (by linarith) hc

theorem cov186 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3863/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (15491/12800 : ℝ) with hb | hb
  · exact ival (3863/3200 : ℝ) (15491/12800 : ℝ) (9321/3200 : ℝ) (39/32 : ℝ) (47/16 : ℝ) (1236411/6250000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov187 hρ hρr (by linarith) hc

theorem cov185 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (15413/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3863/3200 : ℝ) with hb | hb
  · exact ival (15413/12800 : ℝ) (3863/3200 : ℝ) (37323/12800 : ℝ) (39/32 : ℝ) (47/16 : ℝ) (1236411/6250000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov186 hρ hρr (by linarith) hc

theorem cov184 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7687/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (15413/12800 : ℝ) with hb | hb
  · exact ival (7687/6400 : ℝ) (15413/12800 : ℝ) (18681/6400 : ℝ) (39/32 : ℝ) (47/16 : ℝ) (1236411/6250000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg7.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov185 hρ hρr (by linarith) hc

theorem cov183 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3067/2560 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7687/6400 : ℝ) with hb | hb
  · exact ival (3067/2560 : ℝ) (7687/6400 : ℝ) (37401/12800 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov184 hρ hρr (by linarith) hc

theorem cov182 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (239/200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3067/2560 : ℝ) with hb | hb
  · exact ival (239/200 : ℝ) (3067/2560 : ℝ) (117/40 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov183 hρ hρr (by linarith) hc

theorem cov181 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (15257/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (239/200 : ℝ) with hb | hb
  · exact ival (15257/12800 : ℝ) (239/200 : ℝ) (37479/12800 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov182 hρ hρr (by linarith) hc

theorem cov180 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7609/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (15257/12800 : ℝ) with hb | hb
  · exact ival (7609/6400 : ℝ) (15257/12800 : ℝ) (18759/6400 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov181 hρ hρr (by linarith) hc

theorem cov179 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (15179/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7609/6400 : ℝ) with hb | hb
  · exact ival (15179/12800 : ℝ) (7609/6400 : ℝ) (37557/12800 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov180 hρ hρr (by linarith) hc

theorem cov178 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (757/640 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (15179/12800 : ℝ) with hb | hb
  · exact ival (757/640 : ℝ) (15179/12800 : ℝ) (9399/3200 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov179 hρ hρr (by linarith) hc

theorem cov177 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (30241/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (757/640 : ℝ) with hb | hb
  · exact ival (30241/25600 : ℝ) (757/640 : ℝ) (75231/25600 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov178 hρ hρr (by linarith) hc

theorem cov176 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (15101/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (30241/25600 : ℝ) with hb | hb
  · exact ival (15101/12800 : ℝ) (30241/25600 : ℝ) (7527/2560 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov177 hρ hρr (by linarith) hc

theorem cov175 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (30163/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (15101/12800 : ℝ) with hb | hb
  · exact ival (30163/25600 : ℝ) (15101/12800 : ℝ) (75309/25600 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov176 hρ hρr (by linarith) hc

theorem cov174 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7531/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (30163/25600 : ℝ) with hb | hb
  · exact ival (7531/6400 : ℝ) (30163/25600 : ℝ) (18837/6400 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov175 hρ hρr (by linarith) hc

theorem cov173 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6017/5120 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7531/6400 : ℝ) with hb | hb
  · exact ival (6017/5120 : ℝ) (7531/6400 : ℝ) (75387/25600 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov174 hρ hρr (by linarith) hc

theorem cov172 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (15023/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6017/5120 : ℝ) with hb | hb
  · exact ival (15023/12800 : ℝ) (6017/5120 : ℝ) (37713/12800 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov173 hρ hρr (by linarith) hc

theorem cov171 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (30007/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (15023/12800 : ℝ) with hb | hb
  · exact ival (30007/25600 : ℝ) (15023/12800 : ℝ) (15093/5120 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov172 hρ hρr (by linarith) hc

theorem cov170 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1873/1600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (30007/25600 : ℝ) with hb | hb
  · exact ival (1873/1600 : ℝ) (30007/25600 : ℝ) (4719/1600 : ℝ) (19/16 : ℝ) (47/16 : ℝ) (17185027/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg6.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov171 hρ hρr (by linarith) hc

theorem cov169 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29929/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1873/1600 : ℝ) with hb | hb
  · exact ival (29929/25600 : ℝ) (1873/1600 : ℝ) (75543/25600 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov170 hρ hρr (by linarith) hc

theorem cov168 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2989/2560 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29929/25600 : ℝ) with hb | hb
  · exact ival (2989/2560 : ℝ) (29929/25600 : ℝ) (37791/12800 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov169 hρ hρr (by linarith) hc

theorem cov167 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29851/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2989/2560 : ℝ) with hb | hb
  · exact ival (29851/25600 : ℝ) (2989/2560 : ℝ) (75621/25600 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov168 hρ hρr (by linarith) hc

theorem cov166 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7453/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29851/25600 : ℝ) with hb | hb
  · exact ival (7453/6400 : ℝ) (29851/25600 : ℝ) (3783/1280 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov167 hρ hρr (by linarith) hc

theorem cov165 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29773/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7453/6400 : ℝ) with hb | hb
  · exact ival (29773/25600 : ℝ) (7453/6400 : ℝ) (75699/25600 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov166 hρ hρr (by linarith) hc

theorem cov164 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14867/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29773/25600 : ℝ) with hb | hb
  · exact ival (14867/12800 : ℝ) (29773/25600 : ℝ) (37869/12800 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov165 hρ hρr (by linarith) hc

theorem cov163 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5939/5120 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14867/12800 : ℝ) with hb | hb
  · exact ival (5939/5120 : ℝ) (14867/12800 : ℝ) (75777/25600 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov164 hρ hρr (by linarith) hc

theorem cov162 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3707/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5939/5120 : ℝ) with hb | hb
  · exact ival (3707/3200 : ℝ) (5939/5120 : ℝ) (9477/3200 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov163 hρ hρr (by linarith) hc

theorem cov161 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29617/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3707/3200 : ℝ) with hb | hb
  · exact ival (29617/25600 : ℝ) (3707/3200 : ℝ) (15171/5120 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov162 hρ hρr (by linarith) hc

theorem cov160 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14789/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29617/25600 : ℝ) with hb | hb
  · exact ival (14789/12800 : ℝ) (29617/25600 : ℝ) (37947/12800 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov161 hρ hρr (by linarith) hc

theorem cov159 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29539/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14789/12800 : ℝ) with hb | hb
  · exact ival (29539/25600 : ℝ) (14789/12800 : ℝ) (75933/25600 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov160 hρ hρr (by linarith) hc

theorem cov158 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (295/256 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29539/25600 : ℝ) with hb | hb
  · exact ival (295/256 : ℝ) (29539/25600 : ℝ) (18993/6400 : ℝ) (37/32 : ℝ) (47/16 : ℝ) (14518203/100000000 : ℝ) (10775588503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg40.1 (by norm_num) (by norm_num)
  · exact cov159 hρ hρr (by linarith) hc

theorem cov157 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29461/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (295/256 : ℝ) with hb | hb
  · exact ival (29461/25600 : ℝ) (295/256 : ℝ) (76011/25600 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov158 hρ hρr (by linarith) hc

theorem cov156 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14711/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29461/25600 : ℝ) with hb | hb
  · exact ival (14711/12800 : ℝ) (29461/25600 : ℝ) (1521/512 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov157 hρ hρr (by linarith) hc

theorem cov155 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29383/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14711/12800 : ℝ) with hb | hb
  · exact ival (29383/25600 : ℝ) (14711/12800 : ℝ) (76089/25600 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov156 hρ hρr (by linarith) hc

theorem cov154 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58727/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29383/25600 : ℝ) with hb | hb
  · exact ival (58727/51200 : ℝ) (29383/25600 : ℝ) (152217/51200 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov155 hρ hρr (by linarith) hc

theorem cov153 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (917/800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58727/51200 : ℝ) with hb | hb
  · exact ival (917/800 : ℝ) (58727/51200 : ℝ) (2379/800 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov154 hρ hρr (by linarith) hc

theorem cov152 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58649/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (917/800 : ℝ) with hb | hb
  · exact ival (58649/51200 : ℝ) (917/800 : ℝ) (30459/10240 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov153 hρ hρr (by linarith) hc

theorem cov151 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5861/5120 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58649/51200 : ℝ) with hb | hb
  · exact ival (5861/5120 : ℝ) (58649/51200 : ℝ) (76167/25600 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov152 hρ hρr (by linarith) hc

theorem cov150 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58571/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5861/5120 : ℝ) with hb | hb
  · exact ival (58571/51200 : ℝ) (5861/5120 : ℝ) (152373/51200 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov151 hρ hρr (by linarith) hc

theorem cov149 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14633/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58571/51200 : ℝ) with hb | hb
  · exact ival (14633/12800 : ℝ) (58571/51200 : ℝ) (38103/12800 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov150 hρ hρr (by linarith) hc

theorem cov148 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58493/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14633/12800 : ℝ) with hb | hb
  · exact ival (58493/51200 : ℝ) (14633/12800 : ℝ) (152451/51200 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov149 hρ hρr (by linarith) hc

theorem cov147 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29227/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58493/51200 : ℝ) with hb | hb
  · exact ival (29227/25600 : ℝ) (58493/51200 : ℝ) (15249/5120 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov148 hρ hρr (by linarith) hc

theorem cov146 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11683/10240 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29227/25600 : ℝ) with hb | hb
  · exact ival (11683/10240 : ℝ) (29227/25600 : ℝ) (152529/51200 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov147 hρ hρr (by linarith) hc

theorem cov145 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7297/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11683/10240 : ℝ) with hb | hb
  · exact ival (7297/6400 : ℝ) (11683/10240 : ℝ) (19071/6400 : ℝ) (37/32 : ℝ) (3 : ℝ) (14518203/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg5.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov146 hρ hρr (by linarith) hc

theorem cov144 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58337/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7297/6400 : ℝ) with hb | hb
  · exact ival (58337/51200 : ℝ) (7297/6400 : ℝ) (152607/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov145 hρ hρr (by linarith) hc

theorem cov143 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29149/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58337/51200 : ℝ) with hb | hb
  · exact ival (29149/25600 : ℝ) (58337/51200 : ℝ) (76323/25600 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov144 hρ hρr (by linarith) hc

theorem cov142 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58259/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29149/25600 : ℝ) with hb | hb
  · exact ival (58259/51200 : ℝ) (29149/25600 : ℝ) (30537/10240 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov143 hρ hρr (by linarith) hc

theorem cov141 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2911/2560 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58259/51200 : ℝ) with hb | hb
  · exact ival (2911/2560 : ℝ) (58259/51200 : ℝ) (38181/12800 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov142 hρ hρr (by linarith) hc

theorem cov140 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58181/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2911/2560 : ℝ) with hb | hb
  · exact ival (58181/51200 : ℝ) (2911/2560 : ℝ) (152763/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov141 hρ hρr (by linarith) hc

theorem cov139 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29071/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58181/51200 : ℝ) with hb | hb
  · exact ival (29071/25600 : ℝ) (58181/51200 : ℝ) (76401/25600 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov140 hρ hρr (by linarith) hc

theorem cov138 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58103/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29071/25600 : ℝ) with hb | hb
  · exact ival (58103/51200 : ℝ) (29071/25600 : ℝ) (152841/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov139 hρ hρr (by linarith) hc

theorem cov137 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3629/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58103/51200 : ℝ) with hb | hb
  · exact ival (3629/3200 : ℝ) (58103/51200 : ℝ) (1911/640 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov138 hρ hρr (by linarith) hc

theorem cov136 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2321/2048 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3629/3200 : ℝ) with hb | hb
  · exact ival (2321/2048 : ℝ) (3629/3200 : ℝ) (152919/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov137 hρ hρr (by linarith) hc

theorem cov135 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28993/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2321/2048 : ℝ) with hb | hb
  · exact ival (28993/25600 : ℝ) (2321/2048 : ℝ) (76479/25600 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov136 hρ hρr (by linarith) hc

theorem cov134 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57947/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28993/25600 : ℝ) with hb | hb
  · exact ival (57947/51200 : ℝ) (28993/25600 : ℝ) (152997/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov135 hρ hρr (by linarith) hc

theorem cov133 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14477/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57947/51200 : ℝ) with hb | hb
  · exact ival (14477/12800 : ℝ) (57947/51200 : ℝ) (38259/12800 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov134 hρ hρr (by linarith) hc

theorem cov132 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57869/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14477/12800 : ℝ) with hb | hb
  · exact ival (57869/51200 : ℝ) (14477/12800 : ℝ) (6123/2048 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov133 hρ hρr (by linarith) hc

theorem cov131 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5783/5120 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57869/51200 : ℝ) with hb | hb
  · exact ival (5783/5120 : ℝ) (57869/51200 : ℝ) (76557/25600 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov132 hρ hρr (by linarith) hc

theorem cov130 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57791/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5783/5120 : ℝ) with hb | hb
  · exact ival (57791/51200 : ℝ) (5783/5120 : ℝ) (153153/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov131 hρ hρr (by linarith) hc

theorem cov129 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7219/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57791/51200 : ℝ) with hb | hb
  · exact ival (7219/6400 : ℝ) (57791/51200 : ℝ) (19149/6400 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov130 hρ hρr (by linarith) hc

theorem cov128 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57713/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7219/6400 : ℝ) with hb | hb
  · exact ival (57713/51200 : ℝ) (7219/6400 : ℝ) (153231/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov129 hρ hρr (by linarith) hc

theorem cov127 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28837/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57713/51200 : ℝ) with hb | hb
  · exact ival (28837/25600 : ℝ) (57713/51200 : ℝ) (15327/5120 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov128 hρ hρr (by linarith) hc

theorem cov126 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11527/10240 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28837/25600 : ℝ) with hb | hb
  · exact ival (11527/10240 : ℝ) (28837/25600 : ℝ) (153309/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov127 hρ hρr (by linarith) hc

theorem cov125 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14399/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11527/10240 : ℝ) with hb | hb
  · exact ival (14399/12800 : ℝ) (11527/10240 : ℝ) (38337/12800 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov126 hρ hρr (by linarith) hc

theorem cov124 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57557/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14399/12800 : ℝ) with hb | hb
  · exact ival (57557/51200 : ℝ) (14399/12800 : ℝ) (153387/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov125 hρ hρr (by linarith) hc

theorem cov123 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28759/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57557/51200 : ℝ) with hb | hb
  · exact ival (28759/25600 : ℝ) (57557/51200 : ℝ) (76713/25600 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov124 hρ hρr (by linarith) hc

theorem cov122 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57479/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28759/25600 : ℝ) with hb | hb
  · exact ival (57479/51200 : ℝ) (28759/25600 : ℝ) (30693/10240 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov123 hρ hρr (by linarith) hc

theorem cov121 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (359/320 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57479/51200 : ℝ) with hb | hb
  · exact ival (359/320 : ℝ) (57479/51200 : ℝ) (4797/1600 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov122 hρ hρr (by linarith) hc

theorem cov120 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57401/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (359/320 : ℝ) with hb | hb
  · exact ival (57401/51200 : ℝ) (359/320 : ℝ) (153543/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov121 hρ hρr (by linarith) hc

theorem cov119 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28681/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57401/51200 : ℝ) with hb | hb
  · exact ival (28681/25600 : ℝ) (57401/51200 : ℝ) (76791/25600 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov120 hρ hρr (by linarith) hc

theorem cov118 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57323/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28681/25600 : ℝ) with hb | hb
  · exact ival (57323/51200 : ℝ) (28681/25600 : ℝ) (153621/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov119 hρ hρr (by linarith) hc

theorem cov117 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14321/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57323/51200 : ℝ) with hb | hb
  · exact ival (14321/12800 : ℝ) (57323/51200 : ℝ) (7683/2560 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov118 hρ hρr (by linarith) hc

theorem cov116 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11449/10240 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14321/12800 : ℝ) with hb | hb
  · exact ival (11449/10240 : ℝ) (14321/12800 : ℝ) (153699/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov117 hρ hρr (by linarith) hc

theorem cov115 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28603/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11449/10240 : ℝ) with hb | hb
  · exact ival (28603/25600 : ℝ) (11449/10240 : ℝ) (76869/25600 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov116 hρ hρr (by linarith) hc

theorem cov114 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57167/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28603/25600 : ℝ) with hb | hb
  · exact ival (57167/51200 : ℝ) (28603/25600 : ℝ) (153777/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov115 hρ hρr (by linarith) hc

theorem cov113 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7141/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57167/51200 : ℝ) with hb | hb
  · exact ival (7141/6400 : ℝ) (57167/51200 : ℝ) (19227/6400 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov114 hρ hρr (by linarith) hc

theorem cov112 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57089/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7141/6400 : ℝ) with hb | hb
  · exact ival (57089/51200 : ℝ) (7141/6400 : ℝ) (30771/10240 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov113 hρ hρr (by linarith) hc

theorem cov111 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1141/1024 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57089/51200 : ℝ) with hb | hb
  · exact ival (1141/1024 : ℝ) (57089/51200 : ℝ) (76947/25600 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov112 hρ hρr (by linarith) hc

theorem cov110 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (57011/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1141/1024 : ℝ) with hb | hb
  · exact ival (57011/51200 : ℝ) (1141/1024 : ℝ) (153933/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov111 hρ hρr (by linarith) hc

theorem cov109 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14243/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (57011/51200 : ℝ) with hb | hb
  · exact ival (14243/12800 : ℝ) (57011/51200 : ℝ) (38493/12800 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov110 hρ hρr (by linarith) hc

theorem cov108 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (56933/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14243/12800 : ℝ) with hb | hb
  · exact ival (56933/51200 : ℝ) (14243/12800 : ℝ) (154011/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov109 hρ hρr (by linarith) hc

theorem cov107 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28447/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (56933/51200 : ℝ) with hb | hb
  · exact ival (28447/25600 : ℝ) (56933/51200 : ℝ) (3081/1024 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov108 hρ hρr (by linarith) hc

theorem cov106 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11371/10240 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28447/25600 : ℝ) with hb | hb
  · exact ival (11371/10240 : ℝ) (28447/25600 : ℝ) (154089/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov107 hρ hρr (by linarith) hc

theorem cov105 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3551/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11371/10240 : ℝ) with hb | hb
  · exact ival (3551/3200 : ℝ) (11371/10240 : ℝ) (9633/3200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov106 hρ hρr (by linarith) hc

theorem cov104 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (113593/102400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3551/3200 : ℝ) with hb | hb
  · exact ival (113593/102400 : ℝ) (3551/3200 : ℝ) (61659/20480 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov105 hρ hρr (by linarith) hc

theorem cov103 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (56777/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (113593/102400 : ℝ) with hb | hb
  · exact ival (56777/51200 : ℝ) (113593/102400 : ℝ) (154167/51200 : ℝ) (9/8 : ℝ) (3 : ℝ) (46009/390625 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg4.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov104 hρ hρr (by linarith) hc

theorem cov102 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22703/20480 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (56777/51200 : ℝ) with hb | hb
  · exact ival (22703/20480 : ℝ) (56777/51200 : ℝ) (308373/102400 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov103 hρ hρr (by linarith) hc

theorem cov101 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28369/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22703/20480 : ℝ) with hb | hb
  · exact ival (28369/25600 : ℝ) (22703/20480 : ℝ) (77103/25600 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov102 hρ hρr (by linarith) hc

theorem cov100 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (113437/102400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28369/25600 : ℝ) with hb | hb
  · exact ival (113437/102400 : ℝ) (28369/25600 : ℝ) (308451/102400 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov101 hρ hρr (by linarith) hc

theorem cov99 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (56699/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (113437/102400 : ℝ) with hb | hb
  · exact ival (56699/51200 : ℝ) (113437/102400 : ℝ) (30849/10240 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov100 hρ hρr (by linarith) hc

theorem cov98 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (113359/102400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (56699/51200 : ℝ) with hb | hb
  · exact ival (113359/102400 : ℝ) (56699/51200 : ℝ) (308529/102400 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov99 hρ hρr (by linarith) hc

theorem cov97 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2833/2560 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (113359/102400 : ℝ) with hb | hb
  · exact ival (2833/2560 : ℝ) (113359/102400 : ℝ) (38571/12800 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov98 hρ hρr (by linarith) hc

theorem cov96 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (113281/102400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2833/2560 : ℝ) with hb | hb
  · exact ival (113281/102400 : ℝ) (2833/2560 : ℝ) (308607/102400 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov97 hρ hρr (by linarith) hc

theorem cov95 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (56621/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (113281/102400 : ℝ) with hb | hb
  · exact ival (56621/51200 : ℝ) (113281/102400 : ℝ) (154323/51200 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov96 hρ hρr (by linarith) hc

theorem cov94 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28291/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (56621/51200 : ℝ) with hb | hb
  · exact ival (28291/25600 : ℝ) (56621/51200 : ℝ) (77181/25600 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov95 hρ hρr (by linarith) hc

theorem cov93 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (56543/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28291/25600 : ℝ) with hb | hb
  · exact ival (56543/51200 : ℝ) (28291/25600 : ℝ) (154401/51200 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov94 hρ hρr (by linarith) hc

theorem cov92 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (7063/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (56543/51200 : ℝ) with hb | hb
  · exact ival (7063/6400 : ℝ) (56543/51200 : ℝ) (3861/1280 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov93 hρ hρr (by linarith) hc

theorem cov91 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11293/10240 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (7063/6400 : ℝ) with hb | hb
  · exact ival (11293/10240 : ℝ) (7063/6400 : ℝ) (154479/51200 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov92 hρ hρr (by linarith) hc

theorem cov90 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28213/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11293/10240 : ℝ) with hb | hb
  · exact ival (28213/25600 : ℝ) (11293/10240 : ℝ) (77259/25600 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov91 hρ hρr (by linarith) hc

theorem cov89 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (56387/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28213/25600 : ℝ) with hb | hb
  · exact ival (56387/51200 : ℝ) (28213/25600 : ℝ) (154557/51200 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov90 hρ hρr (by linarith) hc

theorem cov88 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14087/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (56387/51200 : ℝ) with hb | hb
  · exact ival (14087/12800 : ℝ) (56387/51200 : ℝ) (38649/12800 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov89 hρ hρr (by linarith) hc

theorem cov87 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (56309/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14087/12800 : ℝ) with hb | hb
  · exact ival (56309/51200 : ℝ) (14087/12800 : ℝ) (30927/10240 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov88 hρ hρr (by linarith) hc

theorem cov86 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5627/5120 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (56309/51200 : ℝ) with hb | hb
  · exact ival (5627/5120 : ℝ) (56309/51200 : ℝ) (77337/25600 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov87 hρ hρr (by linarith) hc

theorem cov85 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (56231/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5627/5120 : ℝ) with hb | hb
  · exact ival (56231/51200 : ℝ) (5627/5120 : ℝ) (154713/51200 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov86 hρ hρr (by linarith) hc

theorem cov84 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (439/400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (56231/51200 : ℝ) with hb | hb
  · exact ival (439/400 : ℝ) (56231/51200 : ℝ) (1209/400 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov85 hρ hρr (by linarith) hc

theorem cov83 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (56153/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (439/400 : ℝ) with hb | hb
  · exact ival (56153/51200 : ℝ) (439/400 : ℝ) (154791/51200 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov84 hρ hρr (by linarith) hc

theorem cov82 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28057/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (56153/51200 : ℝ) with hb | hb
  · exact ival (28057/25600 : ℝ) (56153/51200 : ℝ) (15483/5120 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov83 hρ hρr (by linarith) hc

theorem cov81 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2243/2048 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28057/25600 : ℝ) with hb | hb
  · exact ival (2243/2048 : ℝ) (28057/25600 : ℝ) (154869/51200 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov82 hρ hρr (by linarith) hc

theorem cov80 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14009/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2243/2048 : ℝ) with hb | hb
  · exact ival (14009/12800 : ℝ) (2243/2048 : ℝ) (38727/12800 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov81 hρ hρr (by linarith) hc

theorem cov79 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55997/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14009/12800 : ℝ) with hb | hb
  · exact ival (55997/51200 : ℝ) (14009/12800 : ℝ) (154947/51200 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov80 hρ hρr (by linarith) hc

theorem cov78 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27979/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55997/51200 : ℝ) with hb | hb
  · exact ival (27979/25600 : ℝ) (55997/51200 : ℝ) (77493/25600 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov79 hρ hρr (by linarith) hc

theorem cov77 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55919/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27979/25600 : ℝ) with hb | hb
  · exact ival (55919/51200 : ℝ) (27979/25600 : ℝ) (6201/2048 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov78 hρ hρr (by linarith) hc

theorem cov76 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1397/1280 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55919/51200 : ℝ) with hb | hb
  · exact ival (1397/1280 : ℝ) (55919/51200 : ℝ) (19383/6400 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov77 hρ hρr (by linarith) hc

theorem cov75 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55841/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1397/1280 : ℝ) with hb | hb
  · exact ival (55841/51200 : ℝ) (1397/1280 : ℝ) (155103/51200 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov76 hρ hρr (by linarith) hc

theorem cov74 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27901/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55841/51200 : ℝ) with hb | hb
  · exact ival (27901/25600 : ℝ) (55841/51200 : ℝ) (77571/25600 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov75 hρ hρr (by linarith) hc

theorem cov73 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55763/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27901/25600 : ℝ) with hb | hb
  · exact ival (55763/51200 : ℝ) (27901/25600 : ℝ) (155181/51200 : ℝ) (35/32 : ℝ) (3 : ℝ) (8961217/100000000 : ℝ) (10986122603/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg41.1 (by norm_num) (by norm_num)
  · exact cov74 hρ hρr (by linarith) hc

theorem cov72 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (13931/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55763/51200 : ℝ) with hb | hb
  · exact ival (13931/12800 : ℝ) (55763/51200 : ℝ) (7761/2560 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov73 hρ hρr (by linarith) hc

theorem cov71 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11137/10240 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (13931/12800 : ℝ) with hb | hb
  · exact ival (11137/10240 : ℝ) (13931/12800 : ℝ) (155259/51200 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov72 hρ hρr (by linarith) hc

theorem cov70 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27823/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11137/10240 : ℝ) with hb | hb
  · exact ival (27823/25600 : ℝ) (11137/10240 : ℝ) (77649/25600 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov71 hρ hρr (by linarith) hc

theorem cov69 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55607/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27823/25600 : ℝ) with hb | hb
  · exact ival (55607/51200 : ℝ) (27823/25600 : ℝ) (155337/51200 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov70 hρ hρr (by linarith) hc

theorem cov68 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3473/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55607/51200 : ℝ) with hb | hb
  · exact ival (3473/3200 : ℝ) (55607/51200 : ℝ) (9711/3200 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov69 hρ hρr (by linarith) hc

theorem cov67 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55529/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3473/3200 : ℝ) with hb | hb
  · exact ival (55529/51200 : ℝ) (3473/3200 : ℝ) (31083/10240 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov68 hρ hρr (by linarith) hc

theorem cov66 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5549/5120 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55529/51200 : ℝ) with hb | hb
  · exact ival (5549/5120 : ℝ) (55529/51200 : ℝ) (77727/25600 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov67 hρ hρr (by linarith) hc

theorem cov65 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55451/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5549/5120 : ℝ) with hb | hb
  · exact ival (55451/51200 : ℝ) (5549/5120 : ℝ) (155493/51200 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov66 hρ hρr (by linarith) hc

theorem cov64 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (13853/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55451/51200 : ℝ) with hb | hb
  · exact ival (13853/12800 : ℝ) (55451/51200 : ℝ) (38883/12800 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov65 hρ hρr (by linarith) hc

theorem cov63 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55373/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (13853/12800 : ℝ) with hb | hb
  · exact ival (55373/51200 : ℝ) (13853/12800 : ℝ) (155571/51200 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov64 hρ hρr (by linarith) hc

theorem cov62 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27667/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55373/51200 : ℝ) with hb | hb
  · exact ival (27667/25600 : ℝ) (55373/51200 : ℝ) (15561/5120 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov63 hρ hρr (by linarith) hc

theorem cov61 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11059/10240 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27667/25600 : ℝ) with hb | hb
  · exact ival (11059/10240 : ℝ) (27667/25600 : ℝ) (155649/51200 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov62 hρ hρr (by linarith) hc

theorem cov60 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6907/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11059/10240 : ℝ) with hb | hb
  · exact ival (6907/6400 : ℝ) (11059/10240 : ℝ) (19461/6400 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov61 hρ hρr (by linarith) hc

theorem cov59 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55217/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6907/6400 : ℝ) with hb | hb
  · exact ival (55217/51200 : ℝ) (6907/6400 : ℝ) (155727/51200 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov60 hρ hρr (by linarith) hc

theorem cov58 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27589/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55217/51200 : ℝ) with hb | hb
  · exact ival (27589/25600 : ℝ) (55217/51200 : ℝ) (77883/25600 : ℝ) (35/32 : ℝ) (49/16 : ℝ) (8961217/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov59 hρ hρr (by linarith) hc

theorem cov57 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55139/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27589/25600 : ℝ) with hb | hb
  · exact ival (55139/51200 : ℝ) (27589/25600 : ℝ) (31161/10240 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov58 hρ hρr (by linarith) hc

theorem cov56 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (551/512 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55139/51200 : ℝ) with hb | hb
  · exact ival (551/512 : ℝ) (55139/51200 : ℝ) (38961/12800 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov57 hρ hρr (by linarith) hc

theorem cov55 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (55061/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (551/512 : ℝ) with hb | hb
  · exact ival (55061/51200 : ℝ) (551/512 : ℝ) (155883/51200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov56 hρ hρr (by linarith) hc

theorem cov54 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27511/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (55061/51200 : ℝ) with hb | hb
  · exact ival (27511/25600 : ℝ) (55061/51200 : ℝ) (77961/25600 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov55 hρ hρr (by linarith) hc

theorem cov53 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (54983/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27511/25600 : ℝ) with hb | hb
  · exact ival (54983/51200 : ℝ) (27511/25600 : ℝ) (155961/51200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov54 hρ hρr (by linarith) hc

theorem cov52 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1717/1600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (54983/51200 : ℝ) with hb | hb
  · exact ival (1717/1600 : ℝ) (54983/51200 : ℝ) (195/64 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov53 hρ hρr (by linarith) hc

theorem cov51 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10981/10240 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1717/1600 : ℝ) with hb | hb
  · exact ival (10981/10240 : ℝ) (1717/1600 : ℝ) (156039/51200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov52 hρ hρr (by linarith) hc

theorem cov50 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27433/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10981/10240 : ℝ) with hb | hb
  · exact ival (27433/25600 : ℝ) (10981/10240 : ℝ) (78039/25600 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov51 hρ hρr (by linarith) hc

theorem cov49 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (54827/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27433/25600 : ℝ) with hb | hb
  · exact ival (54827/51200 : ℝ) (27433/25600 : ℝ) (156117/51200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov50 hρ hρr (by linarith) hc

theorem cov48 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (13697/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (54827/51200 : ℝ) with hb | hb
  · exact ival (13697/12800 : ℝ) (54827/51200 : ℝ) (39039/12800 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov49 hρ hρr (by linarith) hc

theorem cov47 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (54749/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (13697/12800 : ℝ) with hb | hb
  · exact ival (54749/51200 : ℝ) (13697/12800 : ℝ) (31239/10240 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov48 hρ hρr (by linarith) hc

theorem cov46 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5471/5120 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (54749/51200 : ℝ) with hb | hb
  · exact ival (5471/5120 : ℝ) (54749/51200 : ℝ) (78117/25600 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov47 hρ hρr (by linarith) hc

theorem cov45 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (54671/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5471/5120 : ℝ) with hb | hb
  · exact ival (54671/51200 : ℝ) (5471/5120 : ℝ) (156273/51200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov46 hρ hρr (by linarith) hc

theorem cov44 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6829/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (54671/51200 : ℝ) with hb | hb
  · exact ival (6829/6400 : ℝ) (54671/51200 : ℝ) (19539/6400 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov45 hρ hρr (by linarith) hc

theorem cov43 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (54593/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6829/6400 : ℝ) with hb | hb
  · exact ival (54593/51200 : ℝ) (6829/6400 : ℝ) (156351/51200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov44 hρ hρr (by linarith) hc

theorem cov42 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27277/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (54593/51200 : ℝ) with hb | hb
  · exact ival (27277/25600 : ℝ) (54593/51200 : ℝ) (15639/5120 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov43 hρ hρr (by linarith) hc

theorem cov41 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (10903/10240 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27277/25600 : ℝ) with hb | hb
  · exact ival (10903/10240 : ℝ) (27277/25600 : ℝ) (156429/51200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov42 hρ hρr (by linarith) hc

theorem cov40 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (13619/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (10903/10240 : ℝ) with hb | hb
  · exact ival (13619/12800 : ℝ) (10903/10240 : ℝ) (39117/12800 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov41 hρ hρr (by linarith) hc

theorem cov39 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (54437/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (13619/12800 : ℝ) with hb | hb
  · exact ival (54437/51200 : ℝ) (13619/12800 : ℝ) (156507/51200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov40 hρ hρr (by linarith) hc

theorem cov38 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27199/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (54437/51200 : ℝ) with hb | hb
  · exact ival (27199/25600 : ℝ) (54437/51200 : ℝ) (78273/25600 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov39 hρ hρr (by linarith) hc

theorem cov37 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (54359/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27199/25600 : ℝ) with hb | hb
  · exact ival (54359/51200 : ℝ) (27199/25600 : ℝ) (31317/10240 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov38 hρ hρr (by linarith) hc

theorem cov36 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (679/640 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (54359/51200 : ℝ) with hb | hb
  · exact ival (679/640 : ℝ) (54359/51200 : ℝ) (9789/3200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov37 hρ hρr (by linarith) hc

theorem cov35 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (54281/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (679/640 : ℝ) with hb | hb
  · exact ival (54281/51200 : ℝ) (679/640 : ℝ) (156663/51200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov36 hρ hρr (by linarith) hc

theorem cov34 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27121/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (54281/51200 : ℝ) with hb | hb
  · exact ival (27121/25600 : ℝ) (54281/51200 : ℝ) (78351/25600 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov35 hρ hρr (by linarith) hc

theorem cov33 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (54203/51200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27121/25600 : ℝ) with hb | hb
  · exact ival (54203/51200 : ℝ) (27121/25600 : ℝ) (156741/51200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov34 hρ hρr (by linarith) hc

theorem cov32 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (13541/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (54203/51200 : ℝ) with hb | hb
  · exact ival (13541/12800 : ℝ) (54203/51200 : ℝ) (7839/2560 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov33 hρ hρr (by linarith) hc

theorem cov31 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2165/2048 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (13541/12800 : ℝ) with hb | hb
  · exact ival (2165/2048 : ℝ) (13541/12800 : ℝ) (156819/51200 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov32 hρ hρr (by linarith) hc

theorem cov30 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (27043/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2165/2048 : ℝ) with hb | hb
  · exact ival (27043/25600 : ℝ) (2165/2048 : ℝ) (78429/25600 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov31 hρ hρr (by linarith) hc

theorem cov29 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6751/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (27043/25600 : ℝ) with hb | hb
  · exact ival (6751/6400 : ℝ) (27043/25600 : ℝ) (19617/6400 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov30 hρ hρr (by linarith) hc

theorem cov28 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5393/5120 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6751/6400 : ℝ) with hb | hb
  · exact ival (5393/5120 : ℝ) (6751/6400 : ℝ) (78507/25600 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov29 hρ hρr (by linarith) hc

theorem cov27 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (13463/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5393/5120 : ℝ) with hb | hb
  · exact ival (13463/12800 : ℝ) (5393/5120 : ℝ) (39273/12800 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov28 hρ hρr (by linarith) hc

theorem cov26 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (26887/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (13463/12800 : ℝ) with hb | hb
  · exact ival (26887/25600 : ℝ) (13463/12800 : ℝ) (15717/5120 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov27 hρ hρr (by linarith) hc

theorem cov25 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (839/800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (26887/25600 : ℝ) with hb | hb
  · exact ival (839/800 : ℝ) (26887/25600 : ℝ) (2457/800 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov26 hρ hρr (by linarith) hc

theorem cov24 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (26809/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (839/800 : ℝ) with hb | hb
  · exact ival (26809/25600 : ℝ) (839/800 : ℝ) (78663/25600 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov25 hρ hρr (by linarith) hc

theorem cov23 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2677/2560 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (26809/25600 : ℝ) with hb | hb
  · exact ival (2677/2560 : ℝ) (26809/25600 : ℝ) (39351/12800 : ℝ) (17/16 : ℝ) (49/16 : ℝ) (6062463/100000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov24 hρ hρr (by linarith) hc

theorem cov22 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (26731/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2677/2560 : ℝ) with hb | hb
  · exact ival (26731/25600 : ℝ) (2677/2560 : ℝ) (78741/25600 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov23 hρ hρr (by linarith) hc

theorem cov21 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6673/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (26731/25600 : ℝ) with hb | hb
  · exact ival (6673/6400 : ℝ) (26731/25600 : ℝ) (3939/1280 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov22 hρ hρr (by linarith) hc

theorem cov20 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (26653/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6673/6400 : ℝ) with hb | hb
  · exact ival (26653/25600 : ℝ) (6673/6400 : ℝ) (78819/25600 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov21 hρ hρr (by linarith) hc

theorem cov19 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (13307/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (26653/25600 : ℝ) with hb | hb
  · exact ival (13307/12800 : ℝ) (26653/25600 : ℝ) (39429/12800 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov20 hρ hρr (by linarith) hc

theorem cov18 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1063/1024 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (13307/12800 : ℝ) with hb | hb
  · exact ival (1063/1024 : ℝ) (13307/12800 : ℝ) (78897/25600 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov19 hρ hρr (by linarith) hc

theorem cov17 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3317/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1063/1024 : ℝ) with hb | hb
  · exact ival (3317/3200 : ℝ) (1063/1024 : ℝ) (9867/3200 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov18 hρ hρr (by linarith) hc

theorem cov16 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (26497/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3317/3200 : ℝ) with hb | hb
  · exact ival (26497/25600 : ℝ) (3317/3200 : ℝ) (3159/1024 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov17 hρ hρr (by linarith) hc

theorem cov15 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (13229/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (26497/25600 : ℝ) with hb | hb
  · exact ival (13229/12800 : ℝ) (26497/25600 : ℝ) (39507/12800 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov16 hρ hρr (by linarith) hc

theorem cov14 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (26419/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (13229/12800 : ℝ) with hb | hb
  · exact ival (26419/25600 : ℝ) (13229/12800 : ℝ) (79053/25600 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov15 hρ hρr (by linarith) hc

theorem cov13 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1319/1280 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (26419/25600 : ℝ) with hb | hb
  · exact ival (1319/1280 : ℝ) (26419/25600 : ℝ) (19773/6400 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov14 hρ hρr (by linarith) hc

theorem cov12 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (26341/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1319/1280 : ℝ) with hb | hb
  · exact ival (26341/25600 : ℝ) (1319/1280 : ℝ) (79131/25600 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov13 hρ hρr (by linarith) hc

theorem cov11 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (13151/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (26341/25600 : ℝ) with hb | hb
  · exact ival (13151/12800 : ℝ) (26341/25600 : ℝ) (7917/2560 : ℝ) (33/32 : ℝ) (49/16 : ℝ) (1538583/50000000 : ℝ) (11192315503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg42.1 (by norm_num) (by norm_num)
  · exact cov12 hρ hρr (by linarith) hc

theorem cov10 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (26263/25600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (13151/12800 : ℝ) with hb | hb
  · exact ival (26263/25600 : ℝ) (13151/12800 : ℝ) (79209/25600 : ℝ) (33/32 : ℝ) (25/8 : ℝ) (1538583/50000000 : ℝ) (11394342503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg43.1 (by norm_num) (by norm_num)
  · exact cov11 hρ hρr (by linarith) hc

theorem cov9 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1639/1600 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (26263/25600 : ℝ) with hb | hb
  · exact ival (1639/1600 : ℝ) (26263/25600 : ℝ) (4953/1600 : ℝ) (33/32 : ℝ) (25/8 : ℝ) (1538583/50000000 : ℝ) (11394342503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg43.1 (by norm_num) (by norm_num)
  · exact cov10 hρ hρr (by linarith) hc

theorem cov8 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (5237/5120 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1639/1600 : ℝ) with hb | hb
  · exact ival (5237/5120 : ℝ) (1639/1600 : ℝ) (79287/25600 : ℝ) (33/32 : ℝ) (25/8 : ℝ) (1538583/50000000 : ℝ) (11394342503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg43.1 (by norm_num) (by norm_num)
  · exact cov9 hρ hρr (by linarith) hc

theorem cov7 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (13073/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (5237/5120 : ℝ) with hb | hb
  · exact ival (13073/12800 : ℝ) (5237/5120 : ℝ) (39663/12800 : ℝ) (33/32 : ℝ) (25/8 : ℝ) (1538583/50000000 : ℝ) (11394342503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg43.1 (by norm_num) (by norm_num)
  · exact cov8 hρ hρr (by linarith) hc

theorem cov6 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6517/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (13073/12800 : ℝ) with hb | hb
  · exact ival (6517/6400 : ℝ) (13073/12800 : ℝ) (19851/6400 : ℝ) (33/32 : ℝ) (25/8 : ℝ) (1538583/50000000 : ℝ) (11394342503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg43.1 (by norm_num) (by norm_num)
  · exact cov7 hρ hρr (by linarith) hc

theorem cov5 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2599/2560 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6517/6400 : ℝ) with hb | hb
  · exact ival (2599/2560 : ℝ) (6517/6400 : ℝ) (39741/12800 : ℝ) (33/32 : ℝ) (25/8 : ℝ) (1538583/50000000 : ℝ) (11394342503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg43.1 (by norm_num) (by norm_num)
  · exact cov6 hρ hρr (by linarith) hc

theorem cov4 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (3239/3200 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2599/2560 : ℝ) with hb | hb
  · exact ival (3239/3200 : ℝ) (2599/2560 : ℝ) (1989/640 : ℝ) (1 : ℝ) (25/8 : ℝ) (0 : ℝ) (11394342503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg43.1 (by norm_num) (by norm_num)
  · exact cov5 hρ hρr (by linarith) hc

theorem cov3 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12917/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (3239/3200 : ℝ) with hb | hb
  · exact ival (12917/12800 : ℝ) (3239/3200 : ℝ) (39819/12800 : ℝ) (1 : ℝ) (25/8 : ℝ) (0 : ℝ) (11394342503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg43.1 (by norm_num) (by norm_num)
  · exact cov4 hρ hρr (by linarith) hc

theorem cov2 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (6439/6400 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12917/12800 : ℝ) with hb | hb
  · exact ival (6439/6400 : ℝ) (12917/12800 : ℝ) (19929/6400 : ℝ) (1 : ℝ) (25/8 : ℝ) (0 : ℝ) (11394342503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg43.1 (by norm_num) (by norm_num)
  · exact cov3 hρ hρr (by linarith) hc

theorem cov1 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (12839/12800 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (6439/6400 : ℝ) with hb | hb
  · exact ival (12839/12800 : ℝ) (6439/6400 : ℝ) (39897/12800 : ℝ) (1 : ℝ) (25/8 : ℝ) (0 : ℝ) (11394342503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg43.1 (by norm_num) (by norm_num)
  · exact cov2 hρ hρr (by linarith) hc

theorem cov0 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1 : ℝ) ≤ ρ) (hc : ρ ≤ (103/25 : ℝ)) :
    (103/25 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (12839/12800 : ℝ) with hb | hb
  · exact ival (1 : ℝ) (12839/12800 : ℝ) (78/25 : ℝ) (1 : ℝ) (25/8 : ℝ) (0 : ℝ) (11394342503/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg43.1 (by norm_num) (by norm_num)
  · exact cov1 hρ hρr (by linarith) hc

theorem logρ0 : (194979241/2000000000 : ℝ) ≤ Real.log (689/625 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (64/689 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (64/689 : ℝ)) = - Real.log (689/625 : ℝ) := by
    rw [show (1 : ℝ) - (64/689 : ℝ) = ((689/625 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  linarith [h2.1, h2.2]

theorem logg0 : Real.log (15109/5512 : ℝ) ≤ (2520907649/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (4085/15109 : ℝ)) (by norm_num [abs_of_pos]) 16
  have h1 : Real.log (1 - (4085/15109 : ℝ)) = - Real.log (15109/11024 : ℝ) := by
    rw [show (1 : ℝ) - (4085/15109 : ℝ) = ((15109/11024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have u2 := Real.log_two_lt_d9
  have e : Real.log (15109/5512 : ℝ) = Real.log 2 + Real.log (15109/11024 : ℝ) := by
    rw [show (15109/5512 : ℝ) = (2:ℝ) * (15109/11024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [e]; linarith [h2.1, h2.2]

end L41

open L41

theorem solution :
    (∀ ρ r : ℝ, 1 < ρ → ρ < r →
      (4.12 : ℝ) ≤ ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) ∧
    ((1 : ℝ) < 1.1024 ∧ (1.1024 : ℝ) < 3.0218 ∧
      (1.1024 : ℝ) + (1 + Real.log (3.0218 / 1.1024)) / ((1 + Real.log 1.1024) / 1.1024 - 1 / 3.0218)
        ≤ 4.12424) := by
  refine ⟨fun ρ r hρ hρr => ?_, by norm_num, by norm_num, ?_⟩
  · have e : (4.12 : ℝ) = 103 / 25 := by norm_num
    rw [e]
    rcases le_or_gt ρ (103 / 25) with hc | hc
    · exact cov0 hρ hρr (le_of_lt hρ) hc
    · have hA := den_pos hρ hρr
      have hl : 0 < Real.log (r / ρ) := Real.log_pos ((one_lt_div (by linarith)).2 hρr)
      have : 0 < (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := div_pos (by linarith) hA
      linarith
  · have hL := logρ0
    have hU := logg0
    rw [show (3.0218 : ℝ) / 1.1024 = (15109/5512 : ℝ) by norm_num]
    rw [show (1.1024 : ℝ) = (689/625 : ℝ) by norm_num]
    rw [show (3.0218 : ℝ) = (15109/5000 : ℝ) by norm_num]
    have hden : (0 : ℝ) < (1 + Real.log (689/625 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ) := by
      have : (1 + (194979241/2000000000 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ) ≤ (1 + Real.log (689/625 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ) := by
        have := div_le_div_of_nonneg_right (show 1 + (194979241/2000000000 : ℝ) ≤ 1 + Real.log (689/625 : ℝ) by linarith) (show (0:ℝ) ≤ (689/625 : ℝ) by norm_num)
        linarith
      have h0 : (0 : ℝ) < (1 + (194979241/2000000000 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ) := by norm_num
      linarith
    have hnum : 0 ≤ 1 + Real.log (15109/5512 : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (15109/5512 : ℝ) by norm_num); linarith
    have step : (1 + Real.log (15109/5512 : ℝ)) / ((1 + Real.log (689/625 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ)) ≤
        (1 + (2520907649/2500000000 : ℝ)) / ((1 + (194979241/2000000000 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ)) := by
      apply div_le_div₀ (by norm_num) (by linarith) (by norm_num)
      have := div_le_div_of_nonneg_right (show 1 + (194979241/2000000000 : ℝ) ≤ 1 + Real.log (689/625 : ℝ) by linarith) (show (0:ℝ) ≤ (689/625 : ℝ) by norm_num)
      linarith
    have fin : (689/625 : ℝ) + (1 + (2520907649/2500000000 : ℝ)) / ((1 + (194979241/2000000000 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ)) ≤ (4.12424 : ℝ) := by norm_num
    linarith
