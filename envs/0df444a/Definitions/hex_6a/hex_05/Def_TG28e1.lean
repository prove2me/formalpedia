-- Prove2me | Definitions.hex_6a.hex_05.Def_TG28e1
-- name    : TG28e1
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T07:04:46.265875+00:00
-- url     : https://prove2.me/theorems/6a05f9dc-a5b5-5c26-9df6-2a20e86675ae
-- title:
--   Type I port chunk TG28e1
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG28e1
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_b7.hex_9d.Def_TG28d
import Definitions.hex_a5.hex_84.Def_TG28d2
import Mathlib
set_option maxHeartbeats 2000000
open MeasureTheory
open scoped BigOperators Classical
open Real

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem b441_ta {S U c₁ : ℝ} (hS : 2449 ≤ S) (hlogS : Real.log S ≤ 0.0149 * S) (hU0 : 0 < U)
    (hU1 : 0.1924 * S ^ 3 ≤ U) (hU2 : U ≤ 0.0786 * S ^ 4) (hc1 : 1 ≤ c₁)
    (hc1' : c₁ ≤ 1.0000001) :
    2 * √(c₀ * c₁) / π * U * Real.log (rexp 1 * S ^ 6 / U) ≤ 0.01297 * S ^ 5 := by
  have hS0' : 0 < S := by linarith
  have hsq1 : √(c₀ * c₁) ≤ 5.657 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have hc0v : c₀ = 32 := rfl
    nlinarith
  have hpi := Real.pi_gt_d4
  have hA : 2 * √(c₀ * c₁) / π ≤ 3.6015 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hA0 : 0 ≤ 2 * √(c₀ * c₁) / π := by positivity
  have he' := Real.exp_one_gt_d9
  have hl : Real.log (rexp 1 * S ^ 6 / U) ≤ 2.66 + 0.0447 * S := by
    have h1 : rexp 1 * S ^ 6 / U ≤ 14.13 * S ^ 3 := by
      rw [div_le_iff₀ hU0]
      have h14 : rexp 1 * S ^ 6 ≤ 14.13 * S ^ 3 * (0.1924 * S ^ 3) := by
        rw [show S ^ 6 = S ^ 3 * S ^ 3 by ring]
        have hc : rexp 1 ≤ 14.13 * 0.1924 := by
          have := Real.exp_one_lt_d9; linarith
        calc rexp 1 * (S ^ 3 * S ^ 3) ≤ (14.13 * 0.1924) * (S ^ 3 * S ^ 3) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
          _ = 14.13 * S ^ 3 * (0.1924 * S ^ 3) := by ring
      have hgc : 14.13 * S ^ 3 * (0.1924 * S ^ 3) ≤ 14.13 * S ^ 3 * U := by gcongr
      exact le_trans h14 hgc
    have h2 : Real.log (14.13 * S ^ 3) ≤ 2.66 + 0.0447 * S := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := log_le_tangent16 (show (0 : ℝ) < 14.13 by norm_num)
      push_cast; nlinarith
    exact (Real.log_le_log (by positivity) h1).trans h2
  have hl0 : 0 ≤ Real.log (rexp 1 * S ^ 6 / U) := Real.log_nonneg (by
    rw [le_div_iff₀ hU0]
    have h1 : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : S ^ 6 ≤ rexp 1 * S ^ 6 := le_mul_of_one_le_left (by positivity) (by linarith)
    have h3 : 0 ≤ S ^ 4 := by positivity
    linarith)
  calc 2 * √(c₀ * c₁) / π * U * Real.log (rexp 1 * S ^ 6 / U)
      ≤ 3.6015 * (0.0786 * S ^ 4) * (2.66 + 0.0447 * S) := by gcongr
    _ ≤ 0.01297 * S ^ 5 := by nlinarith [pow_pos hS0' 4]

theorem b441_tb {S U c₁ : ℝ} {q : ℕ} (hS : 2449 ≤ S) (hU0 : 0 < U) (hU2 : U ≤ 0.0786 * S ^ 4)
    (hq1 : (1 : ℝ) ≤ q) (hqT : (q : ℝ) ≤ S ^ 2 / 6) (hc2a : 0.6664 ≤ c₂) :
    3 * c₁ / 2 * (S ^ 6 / q) * logPlus (U / (c₂ * S ^ 6 / q)) * Real.log (q / c₂) = 0 := by
  have hS0' : 0 < S := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq1)
  have hc2pos : 0 < c₂ := by
    unfold c₂; positivity
  have hc2S : 0 < c₂ * S ^ 6 := mul_pos hc2pos (pow_pos hS0' 6)
  have hc2Sq : 0 < c₂ * S ^ 6 / q := div_pos hc2S hq0
  have hy0 : 0 ≤ U / (c₂ * S ^ 6 / q) := le_of_lt (div_pos hU0 hc2Sq)
  rw [logPlus_eq_zero hy0 (by
    rw [div_le_one hc2Sq, le_div_iff₀ hq0]
    have hmain : 0.0786 * S ^ 4 * (S ^ 2 / 6) ≤ c₂ * S ^ 6 := by
      rw [show S ^ 6 = S ^ 4 * S ^ 2 by ring]
      have hc : (0.0786 / 6 : ℝ) ≤ c₂ := by nlinarith [hc2a]
      calc 0.0786 * S ^ 4 * (S ^ 2 / 6) = (0.0786 / 6) * (S ^ 4 * S ^ 2) := by ring_nf
        _ ≤ c₂ * (S ^ 4 * S ^ 2) := mul_le_mul_of_nonneg_right hc (by positivity)
    have hUq : U * q ≤ 0.0786 * S ^ 4 * (S ^ 2 / 6) :=
      mul_le_mul hU2 hqT (by positivity) (by linarith)
    exact le_trans hUq hmain)]
  ring

theorem b441_tc {S U c₁ : ℝ} {q : ℕ} (hS : 2449 ≤ S) (hlogS : Real.log S ≤ 0.0149 * S)
    (hU0 : 0 < U) (hU2 : U ≤ 0.0786 * S ^ 4) (hq1 : (1 : ℝ) ≤ q) (hqT : (q : ℝ) ≤ S ^ 2 / 6)
    (hη : eta2'L1 ≤ 5.5452) (hη0 : 0 < eta2'L1) (hc1 : 1 ≤ c₁) (hc1' : c₁ ≤ 1.0000001)
    (hlogT' : Real.log (S ^ 2) ≤ 0.0298 * S) (hc2a : 0.6664 ≤ c₂) (hc2b : c₂ ≤ 0.6665) :
    (2 * eta2'L1 / π * max 1 (Real.log (c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * S ^ 6))) *
      Real.log (S ^ 6) + 2 * √(c₀ * c₁) / π * (√3 + 1 / 2 * logPlus (U / (q / 2))) *
        Real.log (q / c₂)) * q ≤ 0.00004 * S ^ 5 := by
  have hS0' : 0 < S := by linarith
  have hsq1 : √(c₀ * c₁) ≤ 5.657 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have hc0v : c₀ = 32 := rfl
    nlinarith
  have hpi := Real.pi_gt_d4
  have hA : 2 * √(c₀ * c₁) / π ≤ 3.6015 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hA0 : 0 ≤ 2 * √(c₀ * c₁) / π := by positivity
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq1)
  have hmax : max 1 (Real.log (c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * S ^ 6))) = 1 := by
    refine max_eq_left ?_
    have harg : c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * S ^ 6) ≤ 2 := by
      have hden : 0 < 4 * π * eta2'L1 * S ^ 6 := by
        have hπ : 0 < π := Real.pi_pos
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hη : 0 < eta2'L1 := by unfold eta2'L1; positivity
        positivity
      rw [div_le_iff₀ hden]
      have he3 : rexp 3 ≤ 20.1 := by
        calc rexp 3 = rexp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
          _ ≤ 20.1 := by norm_num
      have hq2 : (q : ℝ) ^ 2 ≤ S ^ 4 := by nlinarith
      have htop : c₀ * rexp 3 * q ^ 2 ≤ 32 * 20.1 * S ^ 4 := by
        have : c₀ ≤ 32 := by norm_num [c₀]
        gcongr
      have hbot : 2 * (4 * π * eta2'L1 * S ^ 6) ≥ 2 * (4 * 3.1415 * 5.5 * S ^ 6) := by
        have : (5.5 : ℝ) ≤ eta2'L1 := by unfold eta2'L1; have := Real.log_two_gt_d9; linarith
        gcongr
      have hS46 : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have : 32 * 20.1 * S ^ 4 ≤ 2 * (4 * 3.1415 * 5.5 * S ^ 6) := by
        rw [show S ^ 6 = S ^ 4 * S ^ 2 by ring]
        have hcoef : 32 * 20.1 ≤ 2 * (4 * 3.1415 * 5.5) * S ^ 2 := by
          have hS2 : 2449 ^ 2 ≤ S ^ 2 := by nlinarith [sq_nonneg (S - 2449)]
          nlinarith
        have hS4 : 0 ≤ S ^ 4 := by positivity
        calc 32 * 20.1 * S ^ 4 ≤ (2 * (4 * 3.1415 * 5.5) * S ^ 2) * S ^ 4 := mul_le_mul_of_nonneg_right hcoef hS4
          _ = 2 * (4 * 3.1415 * 5.5 * (S ^ 4 * S ^ 2)) := by ring
      nlinarith
    have hargpos : 0 < c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * S ^ 6) := by
      have hc0 : (0 : ℝ) < c₀ := by norm_num [c₀]
      have he3p : 0 < rexp 3 := Real.exp_pos 3
      have hq2 : 0 < (q : ℝ) ^ 2 := pow_pos hq0 2
      have hden : 0 < 4 * π * eta2'L1 * S ^ 6 := by
        have hπ : 0 < π := Real.pi_pos
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hη : 0 < eta2'L1 := by unfold eta2'L1; positivity
        positivity
      exact div_pos (mul_pos (mul_pos hc0 he3p) hq2) hden
    have := Real.log_le_sub_one_of_pos hargpos
    linarith
  rw [hmax]
  have hlx : Real.log (S ^ 6) ≤ 0.0894 * S := by rw [Real.log_pow]; push_cast; linarith
  have hq02 : 0 < (q : ℝ) / 2 := div_pos hq0 (by norm_num)
  have hlp : logPlus (U / (q / 2)) ≤ 0.0596 * S := by
    unfold logPlus
    refine max_le ?_ (by positivity)
    have h1 : U / (q / 2) ≤ S ^ 4 := by
      rw [div_le_iff₀ hq02]
      have hq2 : (q : ℝ) / 2 ≥ 0.0786 := by nlinarith
      have : 0.0786 * S ^ 4 ≤ S ^ 4 * (q / 2) := by
        have : 0 ≤ S ^ 4 := by positivity
        nlinarith [hq2]
      exact le_trans hU2 this
    calc Real.log (U / (q / 2)) ≤ Real.log (S ^ 4) := Real.log_le_log (div_pos hU0 hq02) h1
      _ ≤ 0.0596 * S := by rw [Real.log_pow]; push_cast; linarith
  have hlq : Real.log (q / c₂) ≤ 0.0298 * S := by
    have h1 : (q : ℝ) / c₂ ≤ S ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact (Real.log_le_log (by positivity) h1).trans hlogT'
  have hlq0 : 0 ≤ Real.log (q / c₂) := Real.log_nonneg (by
    rw [le_div_iff₀ (by linarith)]; linarith)
  have hη' : 2 * eta2'L1 / π ≤ 3.5304 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hs3 : √3 ≤ 1.7321 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc (2 * eta2'L1 / π * 1 * Real.log (S ^ 6) + 2 * √(c₀ * c₁) / π *
        (√3 + 1 / 2 * logPlus (U / (q / 2))) * Real.log (q / c₂)) * q
      ≤ (3.5304 * 1 * (0.0894 * S) + 3.6015 * (1.7321 + 1 / 2 * (0.0596 * S)) * (0.0298 * S)) *
          (S ^ 2 / 6) := by
        have : 0 ≤ Real.log (S ^ 6) := Real.log_nonneg (one_le_pow₀ (by linarith))
        have : 0 ≤ logPlus (U / (q / 2)) := logPlus_nonneg _
        gcongr
    _ ≤ 0.00004 * S ^ 5 := by
      have hS35 : S ^ 3 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hS45 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [hS35, hS45]

theorem b441_td {S c₁ : ℝ} (hS : 2449 ≤ S) (hlogS : Real.log S ≤ 0.0149 * S) (hc1 : 1 ≤ c₁)
    (hc1' : c₁ ≤ 1.0000001) (hc2a : 0.6664 ≤ c₂) (hc2b : c₂ ≤ 0.6665) :
    3 * c₁ / 2 * √(2 * S ^ 6 / c₂) * Real.log (2 * S ^ 6 / c₂) ≤ 0.0001 * S ^ 5 := by
  have hS0' : 0 < S := by linarith
  have he' := Real.exp_one_gt_d9
  have h1 : √(2 * S ^ 6 / c₂) ≤ 1.7325 * S ^ 3 := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by linarith)]
    rw [show S ^ 6 = S ^ 3 * S ^ 3 by ring]
    have hc : 2 ≤ c₂ * 1.7325 ^ 2 := by
      have : (3.0 : ℝ) ≤ (1.7325 : ℝ) ^ 2 := by norm_num
      nlinarith [hc2a]
    nlinarith [pow_pos hS0' 3]
  have h2 : Real.log (2 * S ^ 6 / c₂) ≤ 1.11 + 0.0894 * S := by
    have : 2 * S ^ 6 / c₂ ≤ 3.0013 * S ^ 6 := by
      rw [div_le_iff₀ (by linarith)]
      have hc : (2 : ℝ) ≤ 3.0013 * c₂ := by nlinarith
      have hS6 : 0 ≤ S ^ 6 := by positivity
      calc 2 * S ^ 6 ≤ (3.0013 * c₂) * S ^ 6 := mul_le_mul_of_nonneg_right hc hS6
        _ = 3.0013 * S ^ 6 * c₂ := by ring
    refine (Real.log_le_log (by positivity) this).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := log_le_div_exp (show (0 : ℝ) < 3.0013 by norm_num)
    have : 3.0013 / rexp 1 ≤ 3.0013 / 2.7182818283 := div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) he'.le
    push_cast; nlinarith
  have h0 : 0 ≤ Real.log (2 * S ^ 6 / c₂) := Real.log_nonneg (by
    rw [le_div_iff₀ (by linarith)]
    have hS6 : 1 ≤ S ^ 6 := one_le_pow₀ (by linarith)
    have : c₂ ≤ 2 * S ^ 6 := by nlinarith
    simpa using this)
  calc 3 * c₁ / 2 * √(2 * S ^ 6 / c₂) * Real.log (2 * S ^ 6 / c₂)
      ≤ 3 * 1.0000001 / 2 * (1.7325 * S ^ 3) * (1.11 + 0.0894 * S) := by gcongr
    _ ≤ 0.0001 * S ^ 5 := by
      rw [show 3 * 1.0000001 / 2 * (1.7325 * S ^ 3) * (1.11 + 0.0894 * S)
          = S ^ 3 * ((3 * 1.0000001 / 2 * 1.7325) * 1.11 + (3 * 1.0000001 / 2 * 1.7325) * 0.0894 * S) by ring]
      rw [show 0.0001 * S ^ 5 = 0.0001 * S ^ 3 * S ^ 2 by ring]
      have hS2 : 2449 ^ 2 ≤ S ^ 2 := by nlinarith [sq_nonneg (S - 2449)]
      have hS2b : 2449 * S ≤ S ^ 2 := by nlinarith [hS]
      have hcoef : (3 * 1.0000001 / 2 * 1.7325) * 1.11 + (3 * 1.0000001 / 2 * 1.7325) * 0.0894 * S ≤ 0.0001 * S ^ 2 := by
        nlinarith [hS2, hS2b]
      calc S ^ 3 * ((3 * 1.0000001 / 2 * 1.7325) * 1.11 + (3 * 1.0000001 / 2 * 1.7325) * 0.0894 * S)
          ≤ S ^ 3 * (0.0001 * S ^ 2) := mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = 0.0001 * S ^ 3 * S ^ 2 := by ring

theorem b441_te {S : ℝ} (hS : 2449 ≤ S) (hlogS : Real.log S ≤ 0.0149 * S) (hc2a : 0.6664 ≤ c₂)
    (hc2b : c₂ ≤ 0.6665) :
    20 * c₀ * c₂ ^ (3 / 2 : ℝ) / (3 * π ^ 2) * √(2 * S ^ 6) *
      Real.log (2 * rexp 1 * S ^ 6 / c₂) ≤ 0.00062 * S ^ 5 := by
  have hS0' : 0 < S := by linarith
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hpi := Real.pi_gt_d4
  have hc32 : c₂ ^ (3 / 2 : ℝ) ≤ 0.5444 := by
    have hc0 : 0 ≤ c₂ := by linarith
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hc0 (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have : √c₂ ≤ 0.8164 := by rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    nlinarith [Real.sqrt_nonneg c₂]
  have h1 : 20 * c₀ * c₂ ^ (3 / 2 : ℝ) / (3 * π ^ 2) ≤ 11.8 := by
    rw [div_le_iff₀ (by positivity)]
    have : c₀ = 32 := rfl
    rw [this]
    have : (0 : ℝ) ≤ c₂ ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  have h2 : √(2 * S ^ 6) ≤ 1.4143 * S ^ 3 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 2 * S ^ 6 ≤ (1.4143 * S ^ 3) ^ 2 := by
      rw [show S ^ 6 = S ^ 3 * S ^ 3 by ring]
      have : (2 : ℝ) ≤ 1.4143 ^ 2 := by norm_num
      nlinarith [pow_pos hS0' 3]
    exact this
  have h3 : Real.log (2 * rexp 1 * S ^ 6 / c₂) ≤ 2.1 + 0.0894 * S := by
    have : 2 * rexp 1 * S ^ 6 / c₂ ≤ 8.16 * S ^ 6 := by
      rw [div_le_iff₀ (by linarith)]
      have hc : 2 * rexp 1 ≤ 8.16 * c₂ := by nlinarith [Real.exp_one_lt_d9]
      have hS6 : 0 ≤ S ^ 6 := by positivity
      calc (2 * rexp 1) * S ^ 6 ≤ (8.16 * c₂) * S ^ 6 := mul_le_mul_of_nonneg_right hc hS6
        _ = 8.16 * S ^ 6 * c₂ := by ring
    refine (Real.log_le_log (by positivity) this).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h8 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8.16 / 8 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow] at h8
    have := Real.log_two_lt_d9
    push_cast at h8; push_cast; nlinarith
  have h0 : 0 ≤ Real.log (2 * rexp 1 * S ^ 6 / c₂) := Real.log_nonneg (by
    rw [le_div_iff₀ (by linarith)]
    have hS6 : 1 ≤ S ^ 6 := one_le_pow₀ (by linarith)
    have : c₂ ≤ 2 * rexp 1 * S ^ 6 := by nlinarith [Real.exp_pos 1]
    simpa using this)
  have : (0 : ℝ) ≤ 20 * c₀ * c₂ ^ (3 / 2 : ℝ) / (3 * π ^ 2) := by
    have : (0 : ℝ) < c₀ := by norm_num [c₀]
    positivity
  calc _ ≤ 11.8 * (1.4143 * S ^ 3) * (2.1 + 0.0894 * S) := by gcongr
    _ ≤ 0.00062 * S ^ 5 := by
      rw [show 11.8 * (1.4143 * S ^ 3) * (2.1 + 0.0894 * S)
          = S ^ 3 * ((11.8 * 1.4143) * 2.1 + (11.8 * 1.4143) * 0.0894 * S) by ring]
      rw [show 0.00062 * S ^ 5 = 0.00062 * S ^ 3 * S ^ 2 by ring]
      have hS2 : 2449 ^ 2 ≤ S ^ 2 := by nlinarith [sq_nonneg (S - 2449)]
      have hS2b : 2449 * S ≤ S ^ 2 := by nlinarith [hS]
      have hcoef : (11.8 * 1.4143) * 2.1 + (11.8 * 1.4143) * 0.0894 * S ≤ 0.00062 * S ^ 2 := by
        nlinarith [hS2, hS2b]
      calc S ^ 3 * ((11.8 * 1.4143) * 2.1 + (11.8 * 1.4143) * 0.0894 * S)
          ≤ S ^ 3 * (0.00062 * S ^ 2) := mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = 0.00062 * S ^ 3 * S ^ 2 := by ring

end TernaryGoldbach.MinorArcs


