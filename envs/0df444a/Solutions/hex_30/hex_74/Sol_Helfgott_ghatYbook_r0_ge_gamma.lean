-- Prove2me | solution 1 for Helfgott.ghatYbook_r0_ge_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T08:30:20.300643+00:00
-- url     : https://prove2.me/submissions/bbba2804-fa65-40d7-b114-ba3f782644fd

import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Mathlib.Tactic
open Real
open Helfgott

theorem solution {y : ℝ} (hy : 1e25 ≤ y) : 0.0121 ≤ ghatYbook y 150000 := by
  have hy0 : (0 : ℝ) < y := by linarith
  -- log 300000 ≥ 12
  have hlog : (12 : ℝ) ≤ Real.log (2 * 150000) := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2 * 150000)]
    calc Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 12 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 12
      _ ≤ 2 * 150000 := by norm_num
  -- log 150000 ≤ 12
  have hlog150 : Real.log 150000 ≤ 12 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 150000)]
    calc (150000 : ℝ) ≤ 2.7182818283 ^ 12 := by norm_num
      _ ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 12
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  -- 1 < log 150000
  have h150gt1 : (1 : ℝ) < Real.log 150000 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 150000)]
    linarith [Real.exp_one_lt_d9]
  -- log(log 150000) ≤ 3
  have hllpos : 0 < Real.log 150000 := by linarith
  have hll3 : Real.log (Real.log 150000) ≤ 3 := by
    have h1 : Real.log (Real.log 150000) ≤ Real.log 12 := Real.log_le_log hllpos hlog150
    have h2 : Real.log 12 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 12)]
      calc (12 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  -- FrbookGamma 150000 ≥ 0.81
  have hFr : (0.81 : ℝ) ≤ FrbookGamma 150000 := by
    unfold FrbookGamma
    have hllpos' : 0 < Real.log (Real.log 150000) := Real.log_pos h150gt1
    have h1 : 0 ≤ Real.exp Real.eulerMascheroniConstant * Real.log (Real.log 150000) :=
      mul_nonneg (Real.exp_pos _).le hllpos'.le
    have h2 : (0.81 : ℝ) ≤ 2.50637 / Real.log (Real.log 150000) := by
      rw [le_div_iff₀ hllpos']
      nlinarith [hll3]
    linarith
  have hsqrtFr : (0.9 : ℝ) ≤ Real.sqrt (FrbookGamma 150000) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith [hFr]
  -- y^(1/3) ≥ 66800
  have h668 : (66800 : ℝ) ≤ y ^ (1 / 3 : ℝ) := by
    have hle : (66800 : ℝ) ^ 3 ≤ y := by linarith
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (66800 : ℝ) ^ 3) hle
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h3 : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
    have he : ((66800 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 66800 := by
      rw [← Real.rpow_natCast (66800 : ℝ) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 66800), h3, Real.rpow_one]
    rwa [he] at h
  -- Rbook y 300000 ≥ 0.41415
  have hR : (0.41415 : ℝ) ≤ Rbook y (2 * 150000) := by
    unfold Rbook
    have hnum : (0 : ℝ) ≤ Real.log (4 * (2 * 150000)) := Real.log_nonneg (by norm_num)
    have hinside : (1 : ℝ) ≤ 9 * y ^ (1 / 3 : ℝ) / (2.004 * (2 * 150000)) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2.004 * (2 * 150000))]
      nlinarith [h668]
    have hden : (0 : ℝ) ≤ Real.log (9 * y ^ (1 / 3 : ℝ) / (2.004 * (2 * 150000))) :=
      Real.log_nonneg hinside
    have hratio : (0 : ℝ) ≤
        Real.log (4 * (2 * 150000)) /
          (2 * Real.log (9 * y ^ (1 / 3 : ℝ) / (2.004 * (2 * 150000)))) :=
      div_nonneg hnum (by linarith)
    have harg : (0 : ℝ) ≤
        Real.log (1 + Real.log (4 * (2 * 150000)) /
          (2 * Real.log (9 * y ^ (1 / 3 : ℝ) / (2.004 * (2 * 150000))))) :=
      Real.log_nonneg (by linarith)
    have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.27125) harg
    linarith
  -- main lower bound for gxbook
  have hgx : (0.01 : ℝ) ≤ gxbook y 150000 := by
    have hRL : (0.41415 * 12 + 0.8764 : ℝ) ≤
        Rbook y (2 * 150000) * Real.log (2 * 150000) + 0.8764 := by
      have h0 : (0 : ℝ) ≤ Rbook y (2 * 150000) := le_trans (by norm_num) hR
      have := mul_le_mul hR hlog (by norm_num : (0 : ℝ) ≤ 12) h0
      linarith
    have h0 : (0 : ℝ) ≤ Rbook y (2 * 150000) * Real.log (2 * 150000) + 0.8764 := by
      have := mul_nonneg (le_trans (by norm_num) hR) (le_trans (by norm_num) hlog)
      linarith
    have hprod : (5.26158 : ℝ) ≤
        (Rbook y (2 * 150000) * Real.log (2 * 150000) + 0.8764) *
          Real.sqrt (FrbookGamma 150000) := by
      calc (5.26158 : ℝ) = (0.41415 * 12 + 0.8764) * 0.9 := by norm_num
        _ ≤ _ := mul_le_mul hRL hsqrtFr (by norm_num) h0
    have hnum : (7.77258 : ℝ) ≤
        (Rbook y (2 * 150000) * Real.log (2 * 150000) + 0.8764) *
          Real.sqrt (FrbookGamma 150000) + 2.511 := by linarith
    have hsqrt300 : Real.sqrt (2 * 150000) ≤ 548 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 548)]
      norm_num
    have hnumpos : (0 : ℝ) ≤
        (Rbook y (2 * 150000) * Real.log (2 * 150000) + 0.8764) *
          Real.sqrt (FrbookGamma 150000) + 2.511 := by linarith
    have hquot : (7.77258 : ℝ) / 548 ≤
        ((Rbook y (2 * 150000) * Real.log (2 * 150000) + 0.8764) *
          Real.sqrt (FrbookGamma 150000) + 2.511) / Real.sqrt (2 * 150000) :=
      div_le_div₀ hnumpos hnum
        (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2 * 150000)) hsqrt300
    have hLg : (0 : ℝ) ≤ Lgbook (2 * 150000) / 150000 := by
      unfold Lgbook
      have hF : (0 : ℝ) ≤ FrbookGamma (2 * 150000 / 2) := by
        rw [show (2 * 150000 / 2 : ℝ) = 150000 by norm_num]
        linarith
      have h1 : (0 : ℝ) ≤ 13 / 4 * Real.log (2 * 150000) + 7.82 := by
        have := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 13 / 4)
        linarith
      have h2 : (0 : ℝ) ≤ 13.66 * Real.log (2 * 150000) + 37.55 := by
        have := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 13.66)
        linarith
      have h3 := mul_nonneg hF h1
      linarith
    have hrp : (0 : ℝ) ≤ 3.8 * y ^ (-1 / 6 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hy0 _).le
    unfold gxbook
    have hbase : (0.01 : ℝ) ≤ 7.77258 / 548 := by norm_num
    linarith [hquot, hLg, hrp, hbase]
  have hmax : (0.01 : ℝ) ≤ max (gxbook y 150000) (hfunbook y) :=
    le_trans hgx (le_max_left _ _)
  have hterm : (0 : ℝ) ≤ 17 * (670 / 150000) ^ 3 / 3 := by positivity
  unfold ghatYbook
  have := mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 1.398)
  linarith
