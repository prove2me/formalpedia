-- Prove2me | solution 1 for Helfgott.etaStar_core2_MDE_bound_v3_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T23:58:47.88021+00:00
-- url     : https://prove2.me/submissions/f682fc3a-94bc-464f-83ab-b74a3be5b589

import Mathlib.Tactic
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Theorems.hex_05.hex_c9.Thm_Helfgott_totient_ratio_le_1001_div_192

open MeasureTheory FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Helfgott

theorem solution {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q K : ℕ} (hq : 1 ≤ q)
    (hqle : (q : ℝ) ≤ 300000) (hK : y ^ 2 ≤ 2 ^ K) {δ : ℝ}
    (hδ : (600000 : ℝ) / (49 * (q : ℝ)) ≤ |δ|)
    (hKupper : (K : ℝ) ≤ 3 * Real.log y + 2)
    (hF : ‖𝓕 (fun u => (etaU u : ℂ)) (-δ)‖ ≤ 1 / |δ|) :
    (‖𝓕 (fun u => (etaU u : ℂ)) (-δ) * (y : ℂ)‖ / q.totient ≤ 0.01125 * y) ∧
    (6.2 * K * Real.log q + 1 ≤ 2e-9 * y) ∧
    (0 ≤ 6.2 * K * Real.log q + 1) ∧
    ((1e-17 + 4.7e6 / Real.sqrt y) * y ≤ (1.4874e-6 + 1e-17) * y) ∧
    (0 ≤ (1e-17 + 4.7e6 / Real.sqrt y) * y) := by
  have hy0 : 0 < y := by linarith
  have hqpos : 0 < q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hq3 : (q : ℝ) ≤ 300000 := hqle
  have hq3N : q ≤ 300000 := by exact_mod_cast hqle
  have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hqpos
  have hδpos : 0 < |δ| := lt_of_lt_of_le (by positivity) hδ
  -- Principal-character term, using first-order Fourier decay.
  have hM : ‖𝓕 (fun u => (etaU u : ℂ)) (-δ) * (y : ℂ)‖ ≤ 1 / |δ| * y := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    exact mul_le_mul_of_nonneg_right hF hy0.le
  have h1 : 1 / |δ| ≤ 1 / (600000 / (49 * (q : ℝ))) :=
    div_le_div_of_nonneg_left (a := 1) (by norm_num) (by positivity) hδ
  have hφ : (q : ℝ) / q.totient ≤ (1001 / 192 : ℝ) :=
    Helfgott.totient_ratio_le_1001_div_192 q hqpos hq3N
  have hMdiv : ‖𝓕 (fun u => (etaU u : ℂ)) (-δ) * (y : ℂ)‖ / q.totient ≤ 0.01125 * y := by
    calc
      ‖𝓕 (fun u => (etaU u : ℂ)) (-δ) * (y : ℂ)‖ / q.totient ≤
          (1 / |δ| * y) / q.totient :=
        div_le_div_of_nonneg_right hM hφpos.le
      _ ≤ (1 / (600000 / (49 * (q : ℝ))) * y) / q.totient :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hy0.le) hφpos.le
      _ = 49 / 600000 * y * (q / q.totient) := by
        field_simp
      _ ≤ 0.01125 * y := by
        have hcoef : 49 / 600000 * (1001 / 192 : ℝ) ≤ 0.01125 := by norm_num
        have hφy : 49 / 600000 * y * (q / q.totient) ≤
            49 / 600000 * y * (1001 / 192 : ℝ) :=
          mul_le_mul_of_nonneg_left hφ (by positivity)
        nlinarith
  -- Elementary size estimates for y and log q.
  have hlogy : Real.log y ≤ 2 * Real.sqrt y := by
    have := Real.log_le_rpow_div hy0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have hsyy : Real.sqrt y ≤ y / 3.16e12 := by
    rw [le_div_iff₀ (by norm_num)]
    have := Real.mul_self_sqrt hy0.le
    nlinarith
  have hq2pow : (q : ℝ) ≤ (2 : ℝ) ^ 19 := hq3.trans (by norm_num)
  have hlogq19 : Real.log q ≤ 19 := by
    have h := Real.log_le_log hq0 hq2pow
    rw [Real.log_pow] at h
    have hl2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    norm_num at h
    linarith
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hDbd : 6.2 * K * Real.log q + 1 ≤ 2e-9 * y := by
    have hKb' : 6.2 * (K : ℝ) ≤ 6.2 * (3 * Real.log y + 2) :=
      mul_le_mul_of_nonneg_left hKupper (by norm_num)
    have hprod : 6.2 * (K : ℝ) * Real.log q ≤
        6.2 * (3 * Real.log y + 2) * 19 :=
      mul_le_mul hKb' hlogq19 hlq0 (by positivity)
    have hy1 : (236.6 : ℝ) ≤ 1e-10 * y := by nlinarith
    nlinarith [hlogy, hsyy, hprod, hy]
  have hsy : (3.16e12 : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by norm_num) hy0.le]
    nlinarith
  have hEfrac : 4.7e6 / Real.sqrt y ≤ 1.4874e-6 := by
    have h := div_le_div_of_nonneg_left (a := 4.7e6) (by norm_num) (by norm_num) hsy
    norm_num at h
    linarith
  have hElip : (1e-17 + 4.7e6 / Real.sqrt y) * y ≤
      (1.4874e-6 + 1e-17) * y := by
    exact mul_le_mul_of_nonneg_right (by linarith) hy0.le
  have hD0 : 0 ≤ 6.2 * K * Real.log q + 1 := by positivity
  have hE0 : 0 ≤ (1e-17 + 4.7e6 / Real.sqrt y) * y := by positivity
  exact ⟨hMdiv, hDbd, hD0, hElip, hE0⟩
