-- Prove2me | solution 1 for IdentifyControl.final_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:07:50.06079+00:00
-- url     : https://prove2.me/submissions/a75e597f-1066-40be-9e2a-9a61b224647d

import Mathlib
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

/-! # The final estimate of the proof of Theorem 6.2 (corrected range) -/

namespace IdentifyControl
open SCX

lemma kk_log_bound {n : ℕ} (hn : 2 ≤ n) : (kk n : ℝ) * Real.log 2 < Real.log n + Real.log 2 := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < n)
  have hk : 1 ≤ kk n := by
    unfold kk
    exact Nat.clog_pos (by norm_num) (by omega)
  have h' : ((2 : ℝ) ^ (kk n - 1)) < n := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow] at hl
  have : ((kk n - 1 : ℕ) : ℝ) = (kk n : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  rw [this] at hl
  linarith

/-- The final estimate in the proof of Theorem 6.2, for `|U| ≥ 128` and `m* ≥ 6`: with
`k = ⌈log₂ |U|⌉` and `ℓ = 2^k`,
`¼ ln(ℓ (|U| + 1)) (k/ℓ + m*) < (18/25) ln |U| · m*`. -/
theorem final_estimate (n m : ℕ) (hn : 128 ≤ n) (hm : 6 ≤ m) :
    (1 / 4 : ℝ) * Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n + m) <
      18 / 25 * Real.log n * m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl0 : (0 : ℝ) < ll n := by unfold ll; positivity
  set L := Real.log (n : ℝ) with hL
  -- `ln |U| ≥ 7 ln 2 > 4.85`
  have hL7 : 7 * Real.log 2 ≤ L := by
    rw [hL, ← Real.log_rpow (by norm_num)]
    apply Real.log_le_log (by positivity)
    have : ((2 : ℝ) ^ (7 : ℝ)) = 128 := by norm_num
    rw [this]; exact_mod_cast hn
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  -- `ln ℓ = k ln 2 < ln |U| + ln 2`
  have hk := kk_log_bound (by omega : 2 ≤ n)
  have hlogl : Real.log (ll n : ℝ) = kk n * Real.log 2 := by
    unfold ll; push_cast; rw [Real.log_pow]
  -- `ln(|U|+1) ≤ ln |U| + 1/128`
  have hn1 : Real.log ((n : ℝ) + 1) ≤ L + 1 / 128 := by
    have h1 : Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) hn0.ne'] at h1
    have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    have h3 : (1 : ℝ) / n ≤ 1 / 128 := by
      apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hn
    linarith
  have hX : Real.log ((ll n : ℝ) * (n + 1)) ≤ 2 * L + 0.71 := by
    rw [Real.log_mul hl0.ne' (by positivity), hlogl]
    linarith
  have hX0 : 0 ≤ Real.log ((ll n : ℝ) * (n + 1)) :=
    Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ ll n by unfold ll; exact_mod_cast Nat.one_le_two_pow])
  -- `k / ℓ ≤ 1`
  have hkl : (kk n : ℝ) / ll n ≤ 1 := by
    rw [div_le_one hl0]; unfold ll; exact_mod_cast (Nat.lt_two_pow_self).le
  have hkl0 : 0 ≤ (kk n : ℝ) / ll n := by positivity
  have hm' : (6 : ℝ) ≤ m := by exact_mod_cast hm
  calc (1 / 4 : ℝ) * Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n + m)
      ≤ (1 / 4 : ℝ) * (2 * L + 0.71) * (m + 1) := by
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    _ < 18 / 25 * L * m := by nlinarith

end IdentifyControl

open IdentifyControl SCX

theorem solution (n m : ℕ) (hn : 128 ≤ n) (hm : 6 ≤ m) :
    (1 / 4 : ℝ) * Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n + m) <
      18 / 25 * Real.log n * m :=
  IdentifyControl.final_estimate n m hn hm
