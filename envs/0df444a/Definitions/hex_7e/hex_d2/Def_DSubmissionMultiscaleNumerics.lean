-- Prove2me | Definitions.hex_7e.hex_d2.Def_DSubmissionMultiscaleNumerics
-- name    : DSubmissionMultiscaleNumerics
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:25:27.075329+00:00
-- url     : https://prove2.me/theorems/7ed221a7-9eb3-5f00-8b40-54e3c1645930
-- title:
--   D module Submission.Multiscale.Numerics
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_6d.hex_9c.Def_DSubmissionMultiscalePolicy
import Definitions.hex_52.hex_e3.Def_DSubmissionAdaptiveNativeOptimalCoefficientNumerics2

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The closest 40-digit rational above the multiscale limit coefficient

`C_∞ = (√3+√2)/√F_∞`, `F_∞ = 1/log 3 - log(17/8)/(2 (log 3)^2)`, equals
`4.06867848719806354642079079826633889500549696520175602389677…`.
Among rationals with a numerator of at most 40 decimal digits, the closest one
above `C_∞` is `msUpper` below (its excess is about `2.9·10^-79`). The bounds on
`log 3` and `log (17/8)` use Mathlib's finite `atanh` series with a geometric
tail (`Real.sum_range_le_log_div`, `Real.log_div_le_sum_range_add`); the upper
bound on `log 3` is the leader's `OptimalCoefficientNumerics.log_three_lt`. -/

namespace Multiscale.Numerics
open Finset
noncomputable section

/-- `log 3` from below, 100 digits. -/
def logThreeLower : ℝ :=
  (10986122886681096913952452369225257046474905578227494517346943336374942932186089668736157548137320887 : ℝ) / 10^100

/-- `log (17/8)` from above, 100 digits. -/
def logRatioUpper : ℝ :=
  (7537718023763801519978382534985968313617026095049790249351977094021117098918471340945048870482468849 : ℝ) / 10^100

/-- `√6` from above, 100 digits. -/
def sqrtSixUpper : ℝ :=
  (24494897427831780981972840747058913919659474806566701284326925672509603774573150265398594331046402349 : ℝ) / 10^100

/-- The closest rational above `C_∞` with a numerator of at most 40 digits. -/
def msUpper : ℝ :=
  (5747397821829407349129986177289644492824 : ℝ) / 1412595721169261224777716812444570711015

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option exponentiation.threshold 512 in
theorem log_three_gt : logThreeLower < Real.log 3 := by
  have h := Real.sum_range_le_log_div (x := (1/2 : ℝ)) (by norm_num) (by norm_num) 170
  rw [show (1+(1/2:ℝ))/(1-1/2)=3 by norm_num] at h
  have hs : logThreeLower < (2:ℝ) * ∑ i ∈ range 170, (1/2:ℝ)^(2*i+1)/(2*(i:ℝ)+1) := by
    norm_num [logThreeLower, Finset.sum_range_succ]
  linarith only [h, hs]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option exponentiation.threshold 512 in
theorem log_ratio_lt : Real.log (17/8) < logRatioUpper := by
  have h := Real.log_div_le_sum_range_add (x := (9/25 : ℝ)) (by norm_num) (by norm_num) 116
  rw [show (1+(9/25:ℝ))/(1-9/25)=17/8 by norm_num] at h
  have hs : (2:ℝ) *
      ((∑ i ∈ range 116, (9/25:ℝ)^(2*i+1)/(2*(i:ℝ)+1)) +
        (9/25:ℝ)^(2*116+1)/(1-(9/25:ℝ)^2)) < logRatioUpper := by
    norm_num [logRatioUpper, Finset.sum_range_succ]
  linarith only [h, hs]

theorem sqrt_six_lt : Real.sqrt 6 < sqrtSixUpper :=
  (Real.sqrt_lt' (by norm_num [sqrtSixUpper])).2 (by norm_num [sqrtSixUpper])

open AdaptiveDFT.OptimalCoefficientNumerics (logUpper log_three_lt) in
/-- `F_∞` from below. -/
theorem Finf_gt : 1 / logUpper - logRatioUpper / (2 * logThreeLower ^ 2) < Policy.Finf := by
  have hl := log_three_gt
  have hu := log_three_lt
  have hm := log_ratio_lt
  have hl0 : (0 : ℝ) < logThreeLower := by norm_num [logThreeLower]
  have hm0 : 0 ≤ Real.log (17/8) := Real.log_nonneg (by norm_num)
  have hlam : 0 < Real.log 3 := hl0.trans hl
  have h1 : 1 / logUpper < 1 / Real.log 3 := one_div_lt_one_div_of_lt hlam hu
  have h2 : Real.log (17/8) / (2 * Real.log 3 ^ 2) ≤ logRatioUpper / (2 * logThreeLower ^ 2) := by
    apply div_le_div₀ (hm0.trans hm.le) hm.le (by positivity)
    nlinarith
  unfold Policy.Finf
  linarith

open AdaptiveDFT.OptimalCoefficientNumerics (logUpper) in
theorem Cinf_lt_msUpper : Policy.Cinf < msUpper := by
  have hF := Finf_gt
  have hF0 := Policy.Finf_pos
  have h6 := sqrt_six_lt
  have hnum : 5 + 2 * sqrtSixUpper <
      msUpper ^ 2 * (1 / logUpper - logRatioUpper / (2 * logThreeLower ^ 2)) := by
    norm_num [msUpper, sqrtSixUpper, logUpper, logRatioUpper, logThreeLower]
  have hq : (0 : ℝ) < msUpper := by norm_num [msUpper]
  have hsq : (Real.sqrt 3 + Real.sqrt 2) ^ 2 = 5 + 2 * Real.sqrt 6 := by
    have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have h32 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    nlinarith
  have hs0 : 0 < Real.sqrt Policy.Finf := Real.sqrt_pos.2 hF0
  have hsF : Real.sqrt Policy.Finf ^ 2 = Policy.Finf := Real.sq_sqrt hF0.le
  have hlhs : 0 ≤ Real.sqrt 3 + Real.sqrt 2 := by positivity
  have hkey : (Real.sqrt 3 + Real.sqrt 2) ^ 2 < (msUpper * Real.sqrt Policy.Finf) ^ 2 := by
    rw [hsq, mul_pow, hsF]
    have : msUpper ^ 2 * (1 / logUpper - logRatioUpper / (2 * logThreeLower ^ 2)) ≤
        msUpper ^ 2 * Policy.Finf := mul_le_mul_of_nonneg_left hF.le (by positivity)
    linarith
  have hlt : Real.sqrt 3 + Real.sqrt 2 < msUpper * Real.sqrt Policy.Finf :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hkey
  unfold Policy.Cinf
  rw [div_lt_iff₀ hs0]
  exact hlt

end
end Multiscale.Numerics


