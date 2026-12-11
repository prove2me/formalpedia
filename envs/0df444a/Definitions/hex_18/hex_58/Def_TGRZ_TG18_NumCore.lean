-- Prove2me | Definitions.hex_18.hex_58.Def_TGRZ_TG18_NumCore
-- name    : TGRZ_TG18_NumCore
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T12:00:39.850844+00:00
-- url     : https://prove2.me/theorems/18583f90-a0e1-5e5c-9eba-b7e0b70a5201
-- title:
--   Elementary log bounds for the first-choice estimates
-- statement:
--   log y <= y/e, fourth-root facts at T >= 6e6, log T <= 0.0298 sqrt T, log 16 <= 2.7726 and the tangent bound at 16.

import Mathlib
import Definitions.hex_f2.hex_58.Def_TGRZ_TG14_TypeILogProof
open MeasureTheory
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open Real Finset

theorem log_le_div_exp {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / rexp 1 := by
  have := Real.log_le_sub_one_of_pos (show 0 < y / rexp 1 by positivity)
  rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
  linarith

theorem fourth_root_facts {T : ℝ} (hT : 6e6 ≤ T) :
    49.47 ≤ √(√T) ∧ √T = √(√T) ^ 2 ∧ T = √(√T) ^ 4 := by
  have hT0 : 0 ≤ T := by linarith
  have h1 : √T = √(√T) ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have h2 : T = √(√T) ^ 4 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, ← h1, Real.sq_sqrt hT0]
  refine ⟨?_, h1, h2⟩
  rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _), Real.le_sqrt (by norm_num) hT0]
  norm_num; linarith

set_option maxHeartbeats 1600000 in
variable [Fact TernaryGoldbach.PlattGRH] in
/-- **[H, (6.60), (6.61)], lower-order terms** of `typeII_637`/`typeII_640` at the parameters
of (6.49): at most `3.2 x^{5/6}` (cf. [H]'s `2.73908 x^{5/6}` in (6.62)). Here `c ∈ [t, 1.0015 t]`
(`c = 2q` resp. `δ₀q(1 + ε₁)`). -/

theorem log_le_sqrt_mul {T : ℝ} (hT : 6e6 ≤ T) : Real.log T ≤ 0.0298 * √T := by
  obtain ⟨hr, hsT, hTr⟩ := fourth_root_facts hT
  set r := √(√T)
  have hr0 : 0 < r := by linarith
  have h1 : Real.log T = 4 * Real.log r := by rw [hTr, Real.log_pow]; push_cast; ring
  have h2 := log_le_div_exp hr0
  have h4 : (2.718 : ℝ) ≤ rexp 1 := by have := Real.exp_one_gt_d9; linarith
  have h5 : r / rexp 1 ≤ r / 2.718 := div_le_div_of_nonneg_left hr0.le (by norm_num) h4
  have h6 : r / 2.718 ≤ 0.36792 * r := by rw [div_le_iff₀ (by norm_num)]; nlinarith
  rw [h1, hsT]
  nlinarith

theorem log_sixteen_le : Real.log 16 ≤ 2.7726 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9; push_cast; linarith

theorem log_le_tangent16 {a : ℝ} (ha : 0 < a) : Real.log a ≤ 2.7726 + (a / 16 - 1) := by
  have := Real.log_le_sub_one_of_pos (show 0 < a / 16 by positivity)
  rw [Real.log_div ha.ne' (by norm_num)] at this
  have := log_sixteen_le
  linarith

end TernaryGoldbach.MinorArcs


