-- Prove2me | Definitions.hex_7d.hex_a1.Def_WSubmissionWeightedGlobalTernaryMomentWeightBounds
-- name    : WSubmissionWeightedGlobalTernaryMomentWeightBounds
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:46:27.999657+00:00
-- url     : https://prove2.me/theorems/7da1010a-b1e2-5cb3-8d93-54a44a17f46f
-- title:
--   W module Submission.Weighted.Global.TernaryMomentWeightBounds
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_78.hex_62.Def_WSubmissionWeightedGlobalTernaryNativeMomentBounds
import Mathlib.Data.Nat.Choose.Bounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Uniform, fixed-degree original-source word bounds for all moment
channels. These bounds feed the source readiness certificates directly. -/
namespace ThreeSum.WeightedGlobalMomentWeightBounds
open LightWeightedGlobalMomentChannelFactory

def leftBound (U K : ℕ) : ℕ :=2^K*(U+1)^K
def rightBound (U K : ℕ) : ℕ :=(U+1)^K
def leftWord (U K : ℕ) : ℕ :=U+2*(2^K+1)*(U+2)^K
def rightWord (U K : ℕ) : ℕ :=U+2*(U+1)^K

theorem choose_bound {k j K : ℕ} (hk : k≤K) : (k.choose j : ℤ)≤(2 : ℤ)^K := by
  have hc := (Nat.choose_le_two_pow k j).trans (Nat.pow_le_pow_right (by decide : 1≤2) hk)
  exact_mod_cast hc

theorem left_bound {U K k j : ℕ} (x : ℤ) (hx : |x|≤(U : ℤ)) (hk : k≤K) (hj : j≤k) :
    |(k.choose j : ℤ)*(-x)^j|≤(leftBound U K : ℤ) := by
  rw [abs_mul,abs_pow,abs_neg,Int.abs_natCast]
  have hp := (pow_le_pow_left₀ (abs_nonneg x) (show |x|≤(U : ℤ)+1 by omega) j).trans
    (pow_le_pow_right₀ (show (1 : ℤ)≤U+1 by omega) (show j≤K by omega))
  have hh := mul_le_mul (choose_bound (j := j) hk) hp (by positivity) (by positivity : (0 : ℤ)≤2^K)
  simpa [leftBound] using hh

theorem right_bound {U K k j : ℕ} (x : ℤ) (hx : |x|≤(U : ℤ)) (hk : k≤K) :
    |x^(k-j)|≤(rightBound U K : ℤ) := by
  rw [abs_pow]
  have hp := (pow_le_pow_left₀ (abs_nonneg x) (show |x|≤(U : ℤ)+1 by omega) (k-j)).trans
    (pow_le_pow_right₀ (show (1 : ℤ)≤U+1 by omega) (show k-j≤K by omega))
  simpa [rightBound] using hp

theorem left_word_bound {U K k j : ℕ} (hk : k≤K) (hj : j≤k) :
    max (U : ℤ) (2*((k.choose j : ℤ)+1)*((U : ℤ)+2)^j)≤(leftWord U K : ℤ) := by
  have hc := choose_bound (j := j) hk
  have hp := pow_le_pow_right₀ (show (1 : ℤ)≤U+2 by omega) (show j≤K by omega)
  have hm := mul_le_mul (show (2 : ℤ)*(k.choose j+1)≤2*(2^K+1) by omega)
    hp (by positivity) (by positivity : (0 : ℤ)≤2*(2^K+1))
  unfold leftWord
  push_cast
  apply max_le <;> nlinarith [show (0 : ℤ)≤2*(2^K+1)*((U : ℤ)+2)^K by positivity]

theorem right_word_bound {U K k j : ℕ} (hk : k≤K) :
    max (U : ℤ) (2*((U : ℤ)+1)^(k-j))≤(rightWord U K : ℤ) := by
  have hp := pow_le_pow_right₀ (show (1 : ℤ)≤U+1 by omega) (show k-j≤K by omega)
  have hm := mul_le_mul_of_nonneg_left hp (by decide : (0 : ℤ)≤2)
  unfold rightWord
  push_cast
  apply max_le <;> nlinarith [show (0 : ℤ)≤2*((U : ℤ)+1)^K by positivity]

end ThreeSum.WeightedGlobalMomentWeightBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


