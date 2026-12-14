-- Prove2me | Definitions.hex_98.hex_b7.Def_WSubmissionThreeSumLightTernaryParallelBudget
-- name    : WSubmissionThreeSumLightTernaryParallelBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:30:03.207697+00:00
-- url     : https://prove2.me/theorems/98b7c9e5-b1e6-5f34-b625-47fad6b06fd2
-- title:
--   W module Submission.ThreeSum.LightTernaryParallelBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_f6.hex_f6.Def_WSubmissionThreeSumLightTernaryParallelDictionaries
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
namespace ThreeSum.LightTernaryParallelBudget

/-- Every prefix stage is charged; no source-array generation is free. -/
theorem radix_time_bound (N : ℕ) (hN : 1≤N) : ∀ J,
    LightRadixKeys.time N J ≤ 500*(J+1)*(N^J+N+1) := by
  intro J
  induction J with
  | zero => simp [LightRadixKeys.time]; omega
  | succ J ih =>
    have hp : N^J ≤ N^(J+1) := Nat.pow_le_pow_right hN (by omega)
    have ht : 500*(J+1)*(N^J+N+1) ≤ 500*(J+1)*(N^(J+1)+N+1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hs : LightRadixRows.time N (N^J)+200 ≤ 500*(N^(J+1)+N+1) := by
      unfold LightRadixRows.time LightReportingAffine.time
      rw [pow_succ']
      nlinarith [Nat.zero_le (N*N^J)]
    rw [LightRadixKeys.time]
    have hadd := Nat.add_le_add (ih.trans ht) hs
    nlinarith

theorem dictionary_time_bound (xs : List ℤ) (hm : 1≤xs.length) (J : ℕ) :
    LightFixedRadixDictionary.time xs J ≤ 1000*(J+1)*(xs.length^J+xs.length+1) := by
  have ht := radix_time_bound xs.length hm J
  have hmono : xs.length+1 ≤ (J+1)*(xs.length^J+xs.length+1) := by
    calc
      xs.length+1 ≤ xs.length^J+xs.length+1 := by omega
      _ ≤ (J+1)*(xs.length^J+xs.length+1) := Nat.le_mul_of_pos_left _ (by omega)
  unfold LightFixedRadixDictionary.time
  nlinarith

theorem parallel_time_bound (xs ys zs : List ℤ) (hxy : ys.length=xs.length)
    (hxz : zs.length=xs.length) (hm : 1≤xs.length) (J : ℕ) :
    LightTernaryParallelDictionaries.time xs ys zs J ≤
      4000*(J+1)*(xs.length^J+xs.length+1) := by
  have h0 := dictionary_time_bound xs hm J
  have h1 := dictionary_time_bound ys (by omega) J
  have h2 := dictionary_time_bound zs (by omega) J
  have hpos : 1 ≤ (J+1)*(xs.length^J+xs.length+1) := by
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  rw [hxy] at h1
  rw [hxz] at h2
  unfold LightTernaryParallelDictionaries.time
  nlinarith
end ThreeSum.LightTernaryParallelBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


