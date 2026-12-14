-- Prove2me | Definitions.hex_60.hex_9e.Def_WSubmissionThreeSumModuloCosts
-- name    : WSubmissionThreeSumModuloCosts
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:23:51.361043+00:00
-- url     : https://prove2.me/theorems/609e0757-278d-52ea-90c7-61267c17a29d
-- title:
--   W module Submission.ThreeSum.ModuloCosts
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_f8.hex_eb.Def_WSubmissionThreeSumModuloRuntime
import Definitions.hex_1e.hex_60.Def_WSubmissionThreeSumLightBalancedOffset
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Finite arithmetic-operation bounds for the complete counting backend

The only input-size dependence outside the Karatsuba term is the number of
original elements times their remainder bit budget. Histogram initialization,
capacity computation and folding are included in the displayed constant.
-/

namespace ThreeSum.ModuloCosts

open KaratsubaInterface

def roundedPower (p : ℕ) : ℕ := 3 ^ Nat.clog 2 p

theorem capacity_le_roundedPower (p : ℕ) : capacity p ≤ roundedPower p :=
  Nat.pow_le_pow_left (by decide) _

theorem log_le_roundedPower (p : ℕ) : Nat.clog 2 p ≤ roundedPower p :=
  (Nat.lt_pow_self (by decide : 1 < 2)).le.trans (capacity_le_roundedPower p)

theorem time_bound (p nA nB nC N U : ℕ)
    (ha : nA ≤ N) (hb : nB ≤ N) (hc : nC ≤ N) :
    LightModuloCounts.time p nA nB nC U ≤
      10000 * (roundedPower p + N*(Nat.log 2 (U+1)+1) + 1) := by
  have hcap := capacity_le_roundedPower p
  have hlog := log_le_roundedPower p
  have hp := (le_capacity p).trans hcap
  have hK : LightKaratsuba.time (Nat.clog 2 p) ≤ 2530*roundedPower p :=
    LightKaratsuba.time_le _
  have hNa := Nat.mul_le_mul_right (Nat.log 2 (U+1)+1) ha
  have hNb := Nat.mul_le_mul_right (Nat.log 2 (U+1)+1) hb
  have hNc := Nat.mul_le_mul_right (Nat.log 2 (U+1)+1) hc
  unfold LightModuloCounts.time LightCapacity.time LightResidueHistogram.time
    LightHistogram.histogramTime LightHistogram.countTime LightCyclic.combinedTime
    LightArray.linearTime LightResidues.residuesTime LightResidues.residueBudget
    LightLookupSum.time
  simp only [Light.fillTime]
  nlinarith

theorem roundedPower_fifth {p : ℕ} (hp : 0 < p) :
    roundedPower p ^ 5 ≤ 2^8*p^8 := by
  have ht : (3 : ℕ)^5 ≤ 2^8 := by norm_num
  calc
    _ = ((3 : ℕ)^5)^(Nat.clog 2 p) := by
      unfold roundedPower
      rw [← pow_mul, Nat.mul_comm (Nat.clog 2 p) 5, pow_mul]
    _ ≤ ((2 : ℕ)^8)^(Nat.clog 2 p) := Nat.pow_le_pow_left ht _
    _ = capacity p ^ 8 := by
      unfold capacity
      rw [← pow_mul, Nat.mul_comm 8 (Nat.clog 2 p), pow_mul]
    _ ≤ (2*p)^8 := Nat.pow_le_pow_left (capacity_lt_twice hp).le _
    _ = _ := by rw [mul_pow]

theorem balance_time_bound (p : ℕ) :
    LightBalancedOffset.time (Nat.clog 2 p) p ≤ 2982*roundedPower p := by
  exact (LightBalancedOffset.time_bound _ _ (le_capacity p)).trans
    (time_with_linear_bound (Nat.clog 2 p) 226)

end ThreeSum.ModuloCosts
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


