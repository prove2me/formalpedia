-- Prove2me | Definitions.hex_bb.hex_94.Def_WSubmissionWeightedGlobalTernaryPairedBudgetCollision
-- name    : WSubmissionWeightedGlobalTernaryPairedBudgetCollision
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:24:16.81183+00:00
-- url     : https://prove2.me/theorems/bb94e8ec-7188-5186-b41a-5860627dd4b9
-- title:
--   W module Submission.Weighted.Global.TernaryPairedBudgetCollision
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_d2.hex_52.Def_WSubmissionWeightedGlobalTernaryPairedCollisionRate
import Definitions.hex_3f.hex_ce.Def_WSubmissionThreeSumTernaryPairedBudgetSelector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalPairedBudgetCollision
open Real WeightedGlobalPairedCollisionRate WeightedGlobalOversizePrime WeightedGlobalCoverScale WeightedGlobalLocalParameters

theorem collision_bound {K m n value : ℕ} (hm : 0<m) (hn : 1<n)
    (hp9 : 9<nativePrime K m)
    (hbudget : nativePrime K m^(radixLength m n)*value≤9^(radixLength m n)*n^2) :
    (value : ℝ)≤(n : ℝ)^charge K m := by
  let p := nativePrime K m
  let r := radixLength m n
  have hp : (0 : ℝ)<p := by exact_mod_cast (nativePrime_prime K m).pos
  have hnR : (0 : ℝ)<n := by exact_mod_cast lt_trans Nat.zero_lt_one hn
  have hM : 1<outputSize m := by have := outputSize_ge_sixteen hm; omega
  have hlogM := WeightedGlobalPrincipalDimensions.output_log_pos hm
  have hboundR : (p : ℝ)^r*(value : ℝ)≤(9 : ℝ)^r*(n : ℝ)^2 := by
    exact_mod_cast hbudget
  have hfirst : (value : ℝ)≤(9/(p : ℝ))^r*(n : ℝ)^2 := by
    have he : (9/(p : ℝ))^r*(n : ℝ)^2=((9 : ℝ)^r*(n : ℝ)^2)/(p : ℝ)^r := by
      rw [div_pow]
      ring
    rw [he]
    apply (le_div_iff₀ (pow_pos hp r)).mpr
    nlinarith [hboundR]
  have hcover : (n : ℝ)^2≤(outputSize m : ℝ)^r := by
    exact_mod_cast Nat.le_pow_clog hM (n^2)
  have hlogcover := Real.log_le_log (pow_pos hnR 2) hcover
  rw [Real.log_pow,Real.log_pow] at hlogcover
  have hr : 2*Real.log (n : ℝ)/Real.log (outputSize m : ℝ)≤(r : ℝ) := by
    apply (div_le_iff₀ hlogM).mpr
    simpa only [Nat.cast_ofNat] using hlogcover
  have hbase : 0<9/(p : ℝ) := by positivity
  have hbase1 : 9/(p : ℝ)≤1 := (div_le_one hp).mpr (by exact_mod_cast hp9.le)
  have hpow := Real.rpow_le_rpow_of_exponent_ge hbase hbase1 hr
  rw [Real.rpow_natCast] at hpow
  have heq : (9/(p : ℝ))^(2*Real.log (n : ℝ)/Real.log (outputSize m : ℝ))*(n : ℝ)^2=
      (n : ℝ)^charge K m := by
    rw [charge_eq hm,Real.rpow_def_of_pos hbase,←Real.rpow_natCast (n : ℝ) 2,
      Real.rpow_def_of_pos hnR,Real.rpow_def_of_pos hnR,←Real.exp_add]
    congr 1
    dsimp [p]
    push_cast
    ring
  exact hfirst.trans ((mul_le_mul_of_nonneg_right hpow (sq_nonneg (n : ℝ))).trans_eq heq)

end ThreeSum.WeightedGlobalPairedBudgetCollision
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


