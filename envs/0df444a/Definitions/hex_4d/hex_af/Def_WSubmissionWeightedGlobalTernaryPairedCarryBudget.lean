-- Prove2me | Definitions.hex_4d.hex_af.Def_WSubmissionWeightedGlobalTernaryPairedCarryBudget
-- name    : WSubmissionWeightedGlobalTernaryPairedCarryBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:40:21.438879+00:00
-- url     : https://prove2.me/theorems/4daf2e62-0a8e-5657-b320-763659258dca
-- title:
--   W module Submission.Weighted.Global.TernaryPairedCarryBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_e7.hex_af.Def_WSubmissionWeightedGlobalTernarySignedPreparationBudget
import Definitions.hex_8c.hex_1b.Def_WSubmissionThreeSumTernaryPairedInitial
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalPairedCarryBudget
open Filter Real WeightedGlobalSignedPreparationBudget WeightedGlobalSignedPadding WeightedGlobalCoverScale
open scoped Topology

theorem initial_digit_carry_eventually {m b K : ℕ} (hm : 0<m) (hb : 1<b)
    {κ δ : ℝ} (hκ : 0≤κ) (hcarry : carryExponent m b κ<δ) (hδ : 4*δ<1)
    (U : ℕ→ℕ) (hU : ∀ n, 1<n → (U n : ℝ)≤(n : ℝ)^κ) :
    ∀ᶠ n : ℕ in atTop,
      (2^(paddedLength b (U n) (radixLength m n)))^4*
        (paddedLength b (U n) (radixLength m n)+2)^(8*K)≤n := by
  have he : 0<1-4*δ := by linarith
  filter_upwards [padded_carry_eventually hm hb hκ hcarry U hU,
    polynomial_digit_budget hm hb hκ he 1 (by norm_num) (8*K) U hU,
    eventually_gt_atTop (1 : ℕ)] with n hc hp hn
  let J := paddedLength b (U n) (radixLength m n)
  let B := Nat.log 2 (3*U n+1)+2
  have hJB : J+2≤(J+1)*B := by dsimp [B]; nlinarith
  have hsmall := Nat.pow_le_pow_left hJB (8*K)
  rw [mul_pow] at hsmall
  have hsmallR : ((J+2 : ℕ) : ℝ)^(8*K)≤(J+1 : ℝ)^(8*K)*(B : ℝ)^(8*K) := by exact_mod_cast hsmall
  have hp' : ((J+2 : ℕ) : ℝ)^(8*K)≤(n : ℝ)^(1-4*δ) := by
    apply hsmallR.trans
    simpa [J,B] using hp
  have hc4 := pow_le_pow_left₀ (by positivity : (0 : ℝ)≤2^J) hc 4
  have hnp : (0 : ℝ)<n := by exact_mod_cast lt_trans Nat.zero_lt_one hn
  have hh := mul_le_mul hc4 hp' (by positivity) (by positivity)
  have heq : ((n : ℝ)^δ)^4*(n : ℝ)^(1-4*δ)=(n : ℝ) := by
    rw [←Real.rpow_natCast ((n : ℝ)^δ) 4,←Real.rpow_mul hnp.le,←Real.rpow_add hnp]
    norm_num only [Nat.cast_ofNat]
    rw [show δ*4+(1-4*δ)=1 by ring,Real.rpow_one]
  rw [heq] at hh
  exact_mod_cast hh

end ThreeSum.WeightedGlobalPairedCarryBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


