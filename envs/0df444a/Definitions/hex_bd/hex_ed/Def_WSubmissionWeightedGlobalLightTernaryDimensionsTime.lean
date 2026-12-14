-- Prove2me | Definitions.hex_bd.hex_ed.Def_WSubmissionWeightedGlobalLightTernaryDimensionsTime
-- name    : WSubmissionWeightedGlobalLightTernaryDimensionsTime
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:57:42.375884+00:00
-- url     : https://prove2.me/theorems/bdedd217-7cf9-5e2c-8bc9-3a1f70c2b99f
-- title:
--   W module Submission.Weighted.Global.LightTernaryDimensionsTime
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_20.hex_bb.Def_WSubmissionWeightedGlobalLightTernaryDimensions
import Definitions.hex_7c.hex_f4.Def_WSubmissionWeightedGlobalTernaryExtensionBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.LightWeightedGlobalDimensions
open WeightedGlobalSignedPadding TernaryExtensionEncoding WeightedGlobalCoverScale Filter Real
set_option maxHeartbeats 2000000

theorem time_linear_parameters (M b p K n U : ℕ) :
    time M b p K n U ≤ 1000*(p^(dim M b p K n U)+dim M b p K n U+J M b n U+3) := by
  have hJ : J M b n U=Nat.clog b (4*U+1)+r M n+1 := rfl
  have hdim : Nat.clog p (8*(J M b n U+3)*p^(4*K))=dim M b p K n U := by
    unfold dim menuDegree
    congr 1
  unfold time LightWeightedGlobalDigitLength.clogTime LightWeightedGlobalDigitLength.time LightNatPower.time
  change 20*r M n+20+(20*Nat.clog b (4*U+1)+20+60)+
    (20*Nat.clog p (8*(J M b n U+3)*p^(4*K))+20)+(20*dim M b p K n U+20)+250 ≤ _
  rw [hdim]
  omega

variable {p : ℕ} [Fact p.Prime]

/-- Runtime computation of every size parameter costs at most n^ε eventually. -/
theorem time_eventually {m b : ℕ} (hm : 0 < m) (hb : 1 < b)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (K : ℕ) (U : ℕ → ℕ)
    (hU : ∀ n, 1 < n → (U n : ℝ) ≤ (n : ℝ)^κ) :
    ∀ᶠ n : ℕ in atTop, (time (outputSize m) b p K n (U n) : ℝ) ≤ (n : ℝ)^ε := by
  filter_upwards [WeightedGlobalExtensionBudget.extension_polynomial_budget (p := p) hm hb hκ hε 1000 (by norm_num) 1 K U hU]
    with n hn
  have ht := time_linear_parameters (outputSize m) b p K n (U n)
  have htR : (time (outputSize m) b p K n (U n) : ℝ) ≤
      1000*((p^(dim (outputSize m) b p K n (U n))+dim (outputSize m) b p K n (U n)+
        J (outputSize m) b n (U n)+3 : ℕ) : ℝ) := by exact_mod_cast ht
  apply htR.trans
  simpa only [dim,J,r,radixLength,pow_one,Nat.add_assoc] using hn

end ThreeSum.LightWeightedGlobalDimensions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


