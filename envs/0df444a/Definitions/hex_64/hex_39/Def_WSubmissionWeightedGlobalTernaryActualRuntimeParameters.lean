-- Prove2me | Definitions.hex_64.hex_39.Def_WSubmissionWeightedGlobalTernaryActualRuntimeParameters
-- name    : WSubmissionWeightedGlobalTernaryActualRuntimeParameters
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:14:28.305405+00:00
-- url     : https://prove2.me/theorems/6439fb95-ea15-52c0-bb9d-e2eefa526291
-- title:
--   W module Submission.Weighted.Global.TernaryActualRuntimeParameters
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_71.hex_49.Def_WSubmissionWeightedGlobalTernaryActualSeedRuntime
import Definitions.hex_01.hex_e1.Def_WSubmissionWeightedGlobalTernarySignedParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! A simultaneous fixed parameter choice for the actual prefix runtime,
including the physical digit carry count and every polynomial digit cost. -/
noncomputable section
namespace ThreeSum.WeightedGlobalActualRuntimeParameters
open WeightedGlobalActualPrefixRuntime WeightedGlobalActualSeedRuntime WeightedGlobalOversizePrime
open WeightedGlobalOversizeOverhead WeightedGlobalOversizeRates WeightedGlobalSignedPadding
set_option maxHeartbeats 2000000

theorem runtime_margin {K m : ℕ} (hK : 10000000000000000000000000000000000000≤K) (c d : ℕ)
    (hgood : GoodBlock K m)
    (hover : overheadCharge (selectedMoment K) c d m<microAllowance K) :
    fullExponent K (selectedMoment K) c d m+microAllowance K+(1/500000000000000000000000000000000000:ℝ)<
      WeightedGlobalParameters.targetExponent:=by
  have ht:=full_exponent_lt hK c d hgood hover
  have hk : (10000000000000000000000000000000000000:ℝ)≤K:=by exact_mod_cast hK
  have hp : (0:ℝ)<K:=by linarith
  have hμ : microAllowance K<(1/500000000000000000000000000000000000:ℝ):=by
    unfold microAllowance
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  norm_num [WeightedGlobalCountFrontendBudget.frontendExponent,WeightedGlobalParameters.targetExponent] at ht ⊢
  linarith

/-- The digit radix and one sufficiently large fixed ternary block meet
both the exact minor guard and the complete runtime exponent budget. -/
theorem simultaneous_parameters {K : ℕ} (hK : 10000000000000000000000000000000000000≤K)
    {κ : ℝ} (hκ : 0≤κ) (c d N : ℕ) :
    ∃ t m : ℕ, 0<t ∧ N≤m ∧ GoodBlock K m ∧
      overheadCharge (selectedMoment K) c d m<microAllowance K ∧
      carryExponent m (2^t) κ<microAllowance K ∧
      (2*K).factorial*(2^t)^(2*K)<nativePrime K m ∧
      2*(2^t)<nativePrime K m ∧
      fullExponent K (selectedMoment K) c d m+microAllowance K+(1/500000000000000000000000000000000000:ℝ)<
        WeightedGlobalParameters.targetExponent:=by
  obtain ⟨t,m,ht,hN,hgood,hover,hcarry,hminor,hprime⟩:=
    WeightedGlobalSignedParameters.simultaneous_parameters hK hκ c d N
  exact ⟨t,m,ht,hN,hgood,hover,hcarry,hminor,hprime,runtime_margin hK c d hgood hover⟩

end ThreeSum.WeightedGlobalActualRuntimeParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


