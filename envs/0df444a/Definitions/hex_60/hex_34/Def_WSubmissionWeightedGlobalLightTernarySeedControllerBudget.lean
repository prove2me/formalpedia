-- Prove2me | Definitions.hex_60.hex_34.Def_WSubmissionWeightedGlobalLightTernarySeedControllerBudget
-- name    : WSubmissionWeightedGlobalLightTernarySeedControllerBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:35:36.799141+00:00
-- url     : https://prove2.me/theorems/6034d285-f89a-5c66-8f86-fde3a02cf2a6
-- title:
--   W module Submission.Weighted.Global.LightTernarySeedControllerBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_31.hex_95.Def_WSubmissionWeightedGlobalLightTernarySeedController
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

namespace ThreeSum.LightWeightedGlobalSeedControllerBudget

/-- The actual menu scan pays for all n seed evaluations and at most one
additional selected-seed reconstruction and span extension. -/
theorem time_bound (n seedTime spanTime : ℕ) :
    LightWeightedGlobalSeedController.time n seedTime spanTime≤
      (n+1)*(seedTime+spanTime+2000) := by
  unfold LightWeightedGlobalSeedController.time LightTernaryRowSelector.time
  nlinarith

end ThreeSum.LightWeightedGlobalSeedControllerBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


