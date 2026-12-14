-- Prove2me | Definitions.hex_24.hex_e9.Def_WSubmissionThreeSumLightExtensionBackendBudget
-- name    : WSubmissionThreeSumLightExtensionBackendBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:56:11.004282+00:00
-- url     : https://prove2.me/theorems/24e9974a-a59f-50b4-b5b2-bf22f7022a15
-- title:
--   W module Submission.ThreeSum.LightExtensionBackendBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_5a.hex_1c.Def_WSubmissionThreeSumLightExtensionBackend
import Definitions.hex_60.hex_76.Def_WSubmissionThreeSumLightIrreducibleBudget
import Definitions.hex_17.hex_a6.Def_WSubmissionThreeSumLightExtensionMenuBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightExtensionBackend
set_option maxHeartbeats 2000000

/-- The complete actual field construction and physical menu construction
cost a fixed polynomial, independent of every absolute memory address. -/
theorem time_polynomial (F : LightExtensionFactorPredicate.Layout)
    (q J a b h r prod sum : ℕ) :
    time F q J a b h r prod sum (LightIrreducibleFinder.uniformFactorTime F.dim F.p q) ≤
      10000000000*(F.dim+F.p+q+J+2)^10 := by
  let B := F.dim+F.p+q+J+2
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hsmall : F.dim+F.p+q+2 ≤ B := by dsimp [B]; omega
  have hf := LightIrreducibleFinder.setupTime_polynomial F q
  have hf' : LightIrreducibleFinder.setupTime F q (LightIrreducibleFinder.uniformFactorTime F.dim F.p q) ≤
      1000000000*B^10 := hf.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall 10))
  have hm := LightExtensionMenuMatrix.time_polynomial (quotientLayout F a b h r prod sum) q J
  have hm' : LightExtensionMenuMatrix.time (quotientLayout F a b h r prod sum) q J ≤
      1000000000*B^8 := by simpa only [quotientLayout] using hm
  have hp : B^8 ≤ B^10 := Nat.pow_le_pow_right hB (by decide)
  have h1 : 1 ≤ B^10 := Nat.one_le_pow _ _ hB
  unfold time
  change _ ≤ 10000000000*B^10
  omega

end ThreeSum.LightExtensionBackend
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


