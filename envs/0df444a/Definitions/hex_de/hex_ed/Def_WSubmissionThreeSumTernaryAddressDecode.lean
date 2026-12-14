-- Prove2me | Definitions.hex_de.hex_ed.Def_WSubmissionThreeSumTernaryAddressDecode
-- name    : WSubmissionThreeSumTernaryAddressDecode
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:49:18.946379+00:00
-- url     : https://prove2.me/theorems/deed1f91-dc60-5001-80a4-b81599e46c77
-- title:
--   W module Submission.ThreeSum.TernaryAddressDecode
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
namespace ThreeSum.TernaryAddressDecode
open TernaryJointType TernaryCodeSemantics

def word (N code : ℕ) : TritWord N := fun i =>
  ⟨LightTernaryCodes.digit (2*N) (low i) (high i) code,
    Nat.lt_succ_of_le (LightTernaryCodes.digit_le_two _ _ _ _)⟩

theorem word_address {N : ℕ} (W : TritWord N) : word N (address W)=W := by
  funext i
  apply Fin.ext
  exact digit_eq W i

end ThreeSum.TernaryAddressDecode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


