-- Prove2me | solution 1 for SpecialFunctionMonotonicity.wallis_tight_lower_step_d8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:04:17.830565+00:00
-- url     : https://prove2.me/submissions/05db2e3b-4321-4da9-9f28-497f37e4f5da

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open SpecialFunctionMonotonicity

theorem solution (n : Nat) :
    (32 * n ^ 2 + 16 * n + 3) * (4 * n + 5) * (2 * n + 2) ^ 2
      = (32 * (n + 1) ^ 2 + 16 * (n + 1) + 3) * (4 * n + 1) * (2 * n + 1) ^ 2 + 9 := by
  ring
