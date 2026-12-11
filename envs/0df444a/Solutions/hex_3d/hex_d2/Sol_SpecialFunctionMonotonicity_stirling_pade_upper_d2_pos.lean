-- Prove2me | solution 1 for SpecialFunctionMonotonicity.stirling_pade_upper_d2_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:02:30.89472+00:00
-- url     : https://prove2.me/submissions/768bc02d-ff58-4156-81d8-8f03634af0d1

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Mathlib.Tactic.Positivity
open SpecialFunctionMonotonicity

theorem solution (x : Int) (hx : 0 ≤ x) :
    0 < 218491 * x ^ 8 + 873964 * x ^ 7 + 1508857 * x ^ 6 + 1467697 * x ^ 5
        + 928795 * x ^ 4 + 431053 * x ^ 3 + 153237 * x ^ 2 + 36666 * x + 8586 := by
  positivity
