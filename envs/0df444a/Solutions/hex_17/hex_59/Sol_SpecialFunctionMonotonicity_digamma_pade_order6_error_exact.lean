-- Prove2me | solution 1 for SpecialFunctionMonotonicity.digamma_pade_order6_error_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:03:51.26255+00:00
-- url     : https://prove2.me/submissions/be4ad0d9-07ef-4feb-a9d3-7eca802dfb81

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open SpecialFunctionMonotonicity

theorem solution :
    (31 * 38400 - 49 * 8064) * 806400 = 2071 * 8064 * 38400 ∧
    6 * 134400 = 806400 := by
  norm_num
