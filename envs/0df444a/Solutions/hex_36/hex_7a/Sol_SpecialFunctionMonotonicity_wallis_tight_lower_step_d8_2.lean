-- Prove2me | solution 2 for SpecialFunctionMonotonicity.wallis_tight_lower_step_d8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:51:40.72698+00:00
-- url     : https://prove2.me/submissions/31cee256-6c1e-47e7-990d-4268e856b106

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (n : Nat) :
    (32 * n ^ 2 + 16 * n + 3) * (4 * n + 5) * (2 * n + 2) ^ 2
      = (32 * (n + 1) ^ 2 + 16 * (n + 1) + 3) * (4 * n + 1) * (2 * n + 1) ^ 2 + 9 := by
  grind
