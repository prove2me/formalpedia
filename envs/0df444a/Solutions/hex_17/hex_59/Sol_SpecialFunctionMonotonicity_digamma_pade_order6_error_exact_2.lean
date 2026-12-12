-- Prove2me | solution 2 for SpecialFunctionMonotonicity.digamma_pade_order6_error_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:52:48.648544+00:00
-- url     : https://prove2.me/submissions/10b2ed30-dc4d-4e57-9837-48945c6fa7bc

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution :
    (31 * 38400 - 49 * 8064) * 806400 = 2071 * 8064 * 38400 ∧
    6 * 134400 = 806400 := by
  decide
