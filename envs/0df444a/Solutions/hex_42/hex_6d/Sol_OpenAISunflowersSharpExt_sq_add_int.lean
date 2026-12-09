-- Prove2me | solution 1 for OpenAISunflowersSharpExt.sq_add_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:01:31.324585+00:00
-- url     : https://prove2.me/submissions/d304bc6d-71ec-4223-93eb-1dbb87c69bd9

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
