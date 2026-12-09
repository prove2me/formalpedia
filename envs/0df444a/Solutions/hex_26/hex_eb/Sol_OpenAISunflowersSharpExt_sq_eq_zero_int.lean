-- Prove2me | solution 1 for OpenAISunflowersSharpExt.sq_eq_zero_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:01:14.409685+00:00
-- url     : https://prove2.me/submissions/5e743d07-fb83-4fe6-9e10-9e42302c656b

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (x : Int) : x * x = 0 → x = 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · exact h1
  · exact h2
