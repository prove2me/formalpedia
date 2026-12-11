-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.int_mul_self_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:05:42.274107+00:00
-- url     : https://prove2.me/submissions/c9d344ad-2c67-49d6-be23-16e336420a89

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
  · subst h; exact Int.le_refl _
  · exact Int.le_of_lt (Int.mul_pos h h)
