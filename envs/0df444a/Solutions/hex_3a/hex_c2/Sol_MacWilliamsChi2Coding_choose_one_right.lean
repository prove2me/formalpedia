-- Prove2me | solution 1 for MacWilliamsChi2Coding.choose_one_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:34:40.565835+00:00
-- url     : https://prove2.me/submissions/fb49c4f1-abfa-4216-be20-6db62c656a3b

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_63.hex_ff.Thm_MacWilliamsChi2Coding_choose_zero_right

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp [choose, choose_zero_right, ih]
    omega
