-- Prove2me | solution 1 for ParityEntropyCodeV3.bit_eq_one_iff_testBit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:56:41.93652+00:00
-- url     : https://prove2.me/submissions/9da2fc91-5c1d-44e5-944c-cd775af2625a

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (x j : Nat) :
    (x >>> j) % 2 = 1 ↔ x.testBit j = true := by
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp
