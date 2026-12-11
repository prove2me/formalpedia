-- Prove2me | solution 2 for ParityEntropyCodeV3.spinBit_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:57:10.213816+00:00
-- url     : https://prove2.me/submissions/b2db4054-1cef-4ad2-acad-ca0408fe624b

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (x j : Nat) : spinBit x j * spinBit x j = 1 := by
  unfold spinBit
  split <;> decide
