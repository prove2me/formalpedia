-- Prove2me | solution 1 for ParityEntropyCodeV3.spinBit_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:55:47.02099+00:00
-- url     : https://prove2.me/submissions/730b0a74-c48a-4795-921d-546e3c930f93

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (x j : Nat) : spinBit x j * spinBit x j = 1 := by
  unfold spinBit; split <;> decide
