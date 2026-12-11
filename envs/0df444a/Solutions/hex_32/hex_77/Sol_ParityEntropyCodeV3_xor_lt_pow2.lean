-- Prove2me | solution 1 for ParityEntropyCodeV3.xor_lt_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:58:28.992404+00:00
-- url     : https://prove2.me/submissions/df582ebe-1bb8-4c67-811d-1afc488f9cc4

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (a ^^^ b) < 2 ^ n :=
  Nat.xor_lt_two_pow ha hb
