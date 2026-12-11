-- Prove2me | solution 2 for ParityEntropyCodeV3.xor_top_bit_low
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:41:45.502432+00:00
-- url     : https://prove2.me/submissions/b3b91dbc-a29d-407a-abab-5707a1e9eaad

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Theorems.hex_8b.hex_0b.Thm_ParityEntropyCodeV3_add_two_pow_eq_xor

open ParityEntropyCodeV3

theorem solution (k x : Nat) (hx : x < 2 ^ k) :
    x ^^^ (1 <<< k) = x + 2 ^ k :=
  (add_two_pow_eq_xor k x hx).symm
