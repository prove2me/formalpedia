-- Prove2me | solution 1 for Airr_8SKAEV.pow3_even_ge_81
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:49:47.256083+00:00
-- url     : https://prove2.me/submissions/edef2b47-b2c3-4eda-ada8-fdd9aadd712b

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 2) : 3 ^ (2 * s) ≥ 81 := by
  have h2 : 2 * s ≥ 4 := by omega
  have hpow : 3 ^ 4 ≤ 3 ^ (2 * s) := Nat.pow_le_pow_right (by omega) h2
  omega
