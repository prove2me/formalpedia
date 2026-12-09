-- Prove2me | solution 1 for StabilizerChromaticChasm.complex_flat3_spectral_moments
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:50:33.952314+00:00
-- url     : https://prove2.me/submissions/179a9741-7ca6-4cd1-b290-738800413ea0

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution :
    (1 + 21 + 7 + 7 + 168 + 168 + 56 + 28 + 56 : Int) = 512 ∧
    (1 * 161 + 21 * 25 + 7 * 17 + 7 * 9 + 168 * 5 + 168 * 1
      + 56 * (-3) + 28 * (-15) + 56 * (-23) : Int) = 0 ∧
    (1 * 161 * 161 + 21 * 25 * 25 + 7 * 17 * 17 + 7 * 9 * 9 + 168 * 5 * 5 + 168 * 1 * 1
      + 56 * (-3) * (-3) + 28 * (-15) * (-15) + 56 * (-23) * (-23) : Int) = 512 * 161 ∧
    (1 + 161 / 23 : Nat) = 8 ∧ 23 * 7 = 161 := by
  decide
