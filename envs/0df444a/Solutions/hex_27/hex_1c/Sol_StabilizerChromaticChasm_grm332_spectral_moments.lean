-- Prove2me | solution 1 for StabilizerChromaticChasm.grm332_spectral_moments
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:51:23.562997+00:00
-- url     : https://prove2.me/submissions/072384ac-8e18-4fef-a388-fe293a739d2c

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution :
    (1 + 924 + 560 + 630 + 72 : Int) = 2187 ∧
    (1 * 560 + 924 * 20 + 560 * (-7) + 630 * (-16) + 72 * (-70) : Int) = 0 ∧
    (1 * 560 * 560 + 924 * 20 * 20 + 560 * (-7) * (-7) + 630 * (-16) * (-16) + 72 * (-70) * (-70) : Int)
      = 2187 * 560 ∧
    (1 + 560 / 70 : Nat) = 9 ∧ 70 * 8 = 560 := by
  decide
