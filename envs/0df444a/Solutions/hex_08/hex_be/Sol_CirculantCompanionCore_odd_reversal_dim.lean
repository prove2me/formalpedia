-- Prove2me | solution 1 for CirculantCompanionCore.odd_reversal_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:37:49.384399+00:00
-- url     : https://prove2.me/submissions/cbe5a4c1-6e35-4286-bbe8-111e9707d9cb

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (m : Nat) :
    1 + m + m = 2 * m + 1 := by
  omega
