-- Prove2me | solution 1 for SignedBrouwerCore.cert_sharp_rational_constants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:39:37.994064+00:00
-- url     : https://prove2.me/submissions/4c83cc9b-a197-4e9a-aedd-c436709cb32e

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem solution :
    (3 ^ 3 * 7 ^ 4 < 128 * 8 ^ 3) ∧
    (59 ^ 3 * 128 < 27 * 100 ^ 3) ∧
    (27 * 5 ^ 3 < 128 * 3 ^ 3) ∧
    (27 * 25 * 4 ^ 3 < 128 * 7 ^ 3) ∧
    (2 * 6 * 5 ^ 3 - 6 ^ 4 = 204 ∧ 204 * 25 > 4 * 1250) ∧
    (2 * 156 ^ 3 < 4 * 125 ^ 3) := by
  decide
