-- Prove2me | solution 1 for NDLSpread.cert_spread_constants_and_finite_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:19:05.908789+00:00
-- url     : https://prove2.me/submissions/4a5dd62a-c6b9-4445-ba8b-ca11cc865184

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem solution :
    -- (1 + 2*sqrt(2))/3 in (1.276142, 1.276143) < 4/3 = 1.333333...
    (3 * 1276142 - 1000000) ^ 2 < 8 * 1000000 ^ 2 ∧
    8 * 1000000 ^ 2 < (3 * 1276143 - 1000000) ^ 2 ∧
    -- Diameter-3 Kantorovich circle sqrt(2/3) < 5/6 (exact: 2/3 = 24/36 < 25/36)
    2 * 36 < 3 * 25 ∧
    -- n=3..6 exact diameter-2 max spreads <= 1/2: 1/3, 1/2, 7/15, 10/21
    2 * 1 < 3 ∧
    2 * 1 = 2 ∧
    2 * 7 < 15 ∧
    2 * 10 < 21 ∧
    -- G_7 = I_3 v (K_2 U K_2): 11/8 - 7/8 = 1/2; G_10 = I_4 v (K_3 U K_3): 4/3 - 5/6 = 1/2
    2 * (11 - 7) = 8 ∧
    2 * (8 - 5) = 6 := by
  decide
