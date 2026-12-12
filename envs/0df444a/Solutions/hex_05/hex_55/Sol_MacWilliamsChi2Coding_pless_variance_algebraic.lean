-- Prove2me | solution 1 for MacWilliamsChi2Coding.pless_variance_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:35:00.818539+00:00
-- url     : https://prove2.me/submissions/4a53f469-5bf3-4c2c-adf1-a675e65387df

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (n q A1p A2p qE1 q2E2 : Int)
    (h1 : qE1 = n * (q - 1) - A1p)
    (h2 : 2 * A2p = q2E2 + (q - 2 - 2 * n * (q - 1)) * qE1 + n * (n - 1) * ((q - 1) * (q - 1))) :
    q2E2 - qE1 * qE1 = n * (q - 1) + 2 * A2p + (q - 2) * A1p - A1p * A1p := by
  rw [h2, h1]
  grind
