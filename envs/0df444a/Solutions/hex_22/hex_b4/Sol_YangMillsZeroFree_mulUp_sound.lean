-- Prove2me | solution 1 for YangMillsZeroFree.mulUp_sound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:58:21.098396+00:00
-- url     : https://prove2.me/submissions/790c7b1b-51de-4a3b-b152-bb4dc49ddb2a

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution (a b : Nat) : a * b ≤ mulUp a b * S := by
  unfold mulUp S
  omega
