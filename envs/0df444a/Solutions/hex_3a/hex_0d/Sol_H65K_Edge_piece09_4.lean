-- Prove2me | solution 4 for H65K.Edge.piece09
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:00:58.132988+00:00
-- url     : https://prove2.me/submissions/c745da69-cf9b-4275-8853-9fccb8ff2a0c

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    H11K.pieceJ E 9 = true := by
  first | rfl | decide
