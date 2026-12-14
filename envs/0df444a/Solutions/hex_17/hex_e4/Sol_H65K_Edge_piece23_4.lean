-- Prove2me | solution 4 for H65K.Edge.piece23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:08:20.859688+00:00
-- url     : https://prove2.me/submissions/b66e9d62-7e2c-436a-8dab-b80ff243bde1

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    H11K.pieceJ E 23 = true := by
  first | rfl | decide
