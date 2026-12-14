-- Prove2me | solution 4 for H65K.Edge.piece21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:08:20.909463+00:00
-- url     : https://prove2.me/submissions/c6e61c57-0e0e-45ee-abd1-64e39f38b78c

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    H11K.pieceJ E 21 = true := by
  first | rfl | decide
