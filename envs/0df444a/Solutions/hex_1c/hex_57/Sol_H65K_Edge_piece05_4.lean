-- Prove2me | solution 4 for H65K.Edge.piece05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:00:58.095361+00:00
-- url     : https://prove2.me/submissions/8752acfc-fc4d-4d3e-9f6d-0863db035605

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    H11K.pieceJ E 5 = true := by
  first | rfl | decide
