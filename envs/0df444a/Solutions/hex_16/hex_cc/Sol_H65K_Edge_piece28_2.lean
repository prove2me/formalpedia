-- Prove2me | solution 2 for H65K.Edge.piece28
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:00.894816+00:00
-- url     : https://prove2.me/submissions/45d5cb50-bd57-4d81-ac5a-f6da46f75875

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 28 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
