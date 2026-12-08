-- Prove2me | solution 2 for H65K.Edge.piece40
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:00.130915+00:00
-- url     : https://prove2.me/submissions/a4706516-24fd-461c-8eb7-756cfe467d4c

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 40 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
