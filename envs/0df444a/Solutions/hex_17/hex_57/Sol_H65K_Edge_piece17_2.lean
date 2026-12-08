-- Prove2me | solution 2 for H65K.Edge.piece17
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:01.453497+00:00
-- url     : https://prove2.me/submissions/4ee966dd-d600-4c20-b7b8-6d1f6b8880d9

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 17 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
