-- Prove2me | solution 2 for H65K.Edge.piece23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:01.075683+00:00
-- url     : https://prove2.me/submissions/5b36ce17-35c7-43b7-97d2-1d00c736a59f

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 23 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
