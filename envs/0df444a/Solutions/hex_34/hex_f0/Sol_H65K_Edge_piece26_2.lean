-- Prove2me | solution 2 for H65K.Edge.piece26
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:00.787579+00:00
-- url     : https://prove2.me/submissions/3bb388d8-902c-45e1-a43f-38faa0130f90

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 26 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
