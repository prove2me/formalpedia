-- Prove2me | solution 2 for H65K.Edge.piece04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:54:59.548493+00:00
-- url     : https://prove2.me/submissions/7dd42f0a-09f9-40af-ac2b-f15aaa16254c

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    H11K.pieceJ E 4 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
