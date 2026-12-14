-- Prove2me | solution 4 for H65K.Edge.restTailHi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:53.631126+00:00
-- url     : https://prove2.me/submissions/8cce5f69-d928-4b6d-b4dd-b37ce0d24ff1

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    finalHiOK ((E.pc (E.m - 1)).kk - (E.pc 0).kk) E.qlo0 E.qhi1 E.Hi = true := by
  first | rfl | decide
