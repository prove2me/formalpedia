-- Prove2me | solution 2 for H65K.Edge.restTailHi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:20.886669+00:00
-- url     : https://prove2.me/submissions/bbe581bc-2750-4763-a9fc-092aed32a5dc

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    finalHiOK ((E.pc (E.m - 1)).kk - (E.pc 0).kk) E.qlo0 E.qhi1 E.Hi = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
