-- Prove2me | solution 2 for H65K.Edge.restBox1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:51:14.6615+00:00
-- url     : https://prove2.me/submissions/57eaf15b-46f8-45d9-97f7-2eed913b03fe

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    boxOK E.tn E.tq E.N (E.pc (E.m - 1)) E.D1 E.reLo1 E.reHi1 E.imLo1 E.imHi1 E.Qp1 E.Rn1 E.Rd1 E.qlo1 E.qhi1 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
