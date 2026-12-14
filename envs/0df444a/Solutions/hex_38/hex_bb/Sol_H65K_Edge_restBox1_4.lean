-- Prove2me | solution 4 for H65K.Edge.restBox1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:11.108073+00:00
-- url     : https://prove2.me/submissions/f605f9b6-76ba-49c6-aad0-43fb883239b5

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    boxOK E.tn E.tq E.N (E.pc (E.m - 1)) E.D1 E.reLo1 E.reHi1 E.imLo1 E.imHi1 E.Qp1 E.Rn1 E.Rd1 E.qlo1 E.qhi1 = true := by
  first | rfl | decide
