-- Prove2me | solution 3 for H65K.Edge.restBox1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:19:50.445401+00:00
-- url     : https://prove2.me/submissions/43f27cc3-14ef-40bc-9659-a6fa5a3d2be9

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    boxOK E.tn E.tq E.N (E.pc (E.m - 1)) E.D1 E.reLo1 E.reHi1 E.imLo1 E.imHi1 E.Qp1 E.Rn1 E.Rd1 E.qlo1 E.qhi1 = true := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold boxOK; try unfold E.tn; try unfold E.tq; first | rfl | ring | abel | norm_num | simp_all | grind)
