-- Prove2me | solution 3 for H65K.Edge.restTailHi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:03:46.92785+00:00
-- url     : https://prove2.me/submissions/f0f870fe-0286-42f8-a35f-2d2992c74ff2

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge
theorem solution :
    finalHiOK ((E.pc (E.m - 1)).kk - (E.pc 0).kk) E.qlo0 E.qhi1 E.Hi = true := by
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
  | (try unfold finalHiOK; try unfold E.pc; try unfold E.m; first | rfl | ring | abel | norm_num | simp_all | grind)
