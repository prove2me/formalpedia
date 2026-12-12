-- Prove2me | solution 1 for LovaszTriangleFree.cr_right_distrib
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:41:43.651144+00:00
-- url     : https://prove2.me/submissions/d9c26d98-99f6-453d-a942-2a44d8b8f66f

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution {R : Type} (C : CommRingLite R) (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm (C.add a b) c, C.left_distrib, C.mul_comm c a, C.mul_comm c b]