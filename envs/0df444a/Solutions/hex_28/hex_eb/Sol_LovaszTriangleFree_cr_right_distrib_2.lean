-- Prove2me | solution 2 for LovaszTriangleFree.cr_right_distrib
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:44:24.51021+00:00
-- url     : https://prove2.me/submissions/c46a26ae-8a34-4062-ad3e-8b433a8df924

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution {R : Type} (C : CommRingLite R) (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
