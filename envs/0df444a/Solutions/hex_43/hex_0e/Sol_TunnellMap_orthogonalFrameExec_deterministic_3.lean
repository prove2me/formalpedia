-- Prove2me | solution 3 for TunnellMap.orthogonalFrameExec_deterministic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:55:01.054402+00:00
-- url     : https://prove2.me/submissions/b93d71ec-0b9f-43e5-a88f-f453661e5183

import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
set_option autoImplicit true
open TunnellMap
theorem solution (p : Triple) (hp hp' : tripleGCD p = 1) :
    orthogonalFrameExec p hp = orthogonalFrameExec p hp' := by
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
  | (try unfold orthogonalFrameExec; first | rfl | ring | abel | norm_num | simp_all | grind)
