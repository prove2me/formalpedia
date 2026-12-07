-- Prove2me | solution 2 for TunnellMap.orthogonalFrameExec_deterministic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:55:43.024961+00:00
-- url     : https://prove2.me/submissions/31a74bf8-b301-463b-8ff1-59c8f4144fe9

import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
set_option autoImplicit true
open TunnellMap
theorem solution (p : Triple) (hp hp' : tripleGCD p = 1) :
    orthogonalFrameExec p hp = orthogonalFrameExec p hp' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
