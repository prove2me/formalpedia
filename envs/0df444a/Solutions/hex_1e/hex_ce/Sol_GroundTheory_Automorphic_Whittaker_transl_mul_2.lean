-- Prove2me | solution 2 for GroundTheory.Automorphic.Whittaker.transl_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:21:51.067941+00:00
-- url     : https://prove2.me/submissions/767153af-01a6-46f6-abc8-ee81a6e50bce

import Mathlib
import Definitions.hex_8f.hex_c9.Def_GroundTheory_AutomorphicForms_WhittakerLSpace
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Set Topology MulAction
open scoped Pointwise
variable {X : Type*} {H : Type*} [Group H] [MulAction H X]
theorem solution (h k : H) (f : X → ℂ) : transl (h * k) f = transl h (transl k f) := by 
  ext x
  simp [transl, mul_smul]
