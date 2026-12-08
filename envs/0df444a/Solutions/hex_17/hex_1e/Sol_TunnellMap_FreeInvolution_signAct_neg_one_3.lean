-- Prove2me | solution 3 for TunnellMap.FreeInvolution.signAct_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:27:00.773648+00:00
-- url     : https://prove2.me/submissions/f5dcb775-71d9-4551-8bfb-99d94226e2a0

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
open TunnellMap.FreeInvolution
variable {X : Type*} (I : FreeInvolution X)
theorem solution (x : X) : I.signAct (-1) x = I.neg x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold I.signAct; try unfold I.neg; first | rfl | simp_all | ring | omega | grind | aesop)
