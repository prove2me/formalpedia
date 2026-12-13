-- Prove2me | solution 2 for TunnellMap.RecordDA.framesExec_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:18.888354+00:00
-- url     : https://prove2.me/submissions/80db0b85-50dc-4d77-8359-424e5508cacb

import Mathlib
import Definitions.hex_b6.hex_0b.Def_TunnellMap_ComputableRoster
import Definitions.hex_ab.hex_42.Def_TunnellMap_InverseByRerun
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_01.hex_82.Def_TunnellMap_ComputablePipeline
set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
theorem solution (hsq : Squarefree n) (s : BResidual n) :
    framesExec hsq s = frameExec hsq s := by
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
  | (try unfold framesExec; try unfold frameExec; first | rfl | simp_all | ring | omega | grind | aesop)
