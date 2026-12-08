-- Prove2me | solution 3 for ModularCurve.jGeomGen_eq_mk_jqModC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:52.521507+00:00
-- url     : https://prove2.me/submissions/ea9756ad-b289-4bc6-b729-6aa763c50655

import Mathlib
import Definitions.hex_02.hex_16.Def_ModularCurve_CharLSpecialFibreLevelNDictionary

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open ModularCurve
theorem solution (K : Type*) [Field K] (N : ℕ) [NeZero N] :
    jGeomGen K N = ⟨jqModC K, jqModC_mem K N⟩ := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold jGeomGen; try unfold jqModC; try unfold jqModC_mem; first | rfl | omega | ring | norm_num | simp_all | grind)
