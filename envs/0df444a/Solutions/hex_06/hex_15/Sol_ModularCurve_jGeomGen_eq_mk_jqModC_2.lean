-- Prove2me | solution 2 for ModularCurve.jGeomGen_eq_mk_jqModC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:46:39.497486+00:00
-- url     : https://prove2.me/submissions/6562f1fc-d5e7-40c5-a425-a493a1c4e958

import Mathlib
import Definitions.hex_02.hex_16.Def_ModularCurve_CharLSpecialFibreLevelNDictionary

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open ModularCurve
theorem solution (K : Type*) [Field K] (N : ℕ) [NeZero N] :
    jGeomGen K N = ⟨jqModC K, jqModC_mem K N⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
