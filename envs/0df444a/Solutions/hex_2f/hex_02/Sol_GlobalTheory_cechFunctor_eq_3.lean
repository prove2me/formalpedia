-- Prove2me | solution 3 for GlobalTheory.cechFunctor_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:05.089659+00:00
-- url     : https://prove2.me/submissions/c59283a8-74d3-4adf-b109-a87d4fa6558f

import Mathlib
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
universe v v' u u'
open GlobalTheory
variable {ι : Type} [LinearOrder ι] {R : Type u} [Ring R]
theorem solution : cechFunctor.{v} ι R = cubeFunctor ι R ⋙ CochainComplex.truncate := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
