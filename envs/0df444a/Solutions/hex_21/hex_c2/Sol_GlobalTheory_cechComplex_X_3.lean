-- Prove2me | solution 3 for GlobalTheory.cechComplex_X
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:59.83214+00:00
-- url     : https://prove2.me/submissions/ff76c3f8-7466-48ee-b359-5e8e811e7995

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
theorem solution (A : Cube.{v} ι R) (p : ℕ) :
    (cechComplex A).X p = ModuleCat.of R (Cube.Term A (p + 1)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
