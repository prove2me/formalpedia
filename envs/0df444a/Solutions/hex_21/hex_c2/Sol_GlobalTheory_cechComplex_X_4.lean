-- Prove2me | solution 4 for GlobalTheory.cechComplex_X
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:57.449324+00:00
-- url     : https://prove2.me/submissions/00abdae3-bef9-42ff-9e52-dc5d36edec21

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
  | (try unfold cechComplex; try unfold ModuleCat.of; try unfold Cube.Term; first | rfl | omega | ring | norm_num | simp_all | grind)
