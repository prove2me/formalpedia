-- Prove2me | solution 4 for GlobalTheory.cechFunctor_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:28.241857+00:00
-- url     : https://prove2.me/submissions/41d5999b-d13d-4a68-a314-1b5c255aa52a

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
  | (try unfold cechFunctor; try unfold cubeFunctor; try unfold CochainComplex.truncate; first | rfl | ring | abel | norm_num | simp_all | grind)
