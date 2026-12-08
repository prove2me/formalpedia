-- Prove2me | solution 3 for GroundTheory.Arith.SchemeCoh.overEquivalence_inverse_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:12:31.868703+00:00
-- url     : https://prove2.me/submissions/6b3eab46-dce1-4e92-95d6-6ab8119fa139

import Mathlib
import Definitions.hex_2c.hex_e6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafHOver
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_42.hex_75.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SheafHEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory Limits Opposite Abelian TopologicalSpace AlgebraicGeometry
universe w' v u
noncomputable section
variable {X : Scheme.{u}} (U : X.Opens)
theorem solution (W : U.toScheme.Opens) :
    (U.overEquivalence.inverse.obj W).left = U.ι ''ᵁ W := by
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
  | (try unfold U.overEquivalence.inverse.obj; try unfold left; first | rfl | ring | abel | norm_num | simp_all | grind)
