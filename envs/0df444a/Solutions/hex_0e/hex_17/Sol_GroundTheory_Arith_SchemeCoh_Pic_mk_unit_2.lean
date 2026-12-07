-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.Pic.mk_unit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:05.555991+00:00
-- url     : https://prove2.me/submissions/0d005734-04f4-4c07-927c-0cb0834897f4

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
import Theorems.hex_65.hex_d9.Thm_GroundTheory_Arith_SchemeCoh_isInvertibleSheaf_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TopologicalSpace
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable (X : Scheme.{u})
variable {X}
open GroundTheory.Arith.SchemeCoh.Pic
theorem solution : mk (𝟙_ X.Modules) isInvertibleSheaf_unit = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
