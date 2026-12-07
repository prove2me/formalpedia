-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.NormalizationBaseChange.algEquivRingHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:14.859567+00:00
-- url     : https://prove2.me/submissions/b104a215-57ba-40f6-ab4c-738929f21fd3

import Mathlib.AlgebraicGeometry.Pullbacks
import Definitions.hex_3d.hex_28.Def_QEC_Coding_AlgebraicGeometry_Schemes_NormalizationBaseChange
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.NormalizationBaseChange
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B]
theorem solution (e : A ≃ₐ[R] B) (x : A) : e.toRingHom x = e x := by 
  rfl
