-- Prove2me | solution 4 for QEC.Coding.AlgebraicGeometry.NormalizationBaseChange.algEquivRingHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:59.236768+00:00
-- url     : https://prove2.me/submissions/53444672-1b3c-4cad-8759-af6fc089795c

import Mathlib.AlgebraicGeometry.Pullbacks
import Definitions.hex_3d.hex_28.Def_QEC_Coding_AlgebraicGeometry_Schemes_NormalizationBaseChange
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.NormalizationBaseChange
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B]
theorem solution (e : A ≃ₐ[R] B) (x : A) : e.toRingHom x = e x := by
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
  | (try unfold e.toRingHom; first | rfl | simp_all | ring | omega | grind | aesop)
