-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.Divisor.degree_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:48.584849+00:00
-- url     : https://prove2.me/submissions/96d80d0b-e751-4121-a7fd-4f58f587ae6f

import Mathlib.Data.Finsupp.Weight
import Definitions.hex_48.hex_29.Def_QEC_Coding_AlgebraicGeometry_Divisors_Divisor
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped BigOperators
open QEC.Coding.AlgebraicGeometry.Divisor
variable {P : Type*}
theorem solution (degreeOf : P → ℕ) : degree degreeOf (0 : Divisor P) = 0 := by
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
  | (try unfold Divisor; first | rfl | simp_all | ring | omega | grind | aesop)
