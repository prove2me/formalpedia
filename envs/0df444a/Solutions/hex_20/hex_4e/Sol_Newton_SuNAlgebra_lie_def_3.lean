-- Prove2me | solution 3 for Newton.SuNAlgebra.lie_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:37.217071+00:00
-- url     : https://prove2.me/submissions/d8df5654-1391-4b4f-8434-b30ab882f90f

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Definitions.hex_5b.hex_3c.Def_Newton_Gauge_LieAlgebra
set_option autoImplicit false
open Matrix
open Newton
variable {N : ℕ}
theorem solution (A B : SuNAlgebra N) :
    (⁅A, B⁆ : SuNAlgebra N).matrix = A.matrix * B.matrix - B.matrix * A.matrix := by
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
  | (try unfold SuNAlgebra; try unfold matrix; try unfold A.matrix; first | rfl | simp_all | ring | omega | grind | aesop)
