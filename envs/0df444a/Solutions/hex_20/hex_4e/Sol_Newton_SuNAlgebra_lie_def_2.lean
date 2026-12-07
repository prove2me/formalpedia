-- Prove2me | solution 2 for Newton.SuNAlgebra.lie_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:53.366508+00:00
-- url     : https://prove2.me/submissions/f39a1fdc-4261-4ddd-8bd9-143dd48a9f85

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
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
