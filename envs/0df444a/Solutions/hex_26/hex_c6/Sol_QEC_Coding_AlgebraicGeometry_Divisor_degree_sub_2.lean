-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.Divisor.degree_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:09.507634+00:00
-- url     : https://prove2.me/submissions/54ad96c4-5972-4dda-91d3-8bb26c5f18c3

import Mathlib.Data.Finsupp.Weight
import Definitions.hex_48.hex_29.Def_QEC_Coding_AlgebraicGeometry_Divisors_Divisor
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped BigOperators
open QEC.Coding.AlgebraicGeometry.Divisor
variable {P : Type*}
theorem solution (degreeOf : P → ℕ) (D E : Divisor P) :
    degree degreeOf (D - E) = degree degreeOf D - degree degreeOf E := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
