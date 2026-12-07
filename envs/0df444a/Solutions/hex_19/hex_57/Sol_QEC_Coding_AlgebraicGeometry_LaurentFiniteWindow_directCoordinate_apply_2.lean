-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.LaurentFiniteWindow.directCoordinate_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:15.071382+00:00
-- url     : https://prove2.me/submissions/f7b7f3f7-deb9-4ace-9ba9-23dd4c857557

import Mathlib
import Definitions.hex_54.hex_c7.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_LaurentFiniteWindow
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.LaurentFiniteWindow
open scoped Polynomial Pointwise
variable (k : Type*) [Field k]
theorem solution (p : k[X]) :
    directCoordinate k p = p.toLaurent := by 
  rfl
