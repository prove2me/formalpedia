-- Prove2me | solution 2 for Miyadera2026.matA_cube
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:53:06.319539+00:00
-- url     : https://prove2.me/submissions/525cd0cb-86b4-4b4a-9619-353104c920ba

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
set_option autoImplicit false
open Miyadera2026 Matrix

theorem solution :
    matA ^ 2 = !![0, 1; -1, -1] ∧ matA ^ 3 = 1 ∧
      matA.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  constructor
  · decide
  constructor
  · decide
  · norm_num [Matrix.charpoly_fin_two, matA]
