-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.constantUnitMatrix_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:18.030029+00:00
-- url     : https://prove2.me/submissions/07be5bd8-31e3-456f-9fd7-0002a5957aa7

import Definitions.hex_89.hex_56.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_Arithmetic
import Mathlib.LinearAlgebra.Matrix.Notation
import Definitions.hex_69.hex_a6.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicAlgebra
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups RatFunc
theorem solution (P : BasePrime) (r : Rank)
    (u : Units (ConstantExtension P r)) :
    (constantUnitMatrix P r u :
      Matrix (Fin r.matrixRank) (Fin r.matrixRank)
        (SplittingFunctionField P r)) = constantMatrix P r u := by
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
  | (try unfold r.matrixRank; try unfold SplittingFunctionField; try unfold constantMatrix; first | rfl | simp_all | ring | omega | grind | aesop)
