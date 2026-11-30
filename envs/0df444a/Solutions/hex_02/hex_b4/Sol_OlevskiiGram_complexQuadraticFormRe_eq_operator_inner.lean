-- Prove2me | solution 1 for OlevskiiGram.complexQuadraticFormRe_eq_operator_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:07:04.682656+00:00
-- url     : https://prove2.me/submissions/d83da9d8-5da6-44f9-b2a3-16bfb3314e5c

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction

set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    complexQuadraticFormRe A x =
      Complex.re (inner ℂ (WithLp.toLp 2 x)
        (matrixL2Operator A (WithLp.toLp 2 x))) := by
  simp [complexQuadraticFormRe, matrixL2Operator, EuclideanSpace.inner_toLp_toLp,
    dotProduct, Matrix.mulVec, mul_comm]
end OlevskiiGram
