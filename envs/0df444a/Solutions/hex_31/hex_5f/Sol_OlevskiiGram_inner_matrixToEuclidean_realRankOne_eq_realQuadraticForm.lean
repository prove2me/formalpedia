-- Prove2me | solution 1 for OlevskiiGram.inner_matrixToEuclidean_realRankOne_eq_realQuadraticForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:10:23.575136+00:00
-- url     : https://prove2.me/submissions/fbb81343-73e3-4305-937a-f0feef3f8653

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Theorems.hex_82.hex_f0.Thm_OlevskiiGram_inner_matrixToEuclidean_eq_trace_transpose_mul

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (q : d → ℝ) :
    inner ℝ (matrixToEuclidean A) (matrixToEuclidean (realRankOne q)) =
      realQuadraticForm A q := by
  rw [inner_matrixToEuclidean_eq_trace_transpose_mul]
  simp [realRankOne, realQuadraticForm, Matrix.trace, Matrix.mul_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  ring
end OlevskiiGram
