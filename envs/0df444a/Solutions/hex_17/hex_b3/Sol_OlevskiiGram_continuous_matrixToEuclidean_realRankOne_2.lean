-- Prove2me | solution 2 for OlevskiiGram.continuous_matrixToEuclidean_realRankOne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:40:12.869982+00:00
-- url     : https://prove2.me/submissions/bf9d7f98-b00a-4a78-b00d-66bf033f3026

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
set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
theorem solution
    {d : Type*} [Fintype d] :
    Continuous (fun q : d → ℝ => matrixToEuclidean (realRankOne q)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold matrixToEuclidean; try unfold realRankOne; first | fun_prop | continuity | measurability | simp_all | aesop)
