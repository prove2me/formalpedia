-- Prove2me | solution 1 for OlevskiiGram.constraintPolytope_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:01:26.998131+00:00
-- url     : https://prove2.me/submissions/c7a42893-1039-4da3-b4cf-8f65c4442852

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
import Theorems.hex_0d.hex_c1.Thm_OlevskiiGram_constraintPolytope_isClosed
import Theorems.hex_b7.hex_fa.Thm_OlevskiiGram_constraintPolytope_isBounded

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤) :
    IsCompact (constraintPolytope a) :=
  Metric.isCompact_of_isClosed_isBounded
    (constraintPolytope_isClosed a)
    (constraintPolytope_isBounded a hspan)
end OlevskiiGram
