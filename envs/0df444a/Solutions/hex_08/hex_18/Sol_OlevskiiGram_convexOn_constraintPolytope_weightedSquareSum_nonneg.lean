-- Prove2me | solution 1 for OlevskiiGram.convexOn_constraintPolytope_weightedSquareSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:33:47.598021+00:00
-- url     : https://prove2.me/submissions/ae58a0b2-6d75-4d8d-82e9-339dee7ee97d

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_10.hex_56.Thm_OlevskiiGram_convexOn_weightedSquareSum_nonneg
import Theorems.hex_b7.hex_a2.Thm_OlevskiiGram_constraintPolytope_convex


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ) (c : n → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    ConvexOn ℝ (constraintPolytope u) (weightedSquareSum c) :=
  (convexOn_weightedSquareSum_nonneg c hc).subset
    (Set.subset_univ _) (constraintPolytope_convex u)
end OlevskiiGram
