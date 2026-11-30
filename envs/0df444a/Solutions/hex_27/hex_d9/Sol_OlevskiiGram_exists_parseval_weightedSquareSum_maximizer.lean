-- Prove2me | solution 1 for OlevskiiGram.exists_parseval_weightedSquareSum_maximizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:52:55.926246+00:00
-- url     : https://prove2.me/submissions/cde8f472-379f-4fcc-9875-8551a7f8ad5d

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_02.hex_82.Thm_OlevskiiGram_parsevalFrame_span_top
import Theorems.hex_cc.hex_88.Thm_OlevskiiGram_parsevalFrame_active_norm_lower
import Theorems.hex_f9.hex_05.Thm_OlevskiiGram_continuous_weightedSquareSum
import Theorems.hex_08.hex_18.Thm_OlevskiiGram_convexOn_constraintPolytope_weightedSquareSum_nonneg
import Theorems.hex_2c.hex_5f.Thm_OlevskiiGram_activeConstraintMaximizer


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ)
    (hparseval : ∀ x : n → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (c : n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ w : n → ℝ,
      w ∈ constraintPolytope u ∧
      (∀ y : n → ℝ, y ∈ constraintPolytope u →
        weightedSquareSum c y ≤ weightedSquareSum c w) ∧
      activeConstraintSpan u w = ⊤ ∧
      (Fintype.card n : ℝ) ≤ realDot w w := by
  classical
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ :=
    parsevalFrame_span_top u hparseval
  rcases activeConstraintMaximizer u (weightedSquareSum c)
      hspan (continuous_weightedSquareSum c)
      (convexOn_constraintPolytope_weightedSquareSum_nonneg u c hc) with
    ⟨w, hwpoly, hwmax, hwactive⟩
  exact ⟨w, hwpoly, hwmax, hwactive,
    parsevalFrame_active_norm_lower u hparseval w hwactive⟩
end OlevskiiGram
