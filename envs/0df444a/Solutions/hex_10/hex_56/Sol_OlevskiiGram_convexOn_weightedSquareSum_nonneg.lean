-- Prove2me | solution 1 for OlevskiiGram.convexOn_weightedSquareSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:27:28.87314+00:00
-- url     : https://prove2.me/submissions/7747a2ba-d62f-4581-adc7-9cf43e894e38

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] (c : n → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    ConvexOn ℝ Set.univ (weightedSquareSum c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _hx y _hy a b ha hb hab
  unfold weightedSquareSum
  calc
    (∑ i, c i * (a • x + b • y) i ^ 2)
        ≤ ∑ i, (a * (c i * x i ^ 2) + b * (c i * y i ^ 2)) := by
          apply Finset.sum_le_sum
          intro i _hi
          have hsq :
              (a * x i + b * y i) ^ 2 ≤ a * x i ^ 2 + b * y i ^ 2 := by
            have hnonneg : 0 ≤ a * b * (x i - y i) ^ 2 :=
              mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
            nlinarith
          change c i * (a * x i + b * y i) ^ 2 ≤
            a * (c i * x i ^ 2) + b * (c i * y i ^ 2)
          calc
            c i * (a * x i + b * y i) ^ 2
                ≤ c i * (a * x i ^ 2 + b * y i ^ 2) :=
                  mul_le_mul_of_nonneg_left hsq (hc i)
            _ = a * (c i * x i ^ 2) + b * (c i * y i ^ 2) := by
                  ring
    _ = a * (∑ i, c i * x i ^ 2) + b * (∑ i, c i * y i ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
end OlevskiiGram
