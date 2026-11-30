-- Prove2me | solution 1 for OlevskiiGram.realQuadraticForm_euclidean_eq_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:43:06.931818+00:00
-- url     : https://prove2.me/submissions/362e402b-3ea5-4997-b130-ba5640dfc9be

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_3c.hex_e8.Thm_OlevskiiGram_realDot_euclidean_eq_inner
import Theorems.hex_49.hex_0a.Thm_OlevskiiGram_toEuclideanLin_apply_eq_sum

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    realQuadraticForm A (fun i => x i) = inner ℝ x (A.toEuclideanLin x) := by
  calc
    realQuadraticForm A (fun i => x i)
        = ∑ i, x i * (A.toEuclideanLin x) i := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [toEuclideanLin_apply_eq_sum A x i]
    _ = realDot (fun i => x i) (fun i => (A.toEuclideanLin x) i) := by
          rfl
    _ = inner ℝ x (A.toEuclideanLin x) :=
          realDot_euclidean_eq_inner x (A.toEuclideanLin x)
end OlevskiiGram
