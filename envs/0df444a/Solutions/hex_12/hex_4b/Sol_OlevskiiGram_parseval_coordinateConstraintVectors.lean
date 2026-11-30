-- Prove2me | solution 1 for OlevskiiGram.parseval_coordinateConstraintVectors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:43:18.420145+00:00
-- url     : https://prove2.me/submissions/10abe7a6-da35-4862-a086-da58efff3623

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] {m : ℕ}
    (v : Fin (m + 1) → d → ℝ)
    (horth : ∀ i k, realDot (v i) (v k) = if i = k then 1 else 0) :
    ∀ x : Fin (m + 1) → ℝ, ∀ i,
      (∑ j, realDot x (coordinateConstraintVectors v j) *
        coordinateConstraintVectors v j i) = x i := by
  classical
  intro x i
  calc
    (∑ j, realDot x (coordinateConstraintVectors v j) *
        coordinateConstraintVectors v j i)
        = ∑ j, ∑ k, (x k * v k j) * v i j := by
          simp [coordinateConstraintVectors, realDot, Finset.sum_mul]
    _ = ∑ k, ∑ j, (x k * v k j) * v i j := by
          rw [Finset.sum_comm]
    _ = ∑ k, x k * realDot (v k) (v i) := by
          apply Finset.sum_congr rfl
          intro k _hk
          simp [realDot, Finset.mul_sum, mul_assoc]
    _ = ∑ k, x k * (if k = i then 1 else 0) := by
          simp [horth]
    _ = x i := by
          simp
end OlevskiiGram
