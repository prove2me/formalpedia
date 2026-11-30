-- Prove2me | solution 1 for OlevskiiGram.activeConstraintCount_lt_of_old_active_and_new
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:52:10.931134+00:00
-- url     : https://prove2.me/submissions/4f111d92-3026-4dd3-b8a7-9093d4f046da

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
import Theorems.hex_70.hex_fb.Thm_OlevskiiGram_mem_activeConstraintIndexSet_iff
import Theorems.hex_fb.hex_99.Thm_OlevskiiGram_activeConstraintCount_lt_of_subset_and_new

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x y : n → ℝ) {jNew : ι}
    (hold : ∀ j, |realDot x (a j)| = 1 → |realDot y (a j)| = 1)
    (hjOldInactive : |realDot x (a jNew)| ≠ 1)
    (hjNewActive : |realDot y (a jNew)| = 1) :
    activeConstraintCount a x < activeConstraintCount a y := by
  classical
  apply activeConstraintCount_lt_of_subset_and_new a x y
  · intro j hj
    rw [mem_activeConstraintIndexSet_iff] at hj ⊢
    exact hold j hj
  · rw [mem_activeConstraintIndexSet_iff]
    exact hjOldInactive
  · rw [mem_activeConstraintIndexSet_iff]
    exact hjNewActive
end OlevskiiGram
