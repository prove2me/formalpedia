-- Prove2me | solution 1 for OlevskiiGram.endpoints_are_maximizers_of_convex_combination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:51:20.442443+00:00
-- url     : https://prove2.me/submissions/bd245bfc-56f2-4116-a0ca-8361e5ad514c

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
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    {x₀ xPlus xMinus : n → ℝ} {c d : ℝ}
    (hconv : ConvexOn ℝ (constraintPolytope a) Φ)
    (hx₀max : IsConstraintPolytopeMaximizer a Φ x₀)
    (hxPlus : xPlus ∈ constraintPolytope a)
    (hxMinus : xMinus ∈ constraintPolytope a)
    (hc : 0 < c) (hd : 0 < d) (hcd : c + d = 1)
    (hcomb : x₀ = c • xPlus + d • xMinus) :
    IsConstraintPolytopeMaximizer a Φ xPlus ∧
      IsConstraintPolytopeMaximizer a Φ xMinus := by
  have hxMinus_le_combo : Φ xMinus ≤ Φ (c • xPlus + d • xMinus) := by
    rw [← hcomb]
    exact hx₀max.2 xMinus hxMinus
  have hx₀_le_xPlus : Φ x₀ ≤ Φ xPlus := by
    rw [hcomb]
    exact hconv.le_left_of_right_le' hxPlus hxMinus hc hd.le hcd hxMinus_le_combo
  have hxPlus_le_combo : Φ xPlus ≤ Φ (c • xPlus + d • xMinus) := by
    rw [← hcomb]
    exact hx₀max.2 xPlus hxPlus
  have hx₀_le_xMinus : Φ x₀ ≤ Φ xMinus := by
    rw [hcomb]
    exact hconv.le_right_of_left_le' hxPlus hxMinus hc.le hd hcd hxPlus_le_combo
  constructor
  · exact ⟨hxPlus, fun y hy => (hx₀max.2 y hy).trans hx₀_le_xPlus⟩
  · exact ⟨hxMinus, fun y hy => (hx₀max.2 y hy).trans hx₀_le_xMinus⟩
end OlevskiiGram
