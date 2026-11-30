-- Prove2me | solution 1 for OlevskiiGram.activePerturbationContradiction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:24:28.025882+00:00
-- url     : https://prove2.me/submissions/05ef5c5e-168a-4fa4-8f7a-9c31dae1050c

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
import Theorems.hex_2a.hex_c1.Thm_OlevskiiGram_constraintPolytope_has_local_line_segment
import Theorems.hex_cc.hex_01.Thm_OlevskiiGram_activeEndpointContradiction

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hconv : ConvexOn ℝ (constraintPolytope a) Φ)
    (x₀ : n → ℝ) :
    IsConstraintPolytopeMaximizer a Φ x₀ →
    (∀ x : n → ℝ,
      IsConstraintPolytopeMaximizer a Φ x →
        activeConstraintCount a x ≤ activeConstraintCount a x₀) →
    activeConstraintSpan a x₀ ≠ ⊤ →
    (h : n → ℝ) →
    h ≠ 0 →
    (∀ j, |realDot x₀ (a j)| = 1 → realDot h (a j) = 0) →
    False := by
  intro hx₀max hx₀card hproper h hhne hhortho
  rcases constraintPolytope_has_local_line_segment a x₀ h hx₀max.1 hhortho with
    ⟨δ, hδpos, hlocal⟩
  exact activeEndpointContradiction a Φ hspan hconv x₀
    hx₀max hx₀card hproper h hhne hhortho δ hδpos hlocal
end OlevskiiGram
