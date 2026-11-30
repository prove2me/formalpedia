-- Prove2me | solution 1 for OlevskiiGram.activeConstraintMaximizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:46:16.646332+00:00
-- url     : https://prove2.me/submissions/c81351c2-d917-4f48-9c42-eeb298585d1e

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
import Theorems.hex_db.hex_55.Thm_OlevskiiGram_exists_constraintPolytope_maximizer_max_active
import Theorems.hex_f9.hex_62.Thm_OlevskiiGram_activeSpanTopOfMaximalActiveMaximizer

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hcont : Continuous Φ)
    (hconv : ConvexOn ℝ (constraintPolytope a) Φ) :
    ∃ x₀ : n → ℝ,
      x₀ ∈ constraintPolytope a ∧
      (∀ x : n → ℝ, x ∈ constraintPolytope a → Φ x ≤ Φ x₀) ∧
      activeConstraintSpan a x₀ = ⊤ := by
  rcases exists_constraintPolytope_maximizer_max_active a Φ hspan hcont with
    ⟨x₀, hx₀max, hx₀card⟩
  exact ⟨x₀, hx₀max.1, hx₀max.2,
    activeSpanTopOfMaximalActiveMaximizer a Φ hspan hconv x₀ hx₀max hx₀card⟩
end OlevskiiGram
