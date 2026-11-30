-- Prove2me | solution 1 for OlevskiiGram.exists_constraintPolytope_maximizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:08:14.87527+00:00
-- url     : https://prove2.me/submissions/c479f106-f6ed-4c00-92ba-7b5cb18ac4a0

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
import Theorems.hex_44.hex_f8.Thm_OlevskiiGram_constraintPolytope_zero_mem
import Theorems.hex_20.hex_c7.Thm_OlevskiiGram_constraintPolytope_isCompact

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (Φ : (n → ℝ) → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (hcont : Continuous Φ) :
    ∃ x₀ : n → ℝ,
      x₀ ∈ constraintPolytope a ∧
      ∀ x : n → ℝ, x ∈ constraintPolytope a → Φ x ≤ Φ x₀ := by
  rcases (constraintPolytope_isCompact a hspan).exists_isMaxOn
      ⟨0, constraintPolytope_zero_mem a⟩ hcont.continuousOn with
    ⟨x₀, hx₀, hmax⟩
  exact ⟨x₀, hx₀, fun x hx => hmax hx⟩
end OlevskiiGram
