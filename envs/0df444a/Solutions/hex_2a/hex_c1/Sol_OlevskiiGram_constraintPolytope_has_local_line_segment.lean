-- Prove2me | solution 1 for OlevskiiGram.constraintPolytope_has_local_line_segment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:03:39.597156+00:00
-- url     : https://prove2.me/submissions/a2b2518a-7557-449a-85c8-b9709f414fcf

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
import Theorems.hex_73.hex_02.Thm_OlevskiiGram_activeConstraint_stays_active_along_annihilating_direction
import Theorems.hex_fe.hex_fc.Thm_OlevskiiGram_inactiveConstraint_has_room

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ) (x h : n → ℝ)
    (hx : x ∈ constraintPolytope a)
    (hh : ∀ j, |realDot x (a j)| = 1 → realDot h (a j) = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t| ≤ δ → x + t • h ∈ constraintPolytope a := by
  classical
  have room :
      ∀ j : ι, ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, |t| ≤ δ → |realDot (x + t • h) (a j)| ≤ 1 := by
    intro j
    by_cases hactive : |realDot x (a j)| = 1
    · refine ⟨1, zero_lt_one, ?_⟩
      intro t _ht
      exact le_of_eq
        (activeConstraint_stays_active_along_annihilating_direction a x h hh hactive t)
    · have hinactive : |realDot x (a j)| < 1 :=
        lt_of_le_of_ne (hx j) hactive
      exact inactiveConstraint_has_room a x h (j := j) hinactive
  by_cases huniv : (Finset.univ : Finset ι).Nonempty
  · let δOf : ι → ℝ := fun j => Classical.choose (room j)
    obtain ⟨j₀, _hj₀mem, hj₀min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset ι) δOf huniv
    refine ⟨δOf j₀, ?_, ?_⟩
    · exact (Classical.choose_spec (room j₀)).1
    · intro t ht j
      have hle : |t| ≤ δOf j := by
        exact ht.trans (hj₀min j (Finset.mem_univ j))
      exact (Classical.choose_spec (room j)).2 t hle
  · refine ⟨1, zero_lt_one, ?_⟩
    intro _t _ht j
    exact False.elim (huniv ⟨j, Finset.mem_univ j⟩)
end OlevskiiGram
