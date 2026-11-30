-- Prove2me | solution 1 for OlevskiiGram.cubeQuadraticMaximum_from_diagonalBP
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:23:15.462146+00:00
-- url     : https://prove2.me/submissions/d787dade-d906-464c-95d6-08de2422c317

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_b0.hex_57.Thm_OlevskiiGram_ballProdromou_diagonal

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] (A : Matrix d d ℝ) (τ : ℝ)
    (hmodel : HasBallProdromouDiagonalModel A τ) :
    ∃ x : d → ℝ, InRealUnitCube x ∧ τ ≤ realQuadraticForm A x := by
  classical
  rcases hmodel with
    ⟨m, u, s, hparseval, hanti, hs_last, htrace, hquad⟩
  rcases ballProdromou_diagonal m u hparseval s hanti hs_last with
    ⟨w, hwpoly, hineq⟩
  let x : d → ℝ := fun j => realDot w (u j)
  refine ⟨x, ?_, ?_⟩
  · intro j
    exact hwpoly j
  · calc
      τ = ∑ i : Fin (m + 1), s i := htrace
      _ ≤ ∑ i : Fin (m + 1), s i * w i ^ 2 := hineq
      _ = realQuadraticForm A x := (hquad w).symm
end OlevskiiGram
