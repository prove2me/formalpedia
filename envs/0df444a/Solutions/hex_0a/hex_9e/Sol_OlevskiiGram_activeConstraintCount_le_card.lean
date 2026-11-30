-- Prove2me | solution 1 for OlevskiiGram.activeConstraintCount_le_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:50:48.379437+00:00
-- url     : https://prove2.me/submissions/64d8ff37-9e9b-4664-ba3f-eb1811235ca8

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
    (a : ι → n → ℝ) (x : n → ℝ) :
    activeConstraintCount a x ≤ Fintype.card ι := by
  classical
  calc
    activeConstraintCount a x
        = ((Finset.univ : Finset ι).filter
            (fun j => |realDot x (a j)| = 1)).card := by
          simp [activeConstraintCount, activeConstraintIndexSet]
    _ ≤ (Finset.univ : Finset ι).card := Finset.card_filter_le _ _
    _ = Fintype.card ι := Finset.card_univ
end OlevskiiGram
