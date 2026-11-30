-- Prove2me | solution 1 for OlevskiiGram.realDot_dualRepresenter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:46:51.078732+00:00
-- url     : https://prove2.me/submissions/952afe19-7e4d-4eae-97a4-8294dada52e3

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
theorem _root_.solution {ι : Type*} [Fintype ι]
    (φ : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    realDot (dualRepresenter φ) x = φ x := by
  classical
  calc
    realDot (dualRepresenter φ) x
        = ∑ i, x i * φ (Pi.single i (1 : ℝ)) := by
          simp [realDot, dualRepresenter, mul_comm]
    _ = φ (∑ i, x i • Pi.single (M := fun _ => ℝ) i (1 : ℝ)) := by
          simp [map_sum]
    _ = φ x := by
          rw [← pi_eq_sum_univ' x]
end OlevskiiGram
