-- Prove2me | solution 1 for OlevskiiGram.trace_posPart_eq_sum_posPart_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:22:45.253723+00:00
-- url     : https://prove2.me/submissions/3f4ecb05-87d2-4b6f-8dc8-502402c35849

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
import Theorems.hex_d9.hex_8b.Thm_OlevskiiGram_trace_cfc_eq_sum_eigenvalues
import Theorems.hex_52.hex_c5.Thm_OlevskiiGram_posPart_eq_cfc_posPart

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    (A⁺).trace = ∑ i, (hA.eigenvalues i)⁺ := by
  rw [posPart_eq_cfc_posPart A hA]
  exact trace_cfc_eq_sum_eigenvalues A hA (fun x : ℝ => x⁺)
end OlevskiiGram
