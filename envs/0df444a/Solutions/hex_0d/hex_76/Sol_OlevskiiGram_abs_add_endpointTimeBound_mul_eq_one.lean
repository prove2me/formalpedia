-- Prove2me | solution 1 for OlevskiiGram.abs_add_endpointTimeBound_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:57:22.54226+00:00
-- url     : https://prove2.me/submissions/468cdaba-213a-49cd-a561-dd8ecf9cee65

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
theorem _root_.solution {u v : ℝ} (hv : v ≠ 0) :
    |u + endpointTimeBound u v * v| = 1 := by
  by_cases hvpos : 0 < v
  · have hvne : v ≠ 0 := ne_of_gt hvpos
    simp [endpointTimeBound, hvpos, div_mul_cancel₀ (1 - u) hvne]
  · have hvneg : v < 0 := lt_of_le_of_ne (le_of_not_gt hvpos) hv
    have hvne : v ≠ 0 := ne_of_lt hvneg
    simp [endpointTimeBound, hvpos, div_mul_cancel₀ (-1 - u) hvne]
end OlevskiiGram
