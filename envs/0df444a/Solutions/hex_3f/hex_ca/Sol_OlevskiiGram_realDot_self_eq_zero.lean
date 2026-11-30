-- Prove2me | solution 1 for OlevskiiGram.realDot_self_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:46:43.453253+00:00
-- url     : https://prove2.me/submissions/c056b436-01e4-4723-a1c9-184bc15a326d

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
theorem _root_.solution {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    realDot x x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    funext i
    exact (Finset.sum_mul_self_eq_zero_iff Finset.univ x).mp
      (by simpa [realDot] using hx) i (Finset.mem_univ i)
  · intro hx
    simp [hx, realDot]
end OlevskiiGram
