-- Prove2me | solution 1 for OlevskiiGram.continuous_matrixToEuclidean_realRankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:59:57.413992+00:00
-- url     : https://prove2.me/submissions/28fcb451-9001-4237-95bd-401e9a592adb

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
    {d : Type*} [Fintype d] :
    Continuous (fun q : d → ℝ => matrixToEuclidean (realRankOne q)) := by
  unfold matrixToEuclidean realRankOne
  apply (PiLp.continuous_toLp 2 (fun _ : d × d => ℝ)).comp
  apply continuous_pi
  intro ij
  exact (continuous_apply (Prod.fst ij)).mul
    (continuous_apply (Prod.snd ij))
end OlevskiiGram
