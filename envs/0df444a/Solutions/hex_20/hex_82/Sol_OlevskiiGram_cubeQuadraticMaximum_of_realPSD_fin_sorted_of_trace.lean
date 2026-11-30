-- Prove2me | solution 1 for OlevskiiGram.cubeQuadraticMaximum_of_realPSD_fin_sorted_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:44:17.530319+00:00
-- url     : https://prove2.me/submissions/37c3a965-6edd-4e98-8ccf-138ce47fe998

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_75.hex_70.Thm_OlevskiiGram_hasPositiveEigenCoordinateData_of_realPSD_fin_sorted_of_trace
import Theorems.hex_f9.hex_03.Thm_OlevskiiGram_cubeQuadraticMaximum_from_eigenCoordinateData

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (hPSD : RealPSD A)
    (htraceSorted :
      let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (realSymmetric_isHermitian A hSym)
      let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
        finrank_euclideanSpace_fin
      A.trace = ∑ i, hT.eigenvalues hn i) :
    ∃ x : Fin (m + 1) → ℝ,
      InRealUnitCube x ∧ A.trace ≤ realQuadraticForm A x :=
  cubeQuadraticMaximum_from_eigenCoordinateData A A.trace
    (hasPositiveEigenCoordinateData_of_realPSD_fin_sorted_of_trace
      A hSym hPSD htraceSorted)
end OlevskiiGram
