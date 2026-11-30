-- Prove2me | solution 1 for OlevskiiGram.cubeQuadraticMaximum_of_realPSD_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:43:56.757453+00:00
-- url     : https://prove2.me/submissions/942a31e1-767f-4712-9257-a7ae81c1e7f8

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_ac.hex_00.Thm_OlevskiiGram_hasPositiveEigenCoordinateData_of_realPSD_fin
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
    (hantiEig : Antitone (realSymmetric_isHermitian A hSym).eigenvalues) :
    ∃ x : Fin (m + 1) → ℝ,
      InRealUnitCube x ∧ A.trace ≤ realQuadraticForm A x :=
  cubeQuadraticMaximum_from_eigenCoordinateData A A.trace
    (hasPositiveEigenCoordinateData_of_realPSD_fin A hSym hPSD hantiEig)
end OlevskiiGram
