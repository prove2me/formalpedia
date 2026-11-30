-- Prove2me | solution 1 for OlevskiiGram.hasPositiveEigenCoordinateData_of_realPSD_fin_sorted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:05:21.262686+00:00
-- url     : https://prove2.me/submissions/1c137550-9ca2-492e-b393-c037c984c616

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_50.hex_6e.Thm_OlevskiiGram_symmetricToEuclidean_trace_eq_sum_eigenvalues_fin
import Theorems.hex_75.hex_70.Thm_OlevskiiGram_hasPositiveEigenCoordinateData_of_realPSD_fin_sorted_of_trace

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (hPSD : RealPSD A) :
    HasPositiveEigenCoordinateData A A.trace :=
  hasPositiveEigenCoordinateData_of_realPSD_fin_sorted_of_trace A hSym hPSD
    (symmetricToEuclidean_trace_eq_sum_eigenvalues_fin A hSym)
end OlevskiiGram
