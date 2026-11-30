-- Prove2me | solution 1 for OlevskiiGram.symmetricToEuclidean_apply_eigenvectorBasis_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:43:12.363985+00:00
-- url     : https://prove2.me/submissions/cf218737-3108-4283-aae7-0a2c563ec57c

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSym : RealSymmetric A) (i : Fin (m + 1)) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (realSymmetric_isHermitian A hSym)
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
      finrank_euclideanSpace_fin
    A.toEuclideanLin (hT.eigenvectorBasis hn i) =
      (hT.eigenvalues hn i : ℝ) • hT.eigenvectorBasis hn i := by
  intro hT hn
  exact hT.apply_eigenvectorBasis hn i
end OlevskiiGram
