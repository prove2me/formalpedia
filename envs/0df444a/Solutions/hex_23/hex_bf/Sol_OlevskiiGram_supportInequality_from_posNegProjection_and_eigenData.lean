-- Prove2me | solution 1 for OlevskiiGram.supportInequality_from_posNegProjection_and_eigenData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:52:33.251751+00:00
-- url     : https://prove2.me/submissions/3b23fa02-21a5-42bb-b9b1-fac3c77d25ba

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_e9.hex_54.Thm_OlevskiiGram_supportInequality_from_eigenCoordinateData
import Theorems.hex_55.hex_57.Thm_OlevskiiGram_hasPositivePartSupportFunction_of_posNegProjection


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (A Apos Aneg Ppos : Matrix d d ℝ)
    (hAeq : A = Apos - Aneg)
    (hAposSym : RealSymmetric Apos) (hAnegSym : RealSymmetric Aneg)
    (hAposPSD : RealPSD Apos) (hAnegPSD : RealPSD Aneg)
    (hPposSym : RealSymmetric Ppos)
    (hPposBetween : RealLoewnerBetweenZeroAndOne Ppos)
    (hApos_mul_Ppos : Apos * Ppos = Apos)
    (hAneg_mul_Ppos : Aneg * Ppos = 0)
    (hdata : HasPositiveEigenCoordinateData A Apos.trace) :
    ∃ x : d → ℝ,
      InRealUnitCube x ∧
      ∀ G : Matrix d d ℝ,
        RealSymmetric G → RealLoewnerBetweenZeroAndOne G →
          (A * G).trace ≤ realQuadraticForm A x := by
  exact supportInequality_from_eigenCoordinateData A Apos
    (hasPositivePartSupportFunction_of_posNegProjection
      A Apos Aneg Ppos hAeq hAposSym hAnegSym hAposPSD hAnegPSD
      hPposSym hPposBetween hApos_mul_Ppos hAneg_mul_Ppos)
    hdata
end OlevskiiGram
