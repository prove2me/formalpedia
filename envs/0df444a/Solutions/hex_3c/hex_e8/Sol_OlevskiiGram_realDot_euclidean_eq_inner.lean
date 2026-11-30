-- Prove2me | solution 1 for OlevskiiGram.realDot_euclidean_eq_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:01:14.974048+00:00
-- url     : https://prove2.me/submissions/bcf5751f-12c4-4639-bd9e-3c7fd91038de

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {d : Type*} [Fintype d]
    (x y : EuclideanSpace ℝ d) :
    realDot (fun i => x i) (fun i => y i) = inner ℝ x y := by
  simp [realDot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
end OlevskiiGram
