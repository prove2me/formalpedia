-- Prove2me | solution 1 for OlevskiiGram.complexPSD_of_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:06:18.601424+00:00
-- url     : https://prove2.me/submissions/25f199bb-091c-403f-a1fa-28b42c9c9aa2

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction

set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    A.PosSemidef → ComplexPSD A := by
  intro hA x
  have hx := hA.dotProduct_mulVec_nonneg x
  have hxre := (RCLike.nonneg_iff.mp hx).1
  simpa [complexQuadraticFormRe, Matrix.dotProduct_mulVec, dotProduct, Matrix.mulVec] using hxre
end OlevskiiGram
