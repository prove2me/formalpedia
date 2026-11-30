-- Prove2me | solution 1 for OlevskiiGram.weightedSquareSum_bpPhiWeights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:58:46.304578+00:00
-- url     : https://prove2.me/submissions/3cbdcb2c-b1df-4d5f-9bfa-a280504a3b1c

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
    (s : ℕ → ℝ) (m : ℕ) (x : Fin (m + 1) → ℝ) :
    weightedSquareSum (bpPhiWeights s m) x =
      ∑ i : Fin m,
        (s i - s m) * x i.castSucc ^ 2 := by
  unfold weightedSquareSum
  rw [Fin.sum_univ_castSucc]
  simp [bpPhiWeights]
end OlevskiiGram
