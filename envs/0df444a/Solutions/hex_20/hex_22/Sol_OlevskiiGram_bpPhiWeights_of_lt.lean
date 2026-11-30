-- Prove2me | solution 1 for OlevskiiGram.bpPhiWeights_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:40:48.108026+00:00
-- url     : https://prove2.me/submissions/b13b5db6-0723-4701-ad26-2fadd06bb5ef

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
    (s : ℕ → ℝ) {i m : ℕ} (hi : i < m) :
    bpPhiWeights s m ⟨i, Nat.lt_trans hi (Nat.lt_succ_self m)⟩ = s i - s m := by
  simp [bpPhiWeights, hi]
end OlevskiiGram
