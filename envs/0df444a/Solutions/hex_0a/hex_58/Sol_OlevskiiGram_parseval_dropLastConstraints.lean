-- Prove2me | solution 1 for OlevskiiGram.parseval_dropLastConstraints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:35:12.319147+00:00
-- url     : https://prove2.me/submissions/c150be4b-0d3b-4d90-8430-11cd267dfade

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_c0.hex_9b.Thm_OlevskiiGram_realDot_extendByZero_dropLastConstraints
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {ι : Type*} [Fintype ι] {m : ℕ}
    (u : ι → Fin (m + 1) → ℝ)
    (hparseval : ∀ x : Fin (m + 1) → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i) :
    ∀ x : Fin m → ℝ, ∀ i,
      (∑ j, realDot x (dropLastConstraints u j) *
        dropLastConstraints u j i) = x i := by
  intro x i
  have h := hparseval (extendByZero x) i.castSucc
  simpa [dropLastConstraints, realDot_extendByZero_dropLastConstraints u x] using h
end OlevskiiGram
