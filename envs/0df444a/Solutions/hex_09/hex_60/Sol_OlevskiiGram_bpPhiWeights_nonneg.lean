-- Prove2me | solution 1 for OlevskiiGram.bpPhiWeights_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:28:57.413607+00:00
-- url     : https://prove2.me/submissions/1eff1263-bdba-4205-90c2-bf8cb262896e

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
    (s : ℕ → ℝ) (m : ℕ)
    (hmono : ∀ i : ℕ, i < m → s m ≤ s i) :
    ∀ i, 0 ≤ bpPhiWeights s m i := by
  intro i
  by_cases hi : (i : ℕ) < m
  · simp [bpPhiWeights, hi, sub_nonneg.mpr (hmono i hi)]
  · simp [bpPhiWeights, hi]
end OlevskiiGram
