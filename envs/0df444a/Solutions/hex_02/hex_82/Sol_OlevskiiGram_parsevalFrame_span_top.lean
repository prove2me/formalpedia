-- Prove2me | solution 1 for OlevskiiGram.parsevalFrame_span_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:50:18.960157+00:00
-- url     : https://prove2.me/submissions/32e3d8ae-fb2a-4c3c-9e25-78dba58ecd46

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
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ)
    (hparseval : ∀ x : n → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i) :
    Submodule.span ℝ (Set.range u) = ⊤ := by
  apply le_antisymm le_top
  intro x _hx
  have hxsum : (∑ j, realDot x (u j) • u j) = x := by
    ext i
    simpa [Pi.smul_apply] using hparseval x i
  rw [← hxsum]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
end OlevskiiGram
