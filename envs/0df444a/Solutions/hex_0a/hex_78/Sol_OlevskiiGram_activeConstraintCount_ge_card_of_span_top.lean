-- Prove2me | solution 1 for OlevskiiGram.activeConstraintCount_ge_card_of_span_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:23:01.05455+00:00
-- url     : https://prove2.me/submissions/d3065b5c-9e06-4014-aaa1-c39e5501bc11

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_70.hex_fb.Thm_OlevskiiGram_mem_activeConstraintIndexSet_iff


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ) (x : n → ℝ)
    (hspan : activeConstraintSpan u x = ⊤) :
    Fintype.card n ≤ activeConstraintCount u x := by
  classical
  let s : Finset ι := activeConstraintIndexSet u x
  let vset : Finset (n → ℝ) := s.image u
  have hactive_eq : activeConstraintVectors u x = (vset : Set (n → ℝ)) := by
    ext v
    constructor
    · rintro ⟨j, rfl, hj⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr
          ⟨j, by simpa [s] using (mem_activeConstraintIndexSet_iff u x j).mpr hj, rfl⟩)
    · intro hv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
      exact ⟨j, rfl, (mem_activeConstraintIndexSet_iff u x j).mp (by simpa [s] using hj)⟩
  have hfinrank :
      Module.finrank ℝ (n → ℝ) ≤ vset.card := by
    calc
      Module.finrank ℝ (n → ℝ)
          = Module.finrank ℝ (activeConstraintSpan u x) := by
              rw [hspan, finrank_top]
      _ = Module.finrank ℝ (Submodule.span ℝ (vset : Set (n → ℝ))) := by
              rw [activeConstraintSpan, hactive_eq]
      _ ≤ vset.card := by
              simpa [Set.finrank] using
                (finrank_span_finset_le_card (R := ℝ) vset)
  calc
    Fintype.card n = Module.finrank ℝ (n → ℝ) := by
      rw [Module.finrank_fintype_fun_eq_card]
    _ ≤ vset.card := hfinrank
    _ ≤ s.card := Finset.card_image_le
    _ = activeConstraintCount u x := by
      simp [activeConstraintCount, s]
end OlevskiiGram
