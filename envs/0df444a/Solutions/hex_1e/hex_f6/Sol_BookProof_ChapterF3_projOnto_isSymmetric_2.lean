-- Prove2me | solution 2 for BookProof.ChapterF3.projOnto_isSymmetric
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:47:19.092113+00:00
-- url     : https://prove2.me/submissions/11919c2d-a390-4759-b44f-319dac76529d

-- Generated from ChapterF3.lean — theorem BookProof.ChapterF3.projOnto_isSymmetric
import Mathlib
import Definitions.hex_d1.hex_b0.Def_ChapterF3
open BookProof.ChapterF3


open scoped BigOperators
open Polynomial


noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem solution (ψ : E) (x y : E) :
    inner (𝕜 := ℂ) (projOnto ψ x) y = inner (𝕜 := ℂ) x (projOnto ψ y) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
