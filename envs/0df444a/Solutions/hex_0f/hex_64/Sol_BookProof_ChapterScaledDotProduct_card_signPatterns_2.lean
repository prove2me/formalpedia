-- Prove2me | solution 2 for BookProof.ChapterScaledDotProduct.card_signPatterns
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:43.84561+00:00
-- url     : https://prove2.me/submissions/aee766f3-39a2-47b7-8121-f4af651ec1d8

-- Generated from ChapterScaledDotProduct.lean — theorem BookProof.ChapterScaledDotProduct.card_signPatterns
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Mathlib
import Definitions.hex_2d.hex_5f.Def_ChapterScaledDotProduct
open BookProof.ChapterScaledDotProduct


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness

variable {d : ℕ}
theorem solution : Fintype.card (Fin d → Bool) = 2 ^ d := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
