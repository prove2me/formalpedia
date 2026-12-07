-- Prove2me | solution 2 for BookProof.ChapterSirkGramWhitening.onbEmbedding_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:42:10.08183+00:00
-- url     : https://prove2.me/submissions/e072af68-73b1-48d3-ba60-36bed7137ed8

-- Generated from ChapterSirkGramWhitening.lean — theorem BookProof.ChapterSirkGramWhitening.onbEmbedding_apply
import Mathlib
import Definitions.hex_ab.hex_77.Def_ChapterSirkGramWhitening
open BookProof.ChapterSirkGramWhitening








noncomputable section


open scoped InnerProductSpace
open Matrix
open BookProof.ChapterH4 BookProof.ChapterSirkWhitening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem solution {d : ℕ} (S : Submodule ℂ E) [CompleteSpace S]
    (b : OrthonormalBasis (Fin d) ℂ S) (c : EuclideanSpace ℂ (Fin d)) :
    onbEmbedding S b c = (b.repr.symm c : E) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
