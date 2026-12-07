-- Prove2me | solution 2 for BookProof.BrstLeakage.leakageIter_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:43.719953+00:00
-- url     : https://prove2.me/submissions/08497c2d-4cb8-4685-931e-7da208f27411

-- Generated from ChapterBrstTruncationLeakage.lean — theorem BookProof.BrstLeakage.leakageIter_succ
import Mathlib
import Definitions.hex_bb.hex_95.Def_ChapterBrstTruncationLeakage
open BookProof.BrstLeakage


open NormedSpace


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem solution (B : ℕ → E →L[ℂ] E) (τ : ℝ) (x : E) (n : ℕ) :
    leakageIter B τ x (n + 1) = flow (B n) τ (leakageIter B τ x n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
