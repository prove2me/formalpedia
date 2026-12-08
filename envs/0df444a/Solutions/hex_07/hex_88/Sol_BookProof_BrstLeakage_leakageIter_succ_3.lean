-- Prove2me | solution 3 for BookProof.BrstLeakage.leakageIter_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:46.427382+00:00
-- url     : https://prove2.me/submissions/bcc29bdd-3fd1-4225-b340-955ca4c24de2

-- Generated from ChapterBrstTruncationLeakage.lean — theorem BookProof.BrstLeakage.leakageIter_succ
import Mathlib
import Definitions.hex_bb.hex_95.Def_ChapterBrstTruncationLeakage
open BookProof.BrstLeakage


open NormedSpace


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem solution (B : ℕ → E →L[ℂ] E) (τ : ℝ) (x : E) (n : ℕ) :
    leakageIter B τ x (n + 1) = flow (B n) τ (leakageIter B τ x n) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold leakageIter; try unfold flow; first | rfl | omega | ring | norm_num | simp_all | grind)
