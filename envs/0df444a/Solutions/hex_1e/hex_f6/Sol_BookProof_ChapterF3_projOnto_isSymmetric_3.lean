-- Prove2me | solution 3 for BookProof.ChapterF3.projOnto_isSymmetric
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:31:51.380072+00:00
-- url     : https://prove2.me/submissions/ef817b9c-5f4b-44a6-bd3e-3fb51912ed5e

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold projOnto; first | rfl | ring | abel | norm_num | simp_all | grind)
