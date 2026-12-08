-- Prove2me | solution 3 for BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:28.437045+00:00
-- url     : https://prove2.me/submissions/9896be98-2c32-48a6-a4f4-f38c1c97dd09

-- Generated from ChapterNavierStokesSignedShift.lean — theorem BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_step
import Mathlib
import Definitions.hex_30.hex_72.Def_ChapterNavierStokesSignedShift
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SignedShift
open BookProof.NavierStokesFlow.SignedShift.SignedHop









open scoped ENNReal




variable {ι : Type*}



variable {sym : ι → ℝ} (S : SignedHop ι sym)
theorem solution : S.maj.step = S.step := by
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
  | (try unfold S.maj.step; try unfold S.step; first | rfl | ring | abel | norm_num | simp_all | grind)
