-- Prove2me | solution 2 for BookProof.ChapterG3.eventProj_comm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:04.840111+00:00
-- url     : https://prove2.me/submissions/9f611030-31d6-4b98-bbc2-828e9227cc5d

-- Generated from ChapterG3.lean — theorem BookProof.ChapterG3.eventProj_comm
import Mathlib
import Definitions.hex_66.hex_22.Def_ChapterG3
import Definitions.hex_06.hex_5f.Def_ChapterConservativeDiagonal
open BookProof.ConservativeDiagonal
open BookProof.ChapterG3


open MeasureTheory
open scoped ENNReal



variable {X : Type*}
theorem solution (A B : Set X) :
    eventProj A * eventProj B = eventProj B * eventProj A := by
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
  | (try unfold eventProj; first | rfl | ring | abel | norm_num | simp_all | grind)
