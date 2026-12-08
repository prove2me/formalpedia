-- Prove2me | solution 3 for FairChores.FeigeNorkinChores.fcR_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:19.610721+00:00
-- url     : https://prove2.me/submissions/11016938-894f-4567-8c84-039eeaaa1226

import Mathlib
import Definitions.hex_47.hex_64.Def_RequestProject_FeigeNorkinChores
set_option autoImplicit true
open scoped BigOperators
open FairChores
open FairChores.FeigeNorkinChores
theorem solution : (∑ j, fcR j) = 1080 := by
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
  | (try unfold fcR; first | rfl | ring | abel | norm_num | simp_all | grind)
