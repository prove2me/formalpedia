-- Prove2me | solution 2 for OAI.LaughlinFock.rowEntryChecked_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:57:37.757336+00:00
-- url     : https://prove2.me/submissions/e6d6596f-323f-428e-a71d-cdb17b48b8e1

import Mathlib
import Definitions.hex_7f.hex_2f.Def_OAIQ084L015
open OAI
open LaughlinFock
attribute [-instance] _root_.OAI.LaughlinFock.instFintypeFockRotationSpace
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution : (Finset.univ : Finset (RowEntry 6)) = rowEntryData_6 := by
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
  | (try unfold RowEntry; try unfold rowEntryData_6; first | rfl | ring | abel | norm_num | simp_all | grind)
