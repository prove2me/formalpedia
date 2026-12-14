-- Prove2me | solution 3 for OAI.LaughlinFock.rowEntryChecked_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:57:53.312337+00:00
-- url     : https://prove2.me/submissions/89c2af83-47ed-4151-9748-113f719cbc11

import Mathlib
import Definitions.hex_ac.hex_c3.Def_OAIQ084L020
open OAI
open LaughlinFock
attribute [-instance] _root_.OAI.LaughlinFock.instFintypeFockRotationSpace
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution : (Finset.univ : Finset (RowEntry 7)) = rowEntryData_7 := by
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
  | (try unfold RowEntry; try unfold rowEntryData_7; first | rfl | ring | abel | norm_num | simp_all | grind)
