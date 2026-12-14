-- Prove2me | solution 3 for OAI.LaughlinFock.numericRowDataChecked_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:58:20.509746+00:00
-- url     : https://prove2.me/submissions/6d8c2bf2-5633-4fbf-8c01-10d0212006a3

import Mathlib
import Definitions.hex_7f.hex_2f.Def_OAIQ084L015
import Definitions.hex_ac.hex_c3.Def_OAIQ084L020
open OAI
open LaughlinFock
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution :
    rowEntryList_2.map (rowToNumeric ⟨2, by decide⟩) = numericRowData_2 := by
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
  | (try unfold rowEntryList_2.map; try unfold rowToNumeric; try unfold decide; first | rfl | ring | abel | norm_num | simp_all | grind)
