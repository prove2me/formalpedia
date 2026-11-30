-- Prove2me | solution 1 for Sabidussi.sum_localDifference_choices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:12:31.691101+00:00
-- url     : https://prove2.me/submissions/99215cb1-cf8e-4c33-83c9-82ecb20b42dc

import Definitions.hex_5a.hex_56.Def_Sabidussi_Color
import Definitions.hex_d0.hex_85.Def_Sabidussi_LocalPattern
import Theorems.hex_96.hex_08.Thm_Sabidussi_sum_choiceColor
import Theorems.hex_21.hex_19.Thm_Sabidussi_sum_tripleDifference_choice
import Theorems.hex_84.hex_2d.Thm_Sabidussi_localDifference_zero
import Theorems.hex_57.hex_12.Thm_Sabidussi_localDifference_one
import Theorems.hex_d1.hex_62.Thm_Sabidussi_bracketRightHom_apply
import Theorems.hex_2b.hex_6d.Thm_Sabidussi_bracket_self
import Theorems.hex_da.hex_ee.Thm_Sabidussi_tripleDifference_one
import Theorems.hex_dc.hex_f5.Thm_Sabidussi_tripleDifference_two
import Theorems.hex_9b.hex_dd.Thm_Sabidussi_tripleDifference_zero
attribute [local simp] Sabidussi.bracketRightHom_apply
attribute [local simp] Sabidussi.bracket_self
attribute [local simp] Sabidussi.tripleDifference_one
attribute [local simp] Sabidussi.tripleDifference_two
attribute [local simp] Sabidussi.tripleDifference_zero


attribute [local simp] Sabidussi.localDifference_zero
attribute [local simp] Sabidussi.localDifference_one

set_option autoImplicit true
open Sabidussi
open scoped BigOperators
namespace Sabidussi
theorem _root_.solution (n : ℕ) (i : Fin (n + 2)) :
    ∑ c, localDifference n c i = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [doubleDifference] using sum_choiceColor
  | one => exact sum_tripleDifference_choice i
  | more n ih _ =>
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ih k) j) i
      · exact sum_choiceColor
      · exact sum_choiceColor
end Sabidussi
