-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.closedWordCount_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:21:02.267914+00:00
-- url     : https://prove2.me/submissions/5f57d6d6-b534-40c2-a1ee-16478e127b47

import Definitions.hex_d8.hex_38.Def_SquareMaximality_ClosedWalk_Basic
import Definitions.hex_32.hex_63.Def_SquareMaximality_ClosedWalk_Counts
import Theorems.hex_91.hex_8c.Thm_SquareMaximality_ClosedWalk_closedWords_odd_eq_empty
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) : closedWordCount (2 * a + 1) = 0 := by
  simp [closedWordCount, closedWords_odd_eq_empty]
end SquareMaximality.ClosedWalk
