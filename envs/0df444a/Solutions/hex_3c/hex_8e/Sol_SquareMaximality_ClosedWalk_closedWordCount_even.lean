-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.closedWordCount_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:19:54.853851+00:00
-- url     : https://prove2.me/submissions/5ec01323-ea3a-4b44-ab58-08c02123eee6

import Definitions.hex_d8.hex_38.Def_SquareMaximality_ClosedWalk_Basic
import Definitions.hex_32.hex_63.Def_SquareMaximality_ClosedWalk_Counts
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


section
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
private theorem closedWordCount_eq_subtype_card (n : ℕ) :
    closedWordCount n = Fintype.card { ω : Word n // IsClosed ω } := by
  symm
  exact Fintype.subtype_card (closedWords n) (fun ω => mem_closedWords)
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) :
    closedWordCount (2 * a) = (Nat.choose (2 * a) a) ^ 2 := by
  rw [closedWordCount_eq_subtype_card]
  rw [Fintype.card_congr (closedEvenEquiv a), Fintype.card_prod]
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact (pow_two _).symm
end SquareMaximality.ClosedWalk
