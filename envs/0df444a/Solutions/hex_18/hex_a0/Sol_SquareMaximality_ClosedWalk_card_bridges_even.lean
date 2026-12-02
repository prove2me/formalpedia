-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.card_bridges_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:20:47.519997+00:00
-- url     : https://prove2.me/submissions/d0d2331c-5a7b-444d-817b-7740ec7dcf14

import Definitions.hex_32.hex_63.Def_SquareMaximality_ClosedWalk_Counts
import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) :
    (bridges (2 * a)).card = Nat.choose (2 * a) a := by
  calc
    (bridges (2 * a)).card = Fintype.card { γ : OneWord (2 * a) // IsBridge γ } :=
      (Fintype.subtype_card (bridges (2 * a)) (fun γ => mem_bridges)).symm
    _ = Fintype.card { s : Finset (Fin (2 * a)) // s.card = a } :=
      Fintype.card_congr (bridgeEvenEquiv a)
    _ = Nat.choose (2 * a) a := by simp
end SquareMaximality.ClosedWalk
