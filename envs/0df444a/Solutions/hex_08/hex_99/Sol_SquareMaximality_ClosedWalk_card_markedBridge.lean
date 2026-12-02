-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.card_markedBridge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:29:42.784203+00:00
-- url     : https://prove2.me/submissions/02595353-9c9f-4397-9503-81fad6fa3a65

import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) : Fintype.card (MarkedBridge a) = 2 ^ (2 * a) := by
  rw [Fintype.card_congr (markedBridgeEquivWord a), Fintype.card_fun]
  simp
end SquareMaximality.ClosedWalk
