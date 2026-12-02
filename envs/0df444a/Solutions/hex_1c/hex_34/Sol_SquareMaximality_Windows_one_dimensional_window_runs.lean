-- Prove2me | solution 1 for SquareMaximality.Windows.one_dimensional_window_runs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:48.602212+00:00
-- url     : https://prove2.me/submissions/123c1b35-a072-4f2d-9048-3f38846ec28c

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_17.hex_23.Thm_SquareMaximality_Windows_card_internalRuns
import Theorems.hex_cc.hex_cd.Thm_SquareMaximality_Windows_one_dimensional_window

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution (L p : ℕ) (B : Finset ℕ)
    (hB : B ⊆ line L) (hp : p ≤ L) :
    (meetingWindowStarts L p B).card ≤ B.card + p * (internalRuns L B).card := by
  rw [card_internalRuns]
  exact one_dimensional_window L p B hB hp
end SquareMaximality.Windows
