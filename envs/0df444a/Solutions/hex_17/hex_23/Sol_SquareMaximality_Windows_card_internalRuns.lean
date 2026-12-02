-- Prove2me | solution 1 for SquareMaximality.Windows.card_internalRuns
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:13:52.3162+00:00
-- url     : https://prove2.me/submissions/e8c8f076-2106-481d-a3d2-4871fb4c25cb

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_7c.hex_32.Thm_SquareMaximality_Windows_intervalComponent_injective_on_internal_starts

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution (L : ℕ) (B : Finset ℕ) :
    (internalRuns L B).card = (internalRunStarts L B).card := by
  exact Finset.card_image_of_injOn (intervalComponent_injective_on_internal_starts L B)
end SquareMaximality.Windows
