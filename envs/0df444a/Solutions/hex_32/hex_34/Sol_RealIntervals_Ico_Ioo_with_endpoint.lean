-- Prove2me | solution 1 for RealIntervals.Ico_Ioo_with_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:34:51.557684+00:00
-- url     : https://prove2.me/submissions/95a7893c-52df-41aa-bc67-3e8151623223

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {a b : ℝ} (hab : a < b)
    : Ico a b = (Ioo a b) ∪ {a} := by
  apply Subset.antisymm
  . intro x ⟨x_le_a, x_lt_b⟩
    by_cases xa : x = a
    . right; exact xa
    . left; exact ⟨Ne.lt_of_le' xa x_le_a, x_lt_b⟩
  . rintro x (x_Ioo | x_a)
    . exact ⟨LT.lt.le x_Ioo.1, x_Ioo.2⟩
    . exact ⟨Eq.ge x_a, Eq.trans_lt x_a hab⟩
end RealIntervals
