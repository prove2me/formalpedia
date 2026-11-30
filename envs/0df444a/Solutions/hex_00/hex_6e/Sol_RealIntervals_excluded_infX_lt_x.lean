-- Prove2me | solution 1 for RealIntervals.excluded_infX_lt_x
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:32:33.15957+00:00
-- url     : https://prove2.me/submissions/4f12c6dc-3476-4aae-8914-8288861662ac

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {x infX : ℝ} (xX: x ∈ X)
  (h_infX: IsGLB X infX) (infX_X : infX ∉ X) : infX < x := by
  have : infX ≠ x := by
    intro x_eq_supX
    rw [x_eq_supX] at infX_X
    contradiction
  exact Ne.lt_of_le this (h_infX.1 xX)
end RealIntervals
