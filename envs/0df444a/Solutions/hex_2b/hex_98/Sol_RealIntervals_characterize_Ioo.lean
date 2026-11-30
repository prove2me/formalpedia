-- Prove2me | solution 1 for RealIntervals.characterize_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:36:49.87355+00:00
-- url     : https://prove2.me/submissions/0fba67f6-79c6-4aa8-bd4e-faad18e7ee34

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_77.hex_d8.Thm_RealIntervals_connected_bdd_subset_contains_Ioo
import Theorems.hex_9d.hex_3f.Thm_RealIntervals_x_lt_excluded_supX
import Theorems.hex_00.hex_6e.Thm_RealIntervals_excluded_infX_lt_x

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X) {infX supX : ℝ}
    (h_infX : IsGLB X infX) (h_supX : IsLUB X supX)
    (infX_X : infX ∉ X) (supX_X : supX ∉ X)
    : X = Ioo infX supX := by
  apply Subset.antisymm
  . intro x xX
    exact ⟨excluded_infX_lt_x xX h_infX infX_X,
           x_lt_excluded_supX xX h_supX supX_X⟩
  . exact connected_bdd_subset_contains_Ioo conn h_infX h_supX
end RealIntervals
