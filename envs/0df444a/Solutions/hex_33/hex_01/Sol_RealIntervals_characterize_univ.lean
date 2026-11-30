-- Prove2me | solution 1 for RealIntervals.characterize_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:39:49.748365+00:00
-- url     : https://prove2.me/submissions/91d1f691-ed64-4ee5-aae1-3d3b847a8c6b

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_4a.hex_e0.Thm_RealIntervals_ordconn_of_connected
import Theorems.hex_a2.hex_07.Thm_RealIntervals_interior_BoundedInterval
import Theorems.hex_0e.hex_42.Thm_RealIntervals_Icc_diff_Ioo
import Theorems.hex_d0.hex_c0.Thm_RealIntervals_frontier_BoundedInterval
attribute [local simp] RealIntervals.interior_BoundedInterval
attribute [local simp] RealIntervals.Icc_diff_Ioo
attribute [local simp] RealIntervals.frontier_BoundedInterval

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X)
  (below : ¬ BddBelow X) (above : ¬ BddAbove X)
    : X = univ := by
  rw [bddBelow_def] at below; push Not at below
  rw [bddAbove_def] at above; push Not at above
  ext x
  simp only [mem_univ, iff_true]
  have ⟨B, BX, Bbig⟩ := above x
  have ⟨A, AX, Asmall⟩ := below x
  have : Icc A B ⊆ X := (ordconn_of_connected conn) A AX B BX
  exact this ⟨LT.lt.le Asmall, LT.lt.le Bbig⟩
end RealIntervals
