-- Prove2me | solution 1 for RealIntervals.characterize_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:36:11.915298+00:00
-- url     : https://prove2.me/submissions/752944ca-0ba9-429b-9591-abbc42514c90

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_4a.hex_e0.Thm_RealIntervals_ordconn_of_connected

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X)
    {infX : ℝ} (h_infX : IsGLB X infX) (infX_X : infX ∈ X)
    (above : ¬ BddAbove X) : X = Ici infX := by
  rw [bddAbove_def] at above; push Not at above
  apply Set.Subset.antisymm
  . intro x xX
    exact h_infX.1 xX
  . intro x infX_le_x
    have ⟨B, BX, Bbig⟩ := above x
    have : Set.Icc infX B ⊆ X := (ordconn_of_connected conn) infX infX_X B BX
    exact this ⟨infX_le_x, LT.lt.le Bbig⟩
end RealIntervals
