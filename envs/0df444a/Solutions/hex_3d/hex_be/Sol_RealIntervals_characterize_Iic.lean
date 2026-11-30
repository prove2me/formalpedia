-- Prove2me | solution 1 for RealIntervals.characterize_Iic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:36:28.562925+00:00
-- url     : https://prove2.me/submissions/1e44da86-e166-4234-8955-23a8ea0d816d

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_4a.hex_e0.Thm_RealIntervals_ordconn_of_connected

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X)
    {supX : ℝ} (h_supX : IsLUB X supX) (supX_X : supX ∈ X)
    (below : ¬ BddBelow X) : X = Iic supX := by
  rw [bddBelow_def] at below; push Not at below
  apply Set.Subset.antisymm
  . intro x xX
    exact h_supX.1 xX
  . intro x x_le_supX
    let ⟨A, AX, Asmall⟩ := below x
    have : Set.Icc A supX ⊆ X := (ordconn_of_connected conn) A AX supX supX_X
    exact this ⟨LT.lt.le Asmall, x_le_supX⟩
end RealIntervals
