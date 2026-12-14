-- Prove2me | solution 2 for FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:20:45.875757+00:00
-- url     : https://prove2.me/submissions/315d9334-28ce-437d-a9a8-86d71f3020b3

import Mathlib
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
theorem solution
    {L m : ℕ} (x : InventoryState (DyadicNode L) m) :
    stateAggregate x = HierarchicalDynamics.aggregatedInventory x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold stateAggregate; try unfold HierarchicalDynamics.aggregatedInventory; first | rfl | omega | ring | norm_num | simp_all | grind)
