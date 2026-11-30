-- Prove2me | solution 1 for FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:12:21.671636+00:00
-- url     : https://prove2.me/submissions/cc06f5d0-18d7-4dc7-ac1f-82b004e3d533

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {L m : ℕ} (x : InventoryState (DyadicNode L) m) :
    stateAggregate x = HierarchicalDynamics.aggregatedInventory x := by
  rfl
end FD1D.TreeSymmetry
