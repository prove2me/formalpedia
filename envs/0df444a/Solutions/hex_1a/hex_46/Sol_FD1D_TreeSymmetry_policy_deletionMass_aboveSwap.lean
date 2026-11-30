-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_deletionMass_aboveSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:30:46.327536+00:00
-- url     : https://prove2.me/submissions/c84c91c7-077a-4a7a-ab48-f459bd68f9f4

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_38.hex_88.Thm_FD1D_TreeSymmetry_stateAggregate_count_aboveSwap
import Theorems.hex_e8.hex_32.Thm_FD1D_TreeSymmetry_policy_hazard_aboveSwap

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {k : ℕ} (hkd : k ≤ d) (w : DyadicNode k) :
    HierarchicalPolicy.deletionMass
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a k w =
      HierarchicalPolicy.deletionMass (stateAggregate x) a k w := by
  unfold HierarchicalPolicy.deletionMass HierarchicalPolicy.inventory
  rw [stateAggregate_count_aboveSwap v x hkd w,
    policy_hazard_aboveSwap v x a hkd w]
end FD1D.TreeSymmetry
