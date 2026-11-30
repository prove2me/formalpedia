-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_imbalance_strictAncestor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:37:12.139639+00:00
-- url     : https://prove2.me/submissions/27467dc9-cfa8-4a57-81c4-9654af25ff45

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_1a.hex_46.Thm_FD1D_TreeSymmetry_policy_deletionMass_aboveSwap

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
    (a : ℝ) {k : ℕ} (hkd : k < d) (w : DyadicNode k) :
    HierarchicalPolicy.imbalance
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a k w =
      HierarchicalPolicy.imbalance (stateAggregate x) a k w := by
  unfold HierarchicalPolicy.imbalance
  rw [policy_deletionMass_aboveSwap v x a (by omega) (leftChild w),
    policy_deletionMass_aboveSwap v x a (by omega) (rightChild w)]
end FD1D.TreeSymmetry
