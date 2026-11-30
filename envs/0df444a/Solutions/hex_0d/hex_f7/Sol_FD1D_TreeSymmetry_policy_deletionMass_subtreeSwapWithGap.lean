-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_deletionMass_subtreeSwapWithGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:14:57.09605+00:00
-- url     : https://prove2.me/submissions/4baf5900-fa4a-4410-93e1-75900ce45eeb

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_7a.hex_af.Thm_FD1D_TreeSymmetry_policy_deletionMass_subtreeSwap

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    {s : ℕ} (hsr : s ≤ r) (w : DyadicNode ((d + 1) + s)) :
    HierarchicalPolicy.deletionMass
        (stateAggregate (inventorySwapWithGap v r hlevel x)) a
        ((d + 1) + s) (subtreeSwap v s w) =
      HierarchicalPolicy.deletionMass (stateAggregate x) a
        ((d + 1) + s) w := by
  subst L
  exact policy_deletionMass_subtreeSwap v x a hsr w
end FD1D.TreeSymmetry
