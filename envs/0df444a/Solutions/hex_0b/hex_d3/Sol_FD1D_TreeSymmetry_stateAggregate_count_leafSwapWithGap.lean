-- Prove2me | solution 1 for FD1D.TreeSymmetry.stateAggregate_count_leafSwapWithGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:12:30.837506+00:00
-- url     : https://prove2.me/submissions/88f38acb-f517-4008-93d3-8c6f16a07dc1

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_98.hex_2a.Thm_FD1D_TreeSymmetry_stateAggregate_count_subtreeSwap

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
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (stateAggregate (inventorySwapWithGap v r hlevel x)).count L
        (leafSwapWithGap v r hlevel w) =
      (stateAggregate x).count L w := by
  subst L
  exact stateAggregate_count_subtreeSwap v x le_rfl w
end FD1D.TreeSymmetry
