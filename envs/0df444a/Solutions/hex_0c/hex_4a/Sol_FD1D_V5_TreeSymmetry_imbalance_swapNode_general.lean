-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.imbalance_swapNode_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:57:13.563028+00:00
-- url     : https://prove2.me/submissions/0ee4b7b1-0b8e-4fae-9413-39e1549e925c

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_f4.hex_a7.Thm_FD1D_V5_TreeSymmetry_imbalance_swapNodeWithGap

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (a : ℝ) :
    TreePolicy.imbalance
        (Dynamics.aggregatedInventory (inventorySwap hdL v x)) a d v =
      -TreePolicy.imbalance (Dynamics.aggregatedInventory x) a d v :=
  imbalance_swapNodeWithGap
    v (L - (d + 1)) (by omega) x a
end FD1D.V5.TreeSymmetry
