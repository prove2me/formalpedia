-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.imbalance_strictAncestor_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:36:50.453713+00:00
-- url     : https://prove2.me/submissions/664c0865-5073-4a31-8019-20248ea0a1fc

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_c5.hex_d3.Thm_FD1D_V5_TreeSymmetry_imbalance_strictAncestorWithGap

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    {k : ℕ} (hkd : k < d) (w : DyadicNode k) :
    TreePolicy.imbalance
        (Dynamics.aggregatedInventory (inventorySwap hdL v x)) a k w =
      TreePolicy.imbalance (Dynamics.aggregatedInventory x) a k w :=
  imbalance_strictAncestorWithGap
    v (L - (d + 1)) (by omega) x a hkd w
end FD1D.V5.TreeSymmetry
