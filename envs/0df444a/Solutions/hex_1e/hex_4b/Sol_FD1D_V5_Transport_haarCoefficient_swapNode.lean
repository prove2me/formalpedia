-- Prove2me | solution 1 for FD1D.V5.Transport.haarCoefficient_swapNode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:07:19.297803+00:00
-- url     : https://prove2.me/submissions/bff2c3f2-35c7-4e21-9c02-943ddb07b151

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_0c.hex_4a.Thm_FD1D_V5_TreeSymmetry_imbalance_swapNode_general


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ) (i : CompleteHaarNode L)
    (x : InventoryState (DyadicNode L) m) :
    stateHaarCoefficient a
        (FD1D.TreeSymmetry.inventorySwap i.1.isLt i.2 x) i =
      -stateHaarCoefficient a x i := by
  exact V5.TreeSymmetry.imbalance_swapNode_general
    i.1.isLt i.2 x a
end FD1D.V5.Transport
