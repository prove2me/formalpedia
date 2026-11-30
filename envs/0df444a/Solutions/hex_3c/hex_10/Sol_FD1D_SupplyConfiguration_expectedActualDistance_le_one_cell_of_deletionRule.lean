-- Prove2me | solution 1 for FD1D.SupplyConfiguration.expectedActualDistance_le_one_cell_of_deletionRule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:33:41.976344+00:00
-- url     : https://prove2.me/submissions/0778933a-ac45-41ef-96e3-e51b71f5a18a

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Theorems.hex_f9.hex_46.Thm_FD1D_SupplyConfiguration_expectedActualDistance_le_one_cell
import Theorems.hex_a4.hex_e0.Thm_FD1D_SupplyConfiguration_supports_of_deletionRule

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Set MeasureTheory
open FD1D.SupplyConfiguration
variable {L m : ℕ}
namespace FD1D.SupplyConfiguration
theorem _root_.solution
    (C : SupplyConfiguration L m) (q : DyadicMass L)
    (hq : q.IsProbability) (R : DeletionRule (DyadicNode L) m)
    (hmass : ∀ i, q.leafMass i = R.prob C.countState i)
    (fallback : Fin m) :
    C.expectedActualDistance q fallback ≤
      dyadicCellWidth L +
        cdfTransportArea (fun z => q.piecewiseCDF z - z) :=
  C.expectedActualDistance_le_one_cell q hq
    (C.supports_of_deletionRule q R hmass) fallback
end FD1D.SupplyConfiguration
