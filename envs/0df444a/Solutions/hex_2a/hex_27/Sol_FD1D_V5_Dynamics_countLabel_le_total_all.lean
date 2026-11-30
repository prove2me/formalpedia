-- Prove2me | solution 1 for FD1D.V5.Dynamics.countLabel_le_total_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:05:50.848461+00:00
-- url     : https://prove2.me/submissions/0cdd9211-6b8b-44f0-ae74-f9ca4b628a61

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_2f.hex_cf.Thm_FD1D_HierarchicalDynamics_countLabel_le_total_all


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (x : InventoryState (DyadicNode L) m)
    (d : ℕ) (v : DyadicNode d) :
    countLabel x d v ≤ m :=
  FD1D.HierarchicalDynamics.countLabel_le_total_all x d v
end FD1D.V5.Dynamics
