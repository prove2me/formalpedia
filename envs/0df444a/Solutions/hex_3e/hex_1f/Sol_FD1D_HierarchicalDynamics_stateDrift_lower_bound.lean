-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateDrift_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:02:46.39606+00:00
-- url     : https://prove2.me/submissions/df6aafc4-f696-4447-bdc3-0014484318f9

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_21.hex_5c.Thm_FD1D_HierarchicalPolicy_deterministic_bellman_bound
import Theorems.hex_4e.hex_d3.Thm_FD1D_deterministic_bellman_bound


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    stateDrift a x ≥
      a * (stateHazardEnergy a x L / 100 -
        103 / (300 * (m : ℝ) ^ 2)) := by
  exact HierarchicalPolicy.deterministic_bellman_bound
    (aggregatedInventory x) ha hm
end FD1D.HierarchicalDynamics
