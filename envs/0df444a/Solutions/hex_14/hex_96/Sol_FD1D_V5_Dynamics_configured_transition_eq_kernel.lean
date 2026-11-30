-- Prove2me | solution 1 for FD1D.V5.Dynamics.configured_transition_eq_kernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:49:09.311166+00:00
-- url     : https://prove2.me/submissions/44a1b3cc-6c8b-4151-b7f7-178fe333b488

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Theorems.hex_5d.hex_0f.Thm_FD1D_V5_Dynamics_stateDyadicMass_leafMass_eq_deletionRule
import Theorems.hex_a3.hex_15.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_leafMass_eq_deletionRule
import Theorems.hex_23.hex_fa.Thm_FD1D_SupplyConfiguration_selectedIndex_transition_eq_kernel
import Theorems.hex_f7.hex_cc.Thm_FD1D_V5_Transport_stateDyadicMass_leafMass_eq_deletionRule


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (C : SupplyConfiguration L m)
    (y : InventoryState (DyadicNode L) m) :
    (∑ deleted, ∑ arrived,
      if InventoryState.move C.countState deleted arrived = y then
        ((stateDyadicMass a C.countState).selectedIndexLaw
          (stateDyadicMass_isProbability a ha hm C.countState)).mass deleted *
          (1 / Fintype.card (DyadicNode L) : ℝ)
      else 0) =
      kernel a ha hm C.countState y := by
  exact C.selectedIndex_transition_eq_kernel
    (stateDyadicMass a C.countState)
    (stateDyadicMass_isProbability a ha hm C.countState)
    (deletionRule a ha hm)
    (stateDyadicMass_leafMass_eq_deletionRule a ha hm C.countState)
    y
end FD1D.V5.Dynamics
