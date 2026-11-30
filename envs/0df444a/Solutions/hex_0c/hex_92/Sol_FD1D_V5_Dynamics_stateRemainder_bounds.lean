-- Prove2me | solution 1 for FD1D.V5.Dynamics.stateRemainder_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:26:24.467107+00:00
-- url     : https://prove2.me/submissions/c16133cd-f455-4ac2-bbae-c7cc968b6555

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_e2.hex_1d.Thm_FD1D_V5_Dynamics_stateRemainder_nonneg
import Theorems.hex_d6.hex_0e.Thm_FD1D_V5_Dynamics_stateRemainder_le_sum_rateEnergy
import Theorems.hex_3a.hex_d1.Thm_FD1D_V5_Dynamics_sum_stateRateEnergy_le_depth_mul
import Theorems.hex_98.hex_9f.Thm_FD1D_HierarchicalDynamics_stateRemainder_nonneg


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    0 ≤ stateRemainder a x ∧
      stateRemainder a x ≤
        ∑ d ∈ Finset.range L, stateRateEnergy a x (d + 1) ∧
      (∑ d ∈ Finset.range L, stateRateEnergy a x (d + 1)) ≤
        (L : ℝ) * stateRateEnergy a x L :=
  ⟨stateRemainder_nonneg a ha hm x,
    stateRemainder_le_sum_rateEnergy a ha hm x,
    sum_stateRateEnergy_le_depth_mul a ha hm x⟩
end FD1D.V5.Dynamics
