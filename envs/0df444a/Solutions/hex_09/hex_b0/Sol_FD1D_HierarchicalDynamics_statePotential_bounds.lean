-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.statePotential_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:03:44.63875+00:00
-- url     : https://prove2.me/submissions/5361aac4-c230-44b6-873d-e63cf3eef96b

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_75.hex_38.Thm_FD1D_HierarchicalDynamics_statePotential_nonneg
import Theorems.hex_2a.hex_9f.Thm_FD1D_HierarchicalDynamics_statePotential_le_log_one_add

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    0 ≤ statePotential a x ∧
      statePotential a x ≤ Real.log (1 + (m : ℝ) / a) :=
  ⟨statePotential_nonneg a ha x,
    statePotential_le_log_one_add a ha x⟩
end FD1D.HierarchicalDynamics
