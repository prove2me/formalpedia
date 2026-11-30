-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateHazardEnergy_root_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:06:24.776928+00:00
-- url     : https://prove2.me/submissions/37515a4f-4f97-40ff-9d95-6984137e888e

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Theorems.hex_ba.hex_75.Thm_FD1D_HierarchicalDynamics_stateHazardEnergy_root
import Theorems.hex_dc.hex_69.Thm_FD1D_HierarchicalDynamics_stateHazardEnergy_mono_to_depth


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
    1 / (m : ℝ) ^ 2 ≤ stateHazardEnergy a x L := by
  rw [← stateHazardEnergy_root a x]
  exact stateHazardEnergy_mono_to_depth a ha x (Nat.zero_le L) le_rfl
end FD1D.HierarchicalDynamics
