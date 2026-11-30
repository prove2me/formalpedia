-- Prove2me | solution 1 for FD1D.V5.Dynamics.statePotential_le_log_one_add_two_mul_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:12:49.134922+00:00
-- url     : https://prove2.me/submissions/be7af772-3d27-4991-a0ba-53b2b1c88c8b

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_2a.hex_27.Thm_FD1D_V5_Dynamics_countLabel_le_total_all
import Theorems.hex_2f.hex_cf.Thm_FD1D_HierarchicalDynamics_countLabel_le_total_all
import Theorems.hex_da.hex_3e.Thm_FD1D_globalHarmonicPotential_le_log_one_add


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m) :
    statePotential a x ≤
      Real.log (1 + 2 * (m : ℝ) / a) := by
  have hbound := globalHarmonicPotential_le_log_one_add
    (L := L) (m := m) (a := a / 2)
    (by linarith : 0 < a / 2)
    (countLabel_le_total_all x)
  change globalHarmonicPotential L (a / 2) (countLabel x) ≤ _
  calc
    globalHarmonicPotential L (a / 2) (countLabel x) ≤
        Real.log (1 + (m : ℝ) / (a / 2)) := hbound
    _ = Real.log (1 + 2 * (m : ℝ) / a) := by
      congr 1
      field_simp [ha.ne']
end FD1D.V5.Dynamics
