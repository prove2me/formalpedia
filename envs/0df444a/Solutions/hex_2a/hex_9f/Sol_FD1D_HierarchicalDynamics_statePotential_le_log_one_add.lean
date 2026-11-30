-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.statePotential_le_log_one_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:02:13.551529+00:00
-- url     : https://prove2.me/submissions/b24e38da-e3f1-4da9-bf09-fcc388c04b51

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_2f.hex_cf.Thm_FD1D_HierarchicalDynamics_countLabel_le_total_all
import Theorems.hex_da.hex_3e.Thm_FD1D_globalHarmonicPotential_le_log_one_add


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
    statePotential a x ≤ Real.log (1 + (m : ℝ) / a) := by
  exact globalHarmonicPotential_le_log_one_add ha
    (countLabel_le_total_all x)
end FD1D.HierarchicalDynamics
