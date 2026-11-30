-- Prove2me | solution 1 for FD1D.V5.Dynamics.stateRateEnergy_mono_to_depth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:13:28.013054+00:00
-- url     : https://prove2.me/submissions/44916c16-cbde-4635-b9dd-6ae934ffa293

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_5a.hex_57.Thm_FD1D_V5_Dynamics_stateRateEnergy_step

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {i j : ℕ} (hij : i ≤ j) (hjL : j ≤ L) :
    stateRateEnergy a x i ≤ stateRateEnergy a x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
      exact (ih (by omega)).trans
        (stateRateEnergy_step a ha hm x (by omega))
end FD1D.V5.Dynamics
