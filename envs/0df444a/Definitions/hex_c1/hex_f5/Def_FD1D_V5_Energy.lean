-- Prove2me | Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
-- name    : FD1D_V5_Energy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T08:33:54.079453+00:00
-- url     : https://prove2.me/theorems/c1f5024a-9162-47c0-a154-2748daa38563
-- title:
--   Energy
-- statement:
--   Definitions and structural lemmas for Energy, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Energy.lean

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
set_option autoImplicit true
namespace FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
def combinedEnergy (a : ℝ)
    (x : InventoryState (DyadicNode L) m) : ℝ :=
  a ^ 2 / 2 * stateRateEnergy a x L + stateTransportEnergy a x
end
end FD1D.V5.Dynamics


