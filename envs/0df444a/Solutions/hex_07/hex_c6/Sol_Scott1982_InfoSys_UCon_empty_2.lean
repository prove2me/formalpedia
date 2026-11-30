-- Prove2me | solution 2 for Scott1982.InfoSys.UCon_empty
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:01:22.868137+00:00
-- url     : https://prove2.me/submissions/969fb1de-0c0c-4d9d-919e-fa2cf3e53c82

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
open Scott1982.InfoSys

namespace Scott1982.InfoSys
theorem uForgetFinset_empty : uForgetFinset (∅ : Finset UToken) = ∅ := rfl
end Scott1982.InfoSys

theorem solution : UCon (∅ : Finset UToken) := by
  simpa [UCon, uForgetFinset_empty] using not_VEnt_empty_top
