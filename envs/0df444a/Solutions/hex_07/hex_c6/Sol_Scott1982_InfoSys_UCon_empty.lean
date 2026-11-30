-- Prove2me | solution 1 for Scott1982.InfoSys.UCon_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:29:16.832903+00:00
-- url     : https://prove2.me/submissions/6a5ae6f1-e28b-415b-8080-796cffd12a19

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
import Theorems.hex_2f.hex_75.Thm_Scott1982_InfoSys_uForgetFinset_empty
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
attribute [local simp] Scott1982.Constructive.mem_funion



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
namespace Scott1982.InfoSys
theorem _root_.solution : UCon (∅ : Finset UToken) := by
  simpa [UCon, uForgetFinset_empty] using not_VEnt_empty_top
end Scott1982.InfoSys
