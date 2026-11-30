-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.Comm.finrank_sub_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:29.441031+00:00
-- url     : https://prove2.me/submissions/55a4e60b-c330-44f3-bf15-4f17a17185f0

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
import Theorems.hex_cc.hex_e9.Thm_DiscreteGroups_sglob_LConv_Comm_sub_finrank
import Theorems.hex_20.hex_eb.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.Comm
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace DiscreteGroups.sglob.LConv.Comm
theorem _root_.solution [FiniteDimensional ℂ V] (S : Subalgebra ℂ (Module.End ℂ V)) :
    finrank ℂ S ≤ finrank ℂ V * finrank ℂ V := by
  rw [← sub_finrank, ← finrank_end]
  exact Submodule.finrank_le _
end DiscreteGroups.sglob.LConv.Comm
