-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcSp.etaleSplitExcision_of_mono_cokernel_relative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:06:01.740143+00:00
-- url     : https://prove2.me/submissions/ae0a293d-6506-4b3e-a817-93437da087ea

import Definitions.hex_7f.hex_b2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPf
import Definitions.hex_45.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfCone
import Theorems.hex_c2.hex_32.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafConeCok
import Theorems.hex_76.hex_85.Thm_P2M_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafExcSp_of__76fc498d730a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
theorem _root_.solution (hM : LeafChainsMono) (hK : LeafCokIso) (hR : LeafHsRel) : LateralTheory.CohomologicalPurity.Thom.LeafExcSp :=
  leafExcSp_of' hM hK leafConeCok hR
end LateralTheory.CohomologicalPurity.Thom.ExcSp
