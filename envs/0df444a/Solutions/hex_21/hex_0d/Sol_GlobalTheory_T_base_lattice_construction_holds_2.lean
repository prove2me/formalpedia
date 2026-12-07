-- Prove2me | solution 2 for GlobalTheory.T.base_lattice_construction_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:06.661661+00:00
-- url     : https://prove2.me/submissions/6694eece-17b6-4b61-9809-c6600a6187e1

import Mathlib
import Definitions.hex_8f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseLatticeConstructionHolds
import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseLatticeConstructionHoldsStatement
import Theorems.hex_03.hex_c0.Thm_GlobalTheory_TypeAsm_lat0C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.TypeAsm.LatticeNormalizationCondition := by
  first | exact @GlobalTheory.TypeAsm.lat0C | exact GlobalTheory.TypeAsm.lat0C | (intros; apply GlobalTheory.TypeAsm.lat0C <;> assumption)
end _root_.GlobalTheory.T
