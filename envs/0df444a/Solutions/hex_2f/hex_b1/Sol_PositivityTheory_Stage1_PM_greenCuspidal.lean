-- Prove2me | solution 1 for PositivityTheory.Stage1.PM.greenCuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:13:07.958403+00:00
-- url     : https://prove2.me/submissions/d7fbc0cb-137e-4acc-a49a-d8e4203d96e3

import Mathlib
import Definitions.hex_3d.hex_a2.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_ExistsLinearIndependentNormLe
import Definitions.hex_9d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SummableLatticeExpNegPiMulNormSqDiv
import Definitions.hex_9a.hex_0b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_0f.hex_a9.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_GreenCuspLabels_GreenCuspidal
import Definitions.hex_e6.hex_29.Def_Development_WeilBound_CoreStatements_StandardPublishedResults_StandardTheoremStatements_HarishChandraModules
import Theorems.hex_1f.hex_91.Thm_PositivityTheory_GreenCharacters_greenCuspidal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Stage1 PositivityTheory.Stage1.PM
namespace PositivityTheory.Stage1.PM
theorem _root_.solution : GlobalTheory.Published.GreenCuspidal :=
  PositivityTheory.GreenCharacters.greenCuspidal
end PositivityTheory.Stage1.PM
