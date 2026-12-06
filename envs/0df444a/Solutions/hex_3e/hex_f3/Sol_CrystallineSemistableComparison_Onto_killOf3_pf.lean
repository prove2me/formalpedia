-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.killOf3_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:53:40.039929+00:00
-- url     : https://prove2.me/submissions/43000d94-67ac-42e5-94fe-15f9601fb9dd

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_c0.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_ClsZeroOfNull
import Theorems.hex_05.hex_33.Thm_CrystallineSemistableComparison_Onto_RKillOf3_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : CrystallineSemistableComparison.Onto.KillOf3 := by
  intro hS _ hL hI hK K _ _ W Z Y q _ _ i π _ D d hd hB e he a n a' n' c y hc hy
  exact CrystallineSemistableComparison.Onto.RKillOf3.main hS hL hI hK K W Z Y q i π D d hd hB e he a n a' n' _ _ rfl rfl c y hc hy
end CrystallineSemistableComparison.Onto
