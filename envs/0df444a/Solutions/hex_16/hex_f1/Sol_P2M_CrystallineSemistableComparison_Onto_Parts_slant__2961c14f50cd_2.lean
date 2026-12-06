-- Prove2me | solution 2 for P2M_CrystallineSemistableComparison_Onto_Parts_slant__2961c14f50cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T17:46:41.775428+00:00
-- url     : https://prove2.me/submissions/4f95515e-e5cd-4ffa-9399-d88abf318d7f

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_OntoAllOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
namespace CrystallineSemistableComparison.Onto
namespace Parts
theorem _root_.solution (h : Parts) : Slant :=
  h.slant h.site h.mv h.cov h.zar h.aff (h.kunAff h.site h.aff h.nat h.laws h.fc h.kun)
end Parts
end CrystallineSemistableComparison.Onto
