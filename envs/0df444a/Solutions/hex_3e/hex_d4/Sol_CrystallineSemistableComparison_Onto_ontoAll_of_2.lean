-- Prove2me | solution 2 for CrystallineSemistableComparison.Onto.ontoAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:16.111488+00:00
-- url     : https://prove2.me/submissions/8415230e-4a48-4321-94ed-047003399575

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_OntoAllOf
import Theorems.hex_3b.hex_24.Thm_CrystallineSemistableComparison_Onto_Parts_hodgeKill
import Theorems.hex_16.hex_f1.Thm_P2M_CrystallineSemistableComparison_Onto_Parts_slant__2961c14f50cd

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
theorem _root_.solution (h : Parts) (hS : SqEx3) (hD : DiagEt3) (hF : EtFin) : OntoAll :=
  h.low h.cup h.retr (h.onto h.cup h.slant' h.hodgeKill hS hD hF)
end CrystallineSemistableComparison.Onto
