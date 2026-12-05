-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.ontoAll_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:26:53.131219+00:00
-- url     : https://prove2.me/submissions/a30f6dfa-17ae-45ef-917b-60de196f752a

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_OntoAllOf
import Theorems.hex_3b.hex_24.Thm_CrystallineSemistableComparison_Onto_Parts_hodgeKill
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace CrystallineSemistableComparison.Onto
theorem Parts.slant' (h : Parts) : Slant :=
  h.slant h.site h.mv h.cov h.zar h.aff (h.kunAff h.site h.aff h.nat h.laws h.fc h.kun)
end CrystallineSemistableComparison.Onto
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
theorem solution (h : Parts) (hS : SqEx3) (hD : DiagEt3) (hF : EtFin) : OntoAll := by
  exact h.low h.cup h.retr (h.onto h.cup h.slant' h.hodgeKill hS hD hF)
