-- Prove2me | solution 1 for CrystallineSemistableComparison.R.forE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:53.818403+00:00
-- url     : https://prove2.me/submissions/6911146d-30e5-4132-89e0-1e60a0a961d6

import Mathlib
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_IsFirstChernClassOfLineBundle
import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForE
import Theorems.hex_e5.hex_39.Thm_CrystallineSemistableComparison_PAlg_IsTest_idem
import Theorems.hex_1f.hex_38.Thm_CrystallineSemistableComparison_PAlg_IsTest_sharp_unit
import Theorems.hex_84.hex_44.Thm_CrystallineSemistableComparison_PAlg_IsTest_splitU
import Theorems.hex_5f.hex_ae.Thm_CrystallineSemistableComparison_PAlg_IsTest_splitUg
import Theorems.hex_07.hex_fc.Thm_CrystallineSemistableComparison_PAlg_l_mem_nzd_U


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.PAlg
namespace CrystallineSemistableComparison.R
theorem _root_.solution (l : ℕ) [Fact l.Prime] : CrystallineSemistableComparison.E.RIn l :=
  ⟨fun _ h => h.splitUg, fun _ h => h.splitU, fun A => A.l_mem_nzd_U, fun _ h => h.idem, fun _ h => h.sharp_unit⟩
end CrystallineSemistableComparison.R
