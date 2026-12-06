-- Prove2me | solution 1 for CrystallineSemistableComparison.B.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:08:14.492914+00:00
-- url     : https://prove2.me/submissions/c9140064-6ed1-4f5d-b4d5-8b5fcdcb2cd6

import Mathlib
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Definitions.hex_1b.hex_ab.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsC
import Definitions.hex_7c.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FirstChernCompatibleL
import Theorems.hex_68.hex_da.Thm_CrystallineSemistableComparison_B_main_of
import Theorems.hex_5e.hex_b1.Thm_CrystallineSemistableComparison_D_out


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.B
theorem _root_.solution : Main l := main_of (D.out l)
end CrystallineSemistableComparison.B
