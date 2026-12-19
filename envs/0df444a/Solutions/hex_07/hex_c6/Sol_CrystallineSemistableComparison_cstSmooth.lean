-- Prove2me | solution 1 for CrystallineSemistableComparison.cstSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T14:44:35.813774+00:00
-- url     : https://prove2.me/submissions/b8762627-babc-47d1-b1bb-9aa4818801bf

import Mathlib
import Definitions.hex_4f.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmoothOfP
import Definitions.hex_eb.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SumCoord
import Definitions.hex_96.hex_4b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicCyclicCup_LAdicPassageNarrowDuality
import Definitions.hex_0b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmooth2
import Theorems.hex_31.hex_21.Thm_CrystallineSemistableComparison_cstSmooth_of_side
import Theorems.hex_37.hex_73.Thm_CrystallineSemistableComparison_Auxfc_E4
import Theorems.hex_d4.hex_3b.Thm_CrystallineSemistableComparison_etSideS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution (h4 : GlobalTheory.EtC.E4) (h8 : GlobalTheory.EtC.E8) : CstSmooth := cstSmooth_of_side (etSideS h4 h8)
end CrystallineSemistableComparison
