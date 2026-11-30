-- Prove2me | solution 1 for CrystallineSemistableComparison.inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:54:43.885821+00:00
-- url     : https://prove2.me/submissions/c938cc0e-a796-4f94-aa08-ee922ba60a49

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_25.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_MemOfMulIsU
import Definitions.hex_db.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_RedSum
import Definitions.hex_2a.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_FilRZero
import Definitions.hex_66.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_Imports
import Theorems.hex_53.hex_67.Thm_CrystallineSemistableComparison_Inj_conn
import Theorems.hex_19.hex_c9.Thm_CrystallineSemistableComparison_Inj_filR_pull
import Theorems.hex_93.hex_62.Thm_CrystallineSemistableComparison_Inj_reduce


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
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution : ComparisonInjectiveStrict := by
  intro l _ K R G P hR hE
  exact Inj.reduce P hR hE (fun M N u hu n r => Inj.filR_pull (Model.genMap u hu) (Model.genMap_q u hu) n r)
    (fun M hM d hc n => Inj.conn P hR hE M hM d hc n)
end CrystallineSemistableComparison
