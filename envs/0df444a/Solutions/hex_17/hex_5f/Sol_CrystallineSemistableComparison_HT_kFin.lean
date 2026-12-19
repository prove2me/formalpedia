-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.kFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:53:36.661298+00:00
-- url     : https://prove2.me/submissions/3662ea79-8209-487a-a7c2-8db6049c37d5

import Mathlib
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_15.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KFin
import Theorems.hex_f1.hex_7c.Thm_CrystallineSemistableComparison_HT_kFin_of
import Theorems.hex_85.hex_c6.Thm_P2M_CrystallineSemistableComparison_Pb_finO__1102349af877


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
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
namespace CrystallineSemistableComparison.HT
theorem _root_.solution : KFin := @kFin_of (@Pb.finO'.2)
end CrystallineSemistableComparison.HT
