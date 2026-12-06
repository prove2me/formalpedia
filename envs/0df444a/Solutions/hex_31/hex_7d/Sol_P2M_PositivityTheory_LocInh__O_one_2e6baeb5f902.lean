-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__O_one_2e6baeb5f902
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:00:30.277047+00:00
-- url     : https://prove2.me/submissions/72853cdc-8dd8-4a13-adf2-1ba6af94ce8d

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_71.hex_25.Thm_GroundTheory_PAdicHodge_rootSeq_one_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution : ζO l 1 ≠ 1 := fun h =>
  rootSeq_one_ne_one (p := l) (congrArg Subtype.val h)
end PositivityTheory.LocInh
