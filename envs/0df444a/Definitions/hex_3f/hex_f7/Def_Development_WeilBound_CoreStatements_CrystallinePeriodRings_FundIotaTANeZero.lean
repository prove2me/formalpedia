-- Prove2me | Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
-- name    : Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:50:33.191925+00:00
-- url     : https://prove2.me/theorems/3ff7ed84-904e-5218-ac56-c3bd79b478e4
-- title:
--   Fund Iota TANe Zero
-- statement:
--   Definitions and structural lemmas for Fund Iota TANe Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FundIotaTANeZero.lean

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
section Abstract
end Abstract
variable {l : ℕ} [Fact l.Prime]
end PositivityTheory.LocInh


