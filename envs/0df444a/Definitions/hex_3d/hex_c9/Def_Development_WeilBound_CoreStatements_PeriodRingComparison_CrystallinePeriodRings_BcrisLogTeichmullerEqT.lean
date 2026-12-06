-- Prove2me | Definitions.hex_3d.hex_c9.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcrisLogTeichmullerEqT
-- name    : Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcrisLogTeichmullerEqT
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:35:06.362407+00:00
-- url     : https://prove2.me/theorems/3dc9f410-e988-52fd-9ffa-ac787b9e35f8
-- title:
--   Bcris Log Teichmuller Eq T
-- statement:
--   Definitions and structural lemmas for Bcris Log Teichmuller Eq T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/BcrisLogTeichmullerEqT.lean

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_53.hex_fe.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfAlgebraMaps_CAAlgebraMapGOC
import Definitions.hex_be.hex_a8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcrisPlusHomAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Formalism.BasicNotions.Loc (GQ)
namespace Cmp6
variable (l : ℕ) [Fact l.Prime]
end Cmp6


