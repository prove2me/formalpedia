-- Prove2me | Definitions.hex_19.hex_e2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_TendstoPiZero
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_TendstoPiZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:27:56.603979+00:00
-- url     : https://prove2.me/theorems/19e2d47e-1718-5381-a61e-366e44770de0
-- title:
--   Tendsto Pi Zero
-- statement:
--   Definitions and structural lemmas for Tendsto Pi Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/TendstoPiZero.lean

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped Topology
namespace PositivityTheory.CW
namespace SlopeLimitConstant
variable {n : ℕ}
end SlopeLimitConstant
end PositivityTheory.CW


