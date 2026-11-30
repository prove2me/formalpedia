-- Prove2me | Definitions.hex_c5.hex_4b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CornerBlockIndex
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CornerBlockIndex
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T00:05:55.443347+00:00
-- url     : https://prove2.me/theorems/c54bd277-6d28-5a5e-b951-5fa43f68b73a
-- title:
--   Corner Block Index
-- statement:
--   Definitions and structural lemmas for Corner Block Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/CornerBlockIndex.lean

import Definitions.hex_09.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_IntegralMem
import Definitions.hex_67.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_BlkUInvVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
namespace PositivityTheory.jumpWindows
end PositivityTheory.jumpWindows
end


