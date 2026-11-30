-- Prove2me | Definitions.hex_a2.hex_e6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_HaarPairing
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_HaarPairing
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:22:35.916931+00:00
-- url     : https://prove2.me/theorems/a2e6930f-3294-5c3f-a911-f069436b481a
-- title:
--   Haar Pairing
-- statement:
--   Definitions and structural lemmas for Haar Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/HaarPairing.lean

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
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
namespace HaarPairing
open scoped FourierTransform RealInnerProductSpace Real SchwartzMap
end HaarPairing
end PositivityTheory.jumpWindows
end


