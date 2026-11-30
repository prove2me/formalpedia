-- Prove2me | Definitions.hex_84.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_ProjectionCommutation_InverseHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_ProjectionCommutation_InverseHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:58.263427+00:00
-- url     : https://prove2.me/theorems/84851134-655d-545f-90d0-10222c2e1864
-- title:
--   Inverse Holds
-- statement:
--   Definitions and structural lemmas for Inverse Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/ProjectionCommutation/InverseHolds.lean

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace PositivityTheory.RgHe3
namespace InverseCommuting
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end InverseCommuting
open InverseCommuting
end PositivityTheory.RgHe3


