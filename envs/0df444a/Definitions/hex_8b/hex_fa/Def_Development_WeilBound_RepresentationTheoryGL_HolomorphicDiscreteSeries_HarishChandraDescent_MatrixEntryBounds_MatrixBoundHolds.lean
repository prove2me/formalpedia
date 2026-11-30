-- Prove2me | Definitions.hex_8b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_MatrixEntryBounds_MatrixBoundHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_MatrixEntryBounds_MatrixBoundHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:24:35.080528+00:00
-- url     : https://prove2.me/theorems/8bfa9831-cf50-5391-8e7b-86208634b0f3
-- title:
--   Matrix Bound Holds
-- statement:
--   Definitions and structural lemmas for Matrix Bound Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/MatrixEntryBounds/MatrixBoundHolds.lean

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
open Finset
open scoped InnerProductSpace
namespace PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
end PositivityTheory.RgHe3


