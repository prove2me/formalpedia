-- Prove2me | Definitions.hex_6b.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RootInnerBounds_RootBoundOfSquareIdentity
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RootInnerBounds_RootBoundOfSquareIdentity
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:25.458136+00:00
-- url     : https://prove2.me/theorems/6bbb0592-93b1-5467-9105-3d0be4ac7864
-- title:
--   Root Bound Of Square Identity
-- statement:
--   Definitions and structural lemmas for Root Bound Of Square Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RootInnerBounds/RootBoundOfSquareIdentity.lean

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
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
namespace PositivityTheory.RgHe3.RootBounds
open ReciprocityTheory.ChartRestriction.DS
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
end PositivityTheory.RgHe3.RootBounds
namespace PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS RootBounds
end PositivityTheory.RgHe3


