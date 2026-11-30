-- Prove2me | Definitions.hex_e3.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_AdjointSignSymmetry_SquareIdentityHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_AdjointSignSymmetry_SquareIdentityHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:20:30.723244+00:00
-- url     : https://prove2.me/theorems/e3aeda45-9010-58d5-afb6-42f58d822481
-- title:
--   Square Identity Holds
-- statement:
--   Definitions and structural lemmas for Square Identity Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/AdjointSignSymmetry/SquareIdentityHolds.lean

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
namespace PositivityTheory.RgHe3.SquareIdentity
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M}
end PositivityTheory.RgHe3.SquareIdentity
namespace PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
end PositivityTheory.RgHe3


