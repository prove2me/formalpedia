-- Prove2me | Definitions.hex_93.hex_4a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyCons
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyCons
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:34.995816+00:00
-- url     : https://prove2.me/theorems/934a5e93-2192-5ea8-8fc5-63913117064f
-- title:
--   Poly Cons
-- statement:
--   Definitions and structural lemmas for Poly Cons, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/PolyCons.lean

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.Amb
variable {k : Type} [CommRing k]
end GlobalTheory.Amb


