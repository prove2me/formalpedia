-- Prove2me | Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:47:44.9319+00:00
-- url     : https://prove2.me/theorems/d2cfceb7-2948-5cc1-b4a0-7c26229919c4
-- title:
--   First Power Eq Prod At
-- statement:
--   Definitions and structural lemmas for First Power Eq Prod At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FirstPowerEqProdAt.lean

import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
section
variable {R : Type} [CommRing R] {d n : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O)
variable {x y z w : Pt R n d}
end
end PositivityTheory.HtPt.Cb


