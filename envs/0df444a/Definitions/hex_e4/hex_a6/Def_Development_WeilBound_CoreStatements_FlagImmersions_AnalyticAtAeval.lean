-- Prove2me | Definitions.hex_e4.hex_a6.Def_Development_WeilBound_CoreStatements_FlagImmersions_AnalyticAtAeval
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_AnalyticAtAeval
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T15:00:21.084957+00:00
-- url     : https://prove2.me/theorems/e4a62b5d-e004-589c-aaae-c4de1552c74b
-- title:
--   Analytic At Aeval
-- statement:
--   Definitions and structural lemmas for Analytic At Aeval, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/AnalyticAtAeval.lean

import Definitions.hex_64.hex_39.Def_Development_WeilBound_CoreStatements_FlagImmersions_NeZeroOfHasVal
import Definitions.hex_ee.hex_fa.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsInverse
import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_VolumeEquality_Pieces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace RootFieldNumerics
open AlgebraicGeometry CategoryTheory NumberField Filter Topology MvPolynomial
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB Bh
end RootFieldNumerics


