-- Prove2me | Definitions.hex_31.hex_cd.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagImmersion
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_FlagImmersion
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:40:09.279174+00:00
-- url     : https://prove2.me/theorems/31cd9dcf-a9dd-5949-beea-3607bedb62b2
-- title:
--   Flag Immersion
-- statement:
--   Definitions and structural lemmas for Flag Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/FlagImmersion.lean

import Definitions.hex_97.hex_a8.Def_Development_WeilBound_CoreStatements_FlagImmersions_TopLeIffCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace RootFieldNumerics.Un
open AlgebraicGeometry CategoryTheory NumberField Filter Topology Matrix
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB
section Man
variable {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
end Man
end RootFieldNumerics.Un


