-- Prove2me | Definitions.hex_10.hex_1e.Def_Development_WeilBound_CoreStatements_FlagImmersions_DifferentiableAtAffCoord
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_DifferentiableAtAffCoord
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:10.659138+00:00
-- url     : https://prove2.me/theorems/101ed1e8-7747-52b5-9344-8152e1f2861e
-- title:
--   Differentiable At Aff Coord
-- statement:
--   Definitions and structural lemmas for Differentiable At Aff Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DifferentiableAtAffCoord.lean

import Mathlib
import Definitions.hex_b6.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChart
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Cusp
open GroundTheory.Heights₂.Heights.LowerBoundFree (torusSmul)
open ReciprocityTheory.AnForm
namespace RootFieldNumerics.Levi
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
end RootFieldNumerics.Levi


