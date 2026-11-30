-- Prove2me | Definitions.hex_09.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedLeviLowerBoundEventually
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedLeviLowerBoundEventually
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:50:36.556258+00:00
-- url     : https://prove2.me/theorems/090cad0a-8abc-56d0-8395-c632321f440a
-- title:
--   Regularized Levi Lower Bound Eventually
-- statement:
--   Definitions and structural lemmas for Regularized Levi Lower Bound Eventually, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedLeviLowerBoundEventually.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e8.hex_d8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedRegularizationAsymptotic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)


