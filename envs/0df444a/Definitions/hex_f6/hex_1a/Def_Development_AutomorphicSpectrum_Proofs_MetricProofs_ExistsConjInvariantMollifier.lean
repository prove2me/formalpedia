-- Prove2me | Definitions.hex_f6.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsConjInvariantMollifier
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsConjInvariantMollifier
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:50:49.603835+00:00
-- url     : https://prove2.me/theorems/f61a155f-90a8-56c7-b99f-c84058f4b334
-- title:
--   Exists Conj Invariant Mollifier
-- statement:
--   Definitions and structural lemmas for Exists Conj Invariant Mollifier, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsConjInvariantMollifier.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_d0.hex_62.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsConjInvariantMollifier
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


