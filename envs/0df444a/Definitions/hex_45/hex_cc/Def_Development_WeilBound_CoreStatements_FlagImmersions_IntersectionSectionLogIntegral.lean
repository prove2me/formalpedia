-- Prove2me | Definitions.hex_45.hex_cc.Def_Development_WeilBound_CoreStatements_FlagImmersions_IntersectionSectionLogIntegral
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_IntersectionSectionLogIntegral
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T23:45:08.200504+00:00
-- url     : https://prove2.me/theorems/45cc65f0-3224-589f-847c-5fbb30115290
-- title:
--   Intersection Section Log Integral
-- statement:
--   Definitions and structural lemmas for Intersection Section Log Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IntersectionSectionLogIntegral.lean

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_5a.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionDivisorSupportStatement
import Definitions.hex_16.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionSectionRecursionStatement
import Definitions.hex_11.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartLatticePowerSectionStatement
import Definitions.hex_86.hex_d1.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top


