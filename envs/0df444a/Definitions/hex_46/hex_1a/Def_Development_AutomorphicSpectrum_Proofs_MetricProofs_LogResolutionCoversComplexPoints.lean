-- Prove2me | Definitions.hex_46.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCoversComplexPoints
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCoversComplexPoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:26:51.994101+00:00
-- url     : https://prove2.me/theorems/461aa82e-41e9-46bc-b46b-ed8e8ab4f88e
-- title:
--   Log Resolution Covers Complex Points
-- statement:
--   Definitions and structural lemmas for Log Resolution Covers Complex Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionCoversComplexPoints.lean

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_d2.hex_b8.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_NonvanishingDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
namespace GlobalTheory.CompanionTheory.Ar.Cmp
end GlobalTheory.CompanionTheory.Ar.Cmp


