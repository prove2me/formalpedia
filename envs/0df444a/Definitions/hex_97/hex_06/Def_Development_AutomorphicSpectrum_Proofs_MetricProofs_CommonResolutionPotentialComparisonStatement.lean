-- Prove2me | Definitions.hex_97.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CommonResolutionPotentialComparisonStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_CommonResolutionPotentialComparisonStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:44:39.954127+00:00
-- url     : https://prove2.me/theorems/970658d9-e9e4-50de-a533-08bce9f18f15
-- title:
--   Common Resolution Potential Comparison Statement
-- statement:
--   Definitions and structural lemmas for Common Resolution Potential Comparison Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CommonResolutionPotentialComparisonStatement.lean

import Mathlib
import Definitions.hex_24.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CommonResolutionPotentialComparison
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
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


