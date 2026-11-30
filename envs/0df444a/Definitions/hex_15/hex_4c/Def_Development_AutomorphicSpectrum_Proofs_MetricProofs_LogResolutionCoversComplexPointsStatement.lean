-- Prove2me | Definitions.hex_15.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCoversComplexPointsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCoversComplexPointsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:19:44.875527+00:00
-- url     : https://prove2.me/theorems/154c09ba-f357-5fef-b3f3-2634bd66bf93
-- title:
--   Log Resolution Covers Complex Points Statement
-- statement:
--   Definitions and structural lemmas for Log Resolution Covers Complex Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionCoversComplexPointsStatement.lean

import Mathlib
import Definitions.hex_46.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCoversComplexPoints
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


