-- Prove2me | Definitions.hex_ec.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EmbeddedResolutionAmpleMetricStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_EmbeddedResolutionAmpleMetricStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:18:40.46293+00:00
-- url     : https://prove2.me/theorems/eca444d5-4700-49c2-83f5-4a25e5958ccd
-- title:
--   Embedded Resolution Ample Metric Statement
-- statement:
--   Definitions and structural lemmas for Embedded Resolution Ample Metric Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EmbeddedResolutionAmpleMetricStatement.lean

import Mathlib
import Definitions.hex_01.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EmbeddedResolutionAmpleMetric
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


