-- Prove2me | Definitions.hex_ea.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsBaseMetric
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsBaseMetric
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:28:56.595629+00:00
-- url     : https://prove2.me/theorems/ea884c20-c216-510a-8dae-1a9e1d3915c0
-- title:
--   Flag Adjacent Rows Base Metric
-- statement:
--   Definitions and structural lemmas for Flag Adjacent Rows Base Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsBaseMetric.lean

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_7d.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedMeasureStatement
import Definitions.hex_07.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartHolomorphicStatement
import Definitions.hex_2e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartHolomorphicAltBis
import Definitions.hex_5e.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartCoordinatesRegularStatement
import Definitions.hex_48.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartContinuousProjectionStatement
import Definitions.hex_14.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinatesStatement
import Definitions.hex_e7.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinatesAltBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec


