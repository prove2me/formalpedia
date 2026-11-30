-- Prove2me | Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBlockMetricOffBoundaryStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBlockMetricOffBoundaryStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:10:56.919577+00:00
-- url     : https://prove2.me/theorems/ad5ea919-3033-5f63-9adc-e7e0ef383fb9
-- title:
--   Log Block Metric Off Boundary Statement
-- statement:
--   Definitions and structural lemmas for Log Block Metric Off Boundary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogBlockMetricOffBoundaryStatement.lean

import Mathlib
import Definitions.hex_f9.hex_02.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBlockMetricOffBoundary
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical


