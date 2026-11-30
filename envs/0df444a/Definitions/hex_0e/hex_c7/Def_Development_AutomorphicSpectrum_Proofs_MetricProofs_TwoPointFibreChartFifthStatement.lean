-- Prove2me | Definitions.hex_0e.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFifthStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFifthStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:49:13.393406+00:00
-- url     : https://prove2.me/theorems/0ec7661a-06e6-5962-a0f1-a19a3e4f7215
-- title:
--   Two Point Fibre Chart Fifth Statement
-- statement:
--   Definitions and structural lemmas for Two Point Fibre Chart Fifth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwoPointFibreChartFifthStatement.lean

import Mathlib
import Definitions.hex_18.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFifth
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_2a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFirstStatement
import Definitions.hex_bf.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicLiftRealisationStatement
import Definitions.hex_33.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticOrbitOffBoundaryStatement
import Definitions.hex_5f.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorPropertiesStatement
import Definitions.hex_1c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationBijectiveDegreeOneStatement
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib


