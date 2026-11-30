-- Prove2me | Definitions.hex_cd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartThirdStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartThirdStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:48:01.70523+00:00
-- url     : https://prove2.me/theorems/cdd86fd5-4e14-5997-88a1-676a0f4f0ea0
-- title:
--   Two Point Fibre Chart Third Statement
-- statement:
--   Definitions and structural lemmas for Two Point Fibre Chart Third Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwoPointFibreChartThirdStatement.lean

import Mathlib
import Definitions.hex_71.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartThird
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_4c.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartFlagAnalyticMapStatement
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


