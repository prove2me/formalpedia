-- Prove2me | Definitions.hex_02.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormProductFormulaStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormProductFormulaStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:13:38.082645+00:00
-- url     : https://prove2.me/theorems/02bbdb5b-0055-5400-a5ce-37b92b8599b6
-- title:
--   Log Norm Product Formula Statement
-- statement:
--   Definitions and structural lemmas for Log Norm Product Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogNormProductFormulaStatement.lean

import Mathlib
import Definitions.hex_be.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormProductFormula
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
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


