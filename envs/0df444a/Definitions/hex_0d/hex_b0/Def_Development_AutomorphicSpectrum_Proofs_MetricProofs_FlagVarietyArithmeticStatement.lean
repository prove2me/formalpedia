-- Prove2me | Definitions.hex_0d.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyArithmeticStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyArithmeticStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T23:01:46.711187+00:00
-- url     : https://prove2.me/theorems/0db0a2d7-1b4f-5a4b-b1c6-e14024e934a3
-- title:
--   Flag Variety Arithmetic Statement
-- statement:
--   Definitions and structural lemmas for Flag Variety Arithmetic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagVarietyArithmeticStatement.lean

import Mathlib
import Definitions.hex_52.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyArithmetic
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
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


