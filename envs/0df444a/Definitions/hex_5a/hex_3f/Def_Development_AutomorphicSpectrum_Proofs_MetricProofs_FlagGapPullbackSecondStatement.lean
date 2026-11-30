-- Prove2me | Definitions.hex_5a.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackSecondStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackSecondStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:39:41.720452+00:00
-- url     : https://prove2.me/theorems/5a3f34c9-05ef-594c-8577-f7ed499937d7
-- title:
--   Flag Gap Pullback Second Statement
-- statement:
--   Definitions and structural lemmas for Flag Gap Pullback Second Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapPullbackSecondStatement.lean

import Mathlib
import Definitions.hex_40.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackSecond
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


