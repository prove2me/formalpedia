-- Prove2me | Definitions.hex_97.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackFirstStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackFirstStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:41:49.40982+00:00
-- url     : https://prove2.me/theorems/97ba6010-582b-50b5-8cd3-cafaa1741d7d
-- title:
--   Flag Gap Pullback First Statement
-- statement:
--   Definitions and structural lemmas for Flag Gap Pullback First Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapPullbackFirstStatement.lean

import Mathlib
import Definitions.hex_63.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackFirst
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


