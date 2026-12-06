-- Prove2me | Definitions.hex_49.hex_17.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverRealisationPullbackStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverRealisationPullbackStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T18:51:44.721122+00:00
-- url     : https://prove2.me/theorems/4917b514-0151-5a1c-8185-5397207750b7
-- title:
--   Flag Cover Realisation Pullback Statement
-- statement:
--   Definitions and structural lemmas for Flag Cover Realisation Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverRealisationPullbackStatement.lean

import Mathlib
import Definitions.hex_6a.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverRealisationPullback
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


