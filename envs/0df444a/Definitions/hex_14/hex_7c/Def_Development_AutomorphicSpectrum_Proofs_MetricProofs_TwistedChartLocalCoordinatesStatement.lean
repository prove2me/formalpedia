-- Prove2me | Definitions.hex_14.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinatesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:20:40.957939+00:00
-- url     : https://prove2.me/theorems/147c88c8-c8a4-5db6-9ba5-4c8c3c35af92
-- title:
--   Twisted Chart Local Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Twisted Chart Local Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistedChartLocalCoordinatesStatement.lean

import Mathlib
import Definitions.hex_f9.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinates
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg


