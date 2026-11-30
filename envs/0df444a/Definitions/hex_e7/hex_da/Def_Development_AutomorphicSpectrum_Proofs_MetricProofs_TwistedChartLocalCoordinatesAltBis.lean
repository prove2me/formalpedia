-- Prove2me | Definitions.hex_e7.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinatesAltBis
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinatesAltBis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:06:31.603897+00:00
-- url     : https://prove2.me/theorems/e7da48fa-c01d-5a7d-92bb-2477059fa997
-- title:
--   Twisted Chart Local Coordinates Alt Bis
-- statement:
--   Definitions and structural lemmas for Twisted Chart Local Coordinates Alt Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistedChartLocalCoordinatesAltBis.lean

import Mathlib
import Definitions.hex_39.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsNormFnLogNormSecDiagSec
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


