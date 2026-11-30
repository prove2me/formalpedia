-- Prove2me | Definitions.hex_5e.hex_76.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompatibleChartProductProjectionTwistedStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_CompatibleChartProductProjectionTwistedStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:01:11.444542+00:00
-- url     : https://prove2.me/theorems/5e76ea52-eed3-5d00-8565-bf4a2bf20f3c
-- title:
--   Compatible Chart Product Projection Twisted Statement
-- statement:
--   Definitions and structural lemmas for Compatible Chart Product Projection Twisted Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompatibleChartProductProjectionTwistedStatement.lean

import Mathlib
import Definitions.hex_3b.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompatibleChartProductProjectionTwisted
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


