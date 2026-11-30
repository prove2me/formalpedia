-- Prove2me | Definitions.hex_6d.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NullSetImageUnderHoloMapStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_NullSetImageUnderHoloMapStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:13:24.549716+00:00
-- url     : https://prove2.me/theorems/6d2d17d2-c31f-5e19-b70b-20ff1bd0c26b
-- title:
--   Null Set Image Under Holo Map Statement
-- statement:
--   Definitions and structural lemmas for Null Set Image Under Holo Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NullSetImageUnderHoloMapStatement.lean

import Mathlib
import Definitions.hex_bc.hex_10.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NullSetImageUnderHoloMap
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq


