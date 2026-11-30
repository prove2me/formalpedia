-- Prove2me | Definitions.hex_5f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionVerticalFactorStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionVerticalFactorStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:03:21.274739+00:00
-- url     : https://prove2.me/theorems/5ffea4be-e948-55a9-a32a-bda0315b14cf
-- title:
--   Local Section Vertical Factor Statement
-- statement:
--   Definitions and structural lemmas for Local Section Vertical Factor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalSectionVerticalFactorStatement.lean

import Mathlib
import Definitions.hex_ad.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionVerticalFactor
import Mathlib
import Definitions.hex_66.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTTop
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_99.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogRatio
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Giv.Mix


