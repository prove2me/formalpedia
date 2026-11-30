-- Prove2me | Definitions.hex_49.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesLiftPointStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesLiftPointStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:36:45.421667+00:00
-- url     : https://prove2.me/theorems/4938fc12-dc7d-5197-93dc-ffbd9e2a67c6
-- title:
--   Flag Cover Frames Lift Point Statement
-- statement:
--   Definitions and structural lemmas for Flag Cover Frames Lift Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverFramesLiftPointStatement.lean

import Mathlib
import Definitions.hex_d5.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesLiftPoint
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_c1.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesPullbackStatement
import Definitions.hex_03.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtBasePointStatement
import Definitions.hex_0c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointMapsToPointsStatement
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoordinateRatioValueAtPointStatement
import Definitions.hex_75.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseFunctionValueAtPointStatement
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
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph


