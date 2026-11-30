-- Prove2me | Definitions.hex_bd.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericFlagElementaryTwist
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericFlagElementaryTwist
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:59:02.619308+00:00
-- url     : https://prove2.me/theorems/bd603080-ce1a-5a86-898c-125952019a32
-- title:
--   Generic Flag Elementary Twist
-- statement:
--   Definitions and structural lemmas for Generic Flag Elementary Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GenericFlagElementaryTwist.lean

import Mathlib
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_2e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericFlagAlgebraicallyIndependent
import Definitions.hex_e5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRatFuncEmbeddingMoebius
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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.CPts.GenData
end GlobalTheory.CompanionTheory.Ar.PB.CPts.GenData


