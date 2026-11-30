-- Prove2me | Definitions.hex_d1.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsSmoothHermPullHerm
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_IsSmoothHermPullHerm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:58:55.928268+00:00
-- url     : https://prove2.me/theorems/d1bb2218-a0fd-56fe-9c3e-a3c3c471b623
-- title:
--   Is Smooth Herm Pull Herm
-- statement:
--   Definitions and structural lemmas for Is Smooth Herm Pull Herm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsSmoothHermPullHerm.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_7f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBlocks
import Definitions.hex_38.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumSqCompBlockMap
import Definitions.hex_74.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjLineRankTwoPushforwardHypotheses
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
namespace GlobalTheory.CompanionTheory.Ar.PB.FA.StepLine
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
end GlobalTheory.CompanionTheory.Ar.PB.FA.StepLine


