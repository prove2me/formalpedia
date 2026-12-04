-- Prove2me | Definitions.hex_db.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfDegreeGeneric
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfDegreeGeneric
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:47:09.943005+00:00
-- url     : https://prove2.me/theorems/db9d99bd-d54f-50bd-9444-3f94fefde8b2
-- title:
--   Of Degree Generic
-- statement:
--   Definitions and structural lemmas for Of Degree Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/MoriwakiRankBounds/OfDegreeGeneric.lean

import Mathlib
import Definitions.hex_23.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TendstoFinrankVeryAmple
import Definitions.hex_c2.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBigIffGenDeg
import Definitions.hex_de.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiposTwist
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_9e.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatRank
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_a2.hex_e2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.Pf1.MbRank
open MvPolynomial Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver chartRingOver)
open GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume GroundTheory.Heights₂.Heights.ForSecondHalf
noncomputable section
end
end PositivityTheory.Pf1.MbRank


