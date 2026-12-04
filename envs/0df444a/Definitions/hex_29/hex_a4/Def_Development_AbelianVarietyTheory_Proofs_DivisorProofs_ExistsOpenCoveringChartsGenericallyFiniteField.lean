-- Prove2me | Definitions.hex_29.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCoveringChartsGenericallyFiniteField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCoveringChartsGenericallyFiniteField
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T20:36:25.332911+00:00
-- url     : https://prove2.me/theorems/29a41526-65ac-5671-8a90-8825ea0a1288
-- title:
--   Exists Open Covering Charts Generically Finite Field
-- statement:
--   Definitions and structural lemmas for Exists Open Covering Charts Generically Finite Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenCoveringChartsGenericallyFiniteField.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCover
import Definitions.hex_cd.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenEtaleCoordinatesFiniteFreeEtaleCo
import Definitions.hex_66.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardComplexPointsFiniteEtaleFreeEqRank
import Definitions.hex_37.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardComplexPointFibreEqEncardRingHomExtensions
import Definitions.hex_1b.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtalePullbackCoordinatesGoodCover
import Definitions.hex_b3.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtaleFiniteFreeNbhdStatement
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.ChartGlue
namespace GlobalTheory.CoverDegField
end GlobalTheory.CoverDegField


