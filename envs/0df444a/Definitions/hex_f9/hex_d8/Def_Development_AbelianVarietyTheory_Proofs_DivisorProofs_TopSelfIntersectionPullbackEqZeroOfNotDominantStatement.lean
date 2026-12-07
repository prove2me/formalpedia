-- Prove2me | Definitions.hex_f9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopSelfIntersectionPullbackEqZeroOfNotDominantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopSelfIntersectionPullbackEqZeroOfNotDominantStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T19:02:19.92204+00:00
-- url     : https://prove2.me/theorems/f9d81ae5-24b3-5e49-9563-b19221101f2f
-- title:
--   Top Self Intersection Pullback Eq Zero Of Not Dominant Statement
-- statement:
--   Definitions and structural lemmas for Top Self Intersection Pullback Eq Zero Of Not Dominant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopSelfIntersectionPullbackEqZeroOfNotDominantStatement.lean

import Mathlib
import Definitions.hex_61.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopSelfIntersectionPullbackEqZeroOfNotDominant
import Mathlib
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


