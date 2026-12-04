-- Prove2me | Definitions.hex_a2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopSelfIntersectionO1ProjectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopSelfIntersectionO1ProjectiveStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T19:18:08.821636+00:00
-- url     : https://prove2.me/theorems/a22a4377-ffc8-5289-9867-84d9974a1f37
-- title:
--   Top Self Intersection O1 Projective Statement
-- statement:
--   Definitions and structural lemmas for Top Self Intersection O1 Projective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopSelfIntersectionO1ProjectiveStatement.lean

import Mathlib
import Definitions.hex_ff.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopSelfIntersectionO1Projective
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


