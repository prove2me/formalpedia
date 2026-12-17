-- Prove2me | Definitions.hex_9a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMeasurePartPreimageCoveringFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMeasurePartPreimageCoveringFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:14:12.445287+00:00
-- url     : https://prove2.me/theorems/9a4970c6-1555-52b4-b39a-84f60ab5671a
-- title:
--   Chern Measure Part Preimage Covering Field Statement
-- statement:
--   Definitions and structural lemmas for Chern Measure Part Preimage Covering Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernMeasurePartPreimageCoveringFieldStatement.lean

import Mathlib
import Definitions.hex_6b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMeasurePartPreimageCoveringField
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


