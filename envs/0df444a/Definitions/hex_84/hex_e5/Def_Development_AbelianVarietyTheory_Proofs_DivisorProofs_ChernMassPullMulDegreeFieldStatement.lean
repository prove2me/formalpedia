-- Prove2me | Definitions.hex_84.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassPullMulDegreeFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassPullMulDegreeFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:58:38.45533+00:00
-- url     : https://prove2.me/theorems/84e57f8b-233c-5843-adcf-9349e2a55bdb
-- title:
--   Chern Mass Pull Mul Degree Field Statement
-- statement:
--   Definitions and structural lemmas for Chern Mass Pull Mul Degree Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernMassPullMulDegreeFieldStatement.lean

import Mathlib
import Definitions.hex_0e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassPullMulDegreeField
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


