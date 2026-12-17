-- Prove2me | Definitions.hex_a9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlaggedBundleMetricPullGramRefinementStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlaggedBundleMetricPullGramRefinementStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:10:23.388587+00:00
-- url     : https://prove2.me/theorems/a9259e67-7ce9-5be9-85f7-36149483eb90
-- title:
--   Is Flagged Bundle Metric Pull Gram Refinement Statement
-- statement:
--   Definitions and structural lemmas for Is Flagged Bundle Metric Pull Gram Refinement Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFlaggedBundleMetricPullGramRefinementStatement.lean

import Mathlib
import Definitions.hex_14.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlaggedBundleMetricPullGramRefinement
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder


