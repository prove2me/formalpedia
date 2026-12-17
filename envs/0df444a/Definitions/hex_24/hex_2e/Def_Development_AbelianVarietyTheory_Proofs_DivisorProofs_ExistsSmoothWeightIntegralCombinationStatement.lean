-- Prove2me | Definitions.hex_24.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothWeightIntegralCombinationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothWeightIntegralCombinationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:59:05.593797+00:00
-- url     : https://prove2.me/theorems/242e2e2e-48b7-5b7a-aadd-286e12b9687c
-- title:
--   Exists Smooth Weight Integral Combination Statement
-- statement:
--   Definitions and structural lemmas for Exists Smooth Weight Integral Combination Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothWeightIntegralCombinationStatement.lean

import Mathlib
import Definitions.hex_be.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothWeightIntegralCombination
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


