-- Prove2me | Definitions.hex_57.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopFormSignedMeasureEqAtlasPart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopFormSignedMeasureEqAtlasPart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:00:32.150853+00:00
-- url     : https://prove2.me/theorems/5772f5ab-a924-5496-9842-d070b9980591
-- title:
--   Chern Top Form Signed Measure Eq Atlas Part
-- statement:
--   Definitions and structural lemmas for Chern Top Form Signed Measure Eq Atlas Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTopFormSignedMeasureEqAtlasPart.lean

import Mathlib
import Definitions.hex_b7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDensityChernPolynomialReEqChernPolyTopDensityStatement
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
open GlobalTheory.ChartGlue
namespace GlobalTheory.ChernCalc
end GlobalTheory.ChernCalc


