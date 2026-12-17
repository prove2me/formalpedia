-- Prove2me | Definitions.hex_e9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralChernFormPolynomialEqIntersectionNumber
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralChernFormPolynomialEqIntersectionNumber
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:31:57.664982+00:00
-- url     : https://prove2.me/theorems/e93e8c1f-5035-536f-bc44-7f97b033f64f
-- title:
--   Integral Chern Form Polynomial Eq Intersection Number
-- statement:
--   Definitions and structural lemmas for Integral Chern Form Polynomial Eq Intersection Number, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormPolynomialEqIntersectionNumber.lean

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_24.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothWeightIntegralCombinationStatement
import Definitions.hex_3b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormOfWeightIsFormDbarEqZeroStatement
import Definitions.hex_a1.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartFirstChernFormOfWeightPowEqChernPartStatement
import Definitions.hex_ad.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlas
import Definitions.hex_77.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneous
import Definitions.hex_62.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFunctionalChernIntegral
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
namespace GlobalTheory.ChernCalc
end GlobalTheory.ChernCalc


