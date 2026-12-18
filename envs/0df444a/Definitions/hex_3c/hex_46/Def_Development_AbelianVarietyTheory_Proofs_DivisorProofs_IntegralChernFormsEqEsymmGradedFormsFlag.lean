-- Prove2me | Definitions.hex_3c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralChernFormsEqEsymmGradedFormsFlag
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralChernFormsEqEsymmGradedFormsFlag
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:45:37.384783+00:00
-- url     : https://prove2.me/theorems/3c469766-864c-51be-b041-7d312ee502e8
-- title:
--   Integral Chern Forms Eq Esymm Graded Forms Flag
-- statement:
--   Definitions and structural lemmas for Integral Chern Forms Eq Esymm Graded Forms Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormsEqEsymmGradedFormsFlag.lean

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormFieldDbarCohomologousTwoConnectionsStatement
import Definitions.hex_20.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRealPolyEqOfDbarCohomologousStatement
import Definitions.hex_3d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFlagGradedLineChernFormsSmoothDbarClosedStatement
import Definitions.hex_3d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramConnectionPairGramLowerTriangularFactorStatement
import Definitions.hex_a8.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormTriangularConnectionEqEsymmGradedStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ChernCalc
end GlobalTheory.ChernCalc


