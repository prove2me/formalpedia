-- Prove2me | Definitions.hex_01.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarChernTransgressionFormEqPowerSumDiff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarChernTransgressionFormEqPowerSumDiff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:01:44.461983+00:00
-- url     : https://prove2.me/theorems/01749411-b7a8-5a61-8de5-243aea211c4f
-- title:
--   Dbar Chern Transgression Form Eq Power Sum Diff
-- statement:
--   Definitions and structural lemmas for Dbar Chern Transgression Form Eq Power Sum Diff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarChernTransgressionFormEqPowerSumDiff.lean

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTracePowMulSubMulPowTelescopeStatement
import Definitions.hex_d6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarOperatorLocalCalculusComplexFormsStatement
import Definitions.hex_65.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarChernConnectionEntryEqCurvatureStatement
import Definitions.hex_17.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureMatrixPowProductEntrySmoothDbarClosedStatement
import Definitions.hex_8b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCoefficientFormsClosedUnderOperationsStatement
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


