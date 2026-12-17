-- Prove2me | Definitions.hex_8b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerSumsDbarCohomologous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerSumsDbarCohomologous
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:06:11.919483+00:00
-- url     : https://prove2.me/theorems/8b362aea-4db7-53d8-8a51-508b04e3532b
-- title:
--   Curvature Power Sums Dbar Cohomologous
-- statement:
--   Definitions and structural lemmas for Curvature Power Sums Dbar Cohomologous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePowerSumsDbarCohomologous.lean

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_d6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarOperatorLocalCalculusComplexFormsStatement
import Definitions.hex_41.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarChernTransgressionFormEqPowerSumDiffStatement
import Definitions.hex_67.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerSumTransgressionSmoothDbarClosedStatement
import Definitions.hex_c2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramConnectionPairChernFieldsLocalFrameStatement
import Definitions.hex_c2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerSumTransgressionIsFormStatement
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
namespace GlobalTheory.ChernCalc.PowCoh
variable {M : Type} [TopologicalSpace M] {n : ℕ} {A : HolAtlas M n} {r : Type} [Fintype r] [DecidableEq r]
  {G G' : M → M → Matrix r r ℂ}
end GlobalTheory.ChernCalc.PowCoh


