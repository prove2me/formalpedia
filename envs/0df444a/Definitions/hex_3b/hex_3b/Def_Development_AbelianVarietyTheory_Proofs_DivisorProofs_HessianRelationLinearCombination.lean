-- Prove2me | Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationLinearCombination
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationLinearCombination
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:19:50.883283+00:00
-- url     : https://prove2.me/theorems/3b3b4136-eeae-5631-83ac-de18b136508d
-- title:
--   Hessian Relation Linear Combination
-- statement:
--   Definitions and structural lemmas for Hessian Relation Linear Combination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HessianRelationLinearCombination.lean

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfWeightLocPot
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Definitions.hex_aa.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentMapContinuousSurjective
import Definitions.hex_38.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianOfCombinationMetricLinearStatement
import Definitions.hex_d5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DownwardChartLocalHolomorphicSectionStatement
import Definitions.hex_07.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHessianZeroOfLeviZeroStatement
import Definitions.hex_59.hex_c2.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpaCHessComp
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_61.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_DetUpdateColEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ContDiff
open ReciprocityTheory.L2DbarEstimates (cHess)
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mean4O.HessComb
end GlobalTheory.Mean4O.HessComb


