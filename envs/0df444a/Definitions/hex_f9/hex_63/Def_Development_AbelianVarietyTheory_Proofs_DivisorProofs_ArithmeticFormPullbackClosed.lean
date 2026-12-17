-- Prove2me | Definitions.hex_f9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFormPullbackClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFormPullbackClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:00.683488+00:00
-- url     : https://prove2.me/theorems/f9631415-a609-5bef-9da5-a7aac6aee112
-- title:
--   Arithmetic Form Pullback Closed
-- statement:
--   Definitions and structural lemmas for Arithmetic Form Pullback Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFormPullbackClosed.lean

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_3f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjCompatibleLieMetric
import Definitions.hex_c6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsMapHolomorphicStatement
import Definitions.hex_07.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormPullbackHolomorphicStatement
import Definitions.hex_b9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasPullbackEqChartExpressionStatement
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarCommPullbackOfSmoothDelDbarStatement
import Definitions.hex_4d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmoothStatement
import Definitions.hex_f4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesFormTypeStatement
import Definitions.hex_a3.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealFormStatement
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateChartDerivativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PullArForm
end GlobalTheory.PullArForm


