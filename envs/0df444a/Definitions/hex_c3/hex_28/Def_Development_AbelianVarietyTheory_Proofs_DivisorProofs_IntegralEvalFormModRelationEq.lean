-- Prove2me | Definitions.hex_c3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEvalFormModRelationEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEvalFormModRelationEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:54:56.517575+00:00
-- url     : https://prove2.me/theorems/c328113f-9b64-589b-a914-a7caac04eb8d
-- title:
--   Integral Eval Form Mod Relation Eq
-- statement:
--   Definitions and structural lemmas for Integral Eval Form Mod Relation Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEvalFormModRelationEq.lean

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDdcClosedFormZeroStatement
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOfValuesSesq
import Definitions.hex_cb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcFormLocFormChernFormula
import Definitions.hex_39.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtOneEq
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormsFrameIndependentClosedStatement
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsFormStatement
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexOrder
namespace GlobalTheory.FlagChernWeil
open GlobalTheory.CxForm
variable {M : Type} [TopologicalSpace M] {n : ℕ}
end GlobalTheory.FlagChernWeil
namespace GlobalTheory.FlagChernWeil
open GlobalTheory.CxForm Filter Topology
variable {M : Type} [TopologicalSpace M] {n : ℕ}
end GlobalTheory.FlagChernWeil
namespace GlobalTheory.FlagChernWeil
open GlobalTheory.CxForm
variable {M : Type} [TopologicalSpace M] {n : ℕ} {A : HolAtlas M n}
end GlobalTheory.FlagChernWeil
namespace GlobalTheory.FlagChernWeil
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
end GlobalTheory.FlagChernWeil


