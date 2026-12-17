-- Prove2me | Definitions.hex_cb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelMapExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelMapExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:57:20.551757+00:00
-- url     : https://prove2.me/theorems/cb6e208a-6c1f-519c-bb92-12010cac1c15
-- title:
--   Integral Model Map Extension
-- statement:
--   Definitions and structural lemmas for Integral Model Map Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelMapExtension.lean

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointPullbackComparison
import Definitions.hex_5f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftToLocalRingOpenImmersionStatement
import Definitions.hex_d7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameBaseChangeStatement
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionFrameInvarianceStatement
import Definitions.hex_c0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelTangentOverInclusionStatement
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
namespace GlobalTheory.FlatModelOpen
end GlobalTheory.FlatModelOpen


