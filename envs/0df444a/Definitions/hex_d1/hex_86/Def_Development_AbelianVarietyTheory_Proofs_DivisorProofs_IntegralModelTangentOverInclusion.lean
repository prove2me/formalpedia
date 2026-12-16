-- Prove2me | Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelTangentOverInclusion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelTangentOverInclusion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:38:49.458479+00:00
-- url     : https://prove2.me/theorems/d186dcb9-3b93-5f6f-918d-2a8d5bc548c3
-- title:
--   Integral Model Tangent Over Inclusion
-- statement:
--   Definitions and structural lemmas for Integral Model Tangent Over Inclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelTangentOverInclusion.lean

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointPullbackComparison
import Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPointOverInclusionStatement
import Definitions.hex_75.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisGenericPointStatement
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingSectionCompatibilityStatement
import Definitions.hex_75.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisMapCompatibleStatement
import Definitions.hex_f5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramePointTangentMatricesStatement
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
namespace GlobalTheory.FlatModel.FrameLoc
end GlobalTheory.FlatModel.FrameLoc


