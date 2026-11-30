-- Prove2me | Definitions.hex_e9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IntegralFlagEmbeddingCriterion
-- name    : Development_AutomorphicSpectrum_Proofs_AdelicProofs_IntegralFlagEmbeddingCriterion
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:06:36.93539+00:00
-- url     : https://prove2.me/theorems/e9c27868-3348-5877-9999-a8485f1c5d32
-- title:
--   Integral Flag Embedding Criterion
-- statement:
--   Definitions and structural lemmas for Integral Flag Embedding Criterion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IntegralFlagEmbeddingCriterion.lean

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace GlobalTheory.CompanionTheory.Ar.FlagSlope
open Matrix InnerProductSpace
end GlobalTheory.CompanionTheory.Ar.FlagSlope


