-- Prove2me | Definitions.hex_76.hex_f1.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_SpanRealMatrixMulVecInfinitePlaceEmbeddingEqTop
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_SpanRealMatrixMulVecInfinitePlaceEmbeddingEqTop
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:21:27.381604+00:00
-- url     : https://prove2.me/theorems/76f1860f-d74a-5689-9689-352395cc75c3
-- title:
--   Span Real Matrix Mul Vec Infinite Place Embedding Eq Top
-- statement:
--   Definitions and structural lemmas for Span Real Matrix Mul Vec Infinite Place Embedding Eq Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/SpanRealMatrixMulVecInfinitePlaceEmbeddingEqTop.lean

import Definitions.hex_32.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LineBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.W2


