-- Prove2me | Definitions.hex_0d.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PArchEx
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PArchEx
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:03:08.069619+00:00
-- url     : https://prove2.me/theorems/0de372f4-cd04-5e33-957e-f13c7c4b17d7
-- title:
--   PArch Ex
-- statement:
--   Definitions and structural lemmas for PArch Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PArchEx.lean

import Definitions.hex_32.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LineBasis
import Definitions.hex_5b.hex_74.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsHermitianDiagonalizationAtInfinitePlaceOfS
import Definitions.hex_76.hex_f1.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_SpanRealMatrixMulVecInfinitePlaceEmbeddingEqTop
import Definitions.hex_f3.hex_17.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_TraceConjDotProductEqSumInfinitePlaces
import Definitions.hex_c0.hex_d7.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ReMulSignatureIPosOfHermitianTraceFormula
import Definitions.hex_4d.hex_e8.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_FinrankArchimedeanEqTwoMulDim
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


