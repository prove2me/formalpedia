-- Prove2me | Definitions.hex_4d.hex_e8.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_FinrankArchimedeanEqTwoMulDim
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_FinrankArchimedeanEqTwoMulDim
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:15:49.783942+00:00
-- url     : https://prove2.me/theorems/4de87d8d-a226-5f0e-bb5f-834e0589fdf2
-- title:
--   Finrank Archimedean Eq Two Mul Dim
-- statement:
--   Definitions and structural lemmas for Finrank Archimedean Eq Two Mul Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/FinrankArchimedeanEqTwoMulDim.lean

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


