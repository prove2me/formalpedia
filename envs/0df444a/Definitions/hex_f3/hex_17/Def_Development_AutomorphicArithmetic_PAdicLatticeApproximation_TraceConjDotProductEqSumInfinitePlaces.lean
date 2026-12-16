-- Prove2me | Definitions.hex_f3.hex_17.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_TraceConjDotProductEqSumInfinitePlaces
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_TraceConjDotProductEqSumInfinitePlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:20:47.375941+00:00
-- url     : https://prove2.me/theorems/f3173ca8-a5cc-5a39-b86c-9a04ba4e9710
-- title:
--   Trace Conj Dot Product Eq Sum Infinite Places
-- statement:
--   Definitions and structural lemmas for Trace Conj Dot Product Eq Sum Infinite Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/TraceConjDotProductEqSumInfinitePlaces.lean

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


