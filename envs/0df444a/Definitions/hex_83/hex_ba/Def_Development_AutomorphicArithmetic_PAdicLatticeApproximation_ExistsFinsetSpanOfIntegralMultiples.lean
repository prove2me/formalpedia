-- Prove2me | Definitions.hex_83.hex_ba.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsFinsetSpanOfIntegralMultiples
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsFinsetSpanOfIntegralMultiples
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:35:28.481343+00:00
-- url     : https://prove2.me/theorems/83ba216f-f5f6-5772-9891-13b3eed3b437
-- title:
--   Exists Finset Span Of Integral Multiples
-- statement:
--   Definitions and structural lemmas for Exists Finset Span Of Integral Multiples, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsFinsetSpanOfIntegralMultiples.lean

import Definitions.hex_2f.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFrameEx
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


