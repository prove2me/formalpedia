-- Prove2me | Definitions.hex_39.hex_ee.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsGlobalApproxOfLocalModPPowConj
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsGlobalApproxOfLocalModPPowConj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:28:51.494539+00:00
-- url     : https://prove2.me/theorems/39ee9573-7b4c-551f-80f3-279aa0d441f7
-- title:
--   Exists Global Approx Of Local Mod PPow Conj
-- statement:
--   Definitions and structural lemmas for Exists Global Approx Of Local Mod PPow Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsGlobalApproxOfLocalModPPowConj.lean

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


