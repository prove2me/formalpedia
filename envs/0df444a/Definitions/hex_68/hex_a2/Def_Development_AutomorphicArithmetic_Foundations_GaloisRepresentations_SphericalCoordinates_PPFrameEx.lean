-- Prove2me | Definitions.hex_68.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPFrameEx
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPFrameEx
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T13:03:34.233484+00:00
-- url     : https://prove2.me/theorems/68a212fb-12b7-529b-b3d2-b077273d6233
-- title:
--   PPFrame Ex
-- statement:
--   Definitions and structural lemmas for PPFrame Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPFrameEx.lean

import Definitions.hex_2f.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFrameEx
import Definitions.hex_39.hex_ee.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsGlobalApproxOfLocalModPPowConj
import Definitions.hex_26.hex_63.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsBoundedDenominatorOfLocalIntegralityConj
import Definitions.hex_83.hex_ba.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsFinsetSpanOfIntegralMultiples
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
namespace UpperTheory.Gal.W2.HermitianFrame
variable {F K : Type} [Field F] [Field K] {n : ℕ}
end UpperTheory.Gal.W2.HermitianFrame


