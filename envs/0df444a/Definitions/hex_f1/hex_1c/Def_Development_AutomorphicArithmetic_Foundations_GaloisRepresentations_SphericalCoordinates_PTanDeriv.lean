-- Prove2me | Definitions.hex_f1.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PTanDeriv
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PTanDeriv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:40:50.395745+00:00
-- url     : https://prove2.me/theorems/f11c1a44-1b70-5c4c-a9ed-4d216562e5ff
-- title:
--   PTan Deriv
-- statement:
--   Definitions and structural lemmas for PTan Deriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PTanDeriv.lean

import Definitions.hex_79.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_DetOfCharpoly
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU Filter Topology
open scoped Matrix
open GlobalTheory.HodgeCoh GlobalTheory.CechDR
namespace UpperTheory.Gal.W2
end UpperTheory.Gal.W2


