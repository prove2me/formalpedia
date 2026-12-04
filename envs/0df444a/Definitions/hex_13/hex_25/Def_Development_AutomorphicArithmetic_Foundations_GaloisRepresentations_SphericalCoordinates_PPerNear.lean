-- Prove2me | Definitions.hex_13.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPerNear
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPerNear
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:13:49.648606+00:00
-- url     : https://prove2.me/theorems/13251867-262c-5c92-9d50-185c54dc7f9d
-- title:
--   PPer Near
-- statement:
--   Definitions and structural lemmas for PPer Near, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPerNear.lean

import Definitions.hex_79.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_DetOfCharpoly
import Definitions.hex_ef.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannRelationConverseConjAffineStatement
import Definitions.hex_65.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPosDefHermFormNearZeroMatrixStatement
import Definitions.hex_c5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPeriodMapCompInjectiveRealLinearStatement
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
open GlobalTheory.PerCoordU GlobalTheory.PeriodCoord
namespace UpperTheory.Gal.W2
end UpperTheory.Gal.W2


