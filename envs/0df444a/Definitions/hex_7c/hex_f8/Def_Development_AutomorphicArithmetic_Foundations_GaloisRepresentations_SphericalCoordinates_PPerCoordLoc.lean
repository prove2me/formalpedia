-- Prove2me | Definitions.hex_7c.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPerCoordLoc
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPerCoordLoc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:43:44.046579+00:00
-- url     : https://prove2.me/theorems/7cf8e6c7-a147-5170-b8fe-1b44d7aa16ba
-- title:
--   PPer Coord Loc
-- statement:
--   Definitions and structural lemmas for PPer Coord Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPerCoordLoc.lean

import Mathlib
import Definitions.hex_79.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_DetOfCharpoly
import Definitions.hex_62.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerCoordExists
import Theorems.hex_ee.hex_ed.Thm_GlobalTheory_PeriodCoord_realMap_apply
import Theorems.hex_41.hex_bb.Thm_GlobalTheory_PeriodCoord_realMap_inj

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
open GlobalTheory.PeriodCoord (realMap realMap_apply realMap_inj colMat)
namespace UpperTheory.Gal.W2
end UpperTheory.Gal.W2


