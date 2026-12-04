-- Prove2me | Definitions.hex_8e.hex_81.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PDetOfCharpoly
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PDetOfCharpoly
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:33:51.173475+00:00
-- url     : https://prove2.me/theorems/8e81a730-6cb1-5d06-b13b-868b08c6c537
-- title:
--   PDet Of Charpoly
-- statement:
--   Definitions and structural lemmas for PDet Of Charpoly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PDetOfCharpoly.lean

import Definitions.hex_79.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_DetOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU Filter Topology
open scoped Matrix
open GlobalTheory.HodgeCoh GlobalTheory.CechDR Polynomial UpperTheory.Gal.W2


