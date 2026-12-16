-- Prove2me | Definitions.hex_36.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PRegSep
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PRegSep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:55:04.847641+00:00
-- url     : https://prove2.me/theorems/36d369c2-f4d7-5741-ad21-f9b4aa580a2f
-- title:
--   PReg Sep
-- statement:
--   Definitions and structural lemmas for PReg Sep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PRegSep.lean

import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyOfRegAfOfFixL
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


