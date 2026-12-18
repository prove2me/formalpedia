-- Prove2me | Definitions.hex_2c.hex_67.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFixLoc
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFixLoc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:26:56.700509+00:00
-- url     : https://prove2.me/theorems/2c676c63-2dbf-5c39-ba98-54d803b2d949
-- title:
--   PFix Loc
-- statement:
--   Definitions and structural lemmas for PFix Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PFixLoc.lean

import Definitions.hex_ac.hex_dc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_HeckeFixedPointCMCycleClass
import Definitions.hex_30.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactOfQProj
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


