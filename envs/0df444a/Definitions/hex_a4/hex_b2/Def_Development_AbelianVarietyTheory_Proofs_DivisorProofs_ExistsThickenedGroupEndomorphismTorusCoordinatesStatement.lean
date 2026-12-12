-- Prove2me | Definitions.hex_a4.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThickenedGroupEndomorphismTorusCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThickenedGroupEndomorphismTorusCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:26:54.449894+00:00
-- url     : https://prove2.me/theorems/a4b21d49-46de-5d45-a725-417f09d365bf
-- title:
--   Exists Thickened Group Endomorphism Torus Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Exists Thickened Group Endomorphism Torus Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThickenedGroupEndomorphismTorusCoordinatesStatement.lean

import Mathlib
import Definitions.hex_b5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThickenedGroupEndomorphismTorusCoordinates
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCoordEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum.EndThick


