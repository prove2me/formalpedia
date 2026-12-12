-- Prove2me | Definitions.hex_16.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordinateIndependentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordinateIndependentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:08:40.142772+00:00
-- url     : https://prove2.me/theorems/1632cad5-a38b-5b98-92ff-5bc6e2d92fc5
-- title:
--   Closed Fibre Product Coordinate Independent Statement
-- statement:
--   Definitions and structural lemmas for Closed Fibre Product Coordinate Independent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreProductCoordinateIndependentStatement.lean

import Mathlib
import Definitions.hex_df.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordinateIndependent
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


