-- Prove2me | Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordConstantOnProjectionFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordConstantOnProjectionFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:40:18.704369+00:00
-- url     : https://prove2.me/theorems/c05e810c-338a-570e-8055-bfcf3f4c7157
-- title:
--   Closed Fibre Product Coord Constant On Projection Fibre Statement
-- statement:
--   Definitions and structural lemmas for Closed Fibre Product Coord Constant On Projection Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreProductCoordConstantOnProjectionFibreStatement.lean

import Mathlib
import Definitions.hex_04.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordConstantOnProjectionFibre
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


