-- Prove2me | Definitions.hex_69.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolAVPointDefinedOverOfCoordsProportionalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolAVPointDefinedOverOfCoordsProportionalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:34:54.829136+00:00
-- url     : https://prove2.me/theorems/69e7bb01-d107-5a96-b990-70b1d72fb019
-- title:
--   Pol AVPoint Defined Over Of Coords Proportional Statement
-- statement:
--   Definitions and structural lemmas for Pol AVPoint Defined Over Of Coords Proportional Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolAVPointDefinedOverOfCoordsProportionalStatement.lean

import Mathlib
import Definitions.hex_21.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolAVPointDefinedOverOfCoordsProportional
import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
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


