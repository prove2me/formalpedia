-- Prove2me | Definitions.hex_68.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodsMonomialFamilyCoordsOverBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodsMonomialFamilyCoordsOverBaseStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:18:45.123143+00:00
-- url     : https://prove2.me/theorems/68e12321-a77a-5bc5-bc10-95581f56d579
-- title:
--   Exists Periods Monomial Family Coords Over Base Statement
-- statement:
--   Definitions and structural lemmas for Exists Periods Monomial Family Coords Over Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodsMonomialFamilyCoordsOverBaseStatement.lean

import Mathlib
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodsMonomialFamilyCoordsOverBase
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


