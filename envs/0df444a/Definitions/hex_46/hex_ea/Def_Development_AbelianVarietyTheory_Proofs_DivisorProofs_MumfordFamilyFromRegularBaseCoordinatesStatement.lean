-- Prove2me | Definitions.hex_46.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordFamilyFromRegularBaseCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordFamilyFromRegularBaseCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T04:59:32.682266+00:00
-- url     : https://prove2.me/theorems/46eae989-739c-5059-adf9-606383147f63
-- title:
--   Mumford Family From Regular Base Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Mumford Family From Regular Base Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordFamilyFromRegularBaseCoordinatesStatement.lean

import Mathlib
import Definitions.hex_de.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordFamilyFromRegularBaseCoordinates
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


