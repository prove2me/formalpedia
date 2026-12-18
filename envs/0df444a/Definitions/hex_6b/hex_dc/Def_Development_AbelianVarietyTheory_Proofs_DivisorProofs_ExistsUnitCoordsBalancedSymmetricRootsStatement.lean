-- Prove2me | Definitions.hex_6b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitCoordsBalancedSymmetricRootsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitCoordsBalancedSymmetricRootsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:22:48.699815+00:00
-- url     : https://prove2.me/theorems/6bdc4592-517e-55b1-bbdd-6dc5c0a23dd7
-- title:
--   Exists Unit Coords Balanced Symmetric Roots Statement
-- statement:
--   Definitions and structural lemmas for Exists Unit Coords Balanced Symmetric Roots Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitCoordsBalancedSymmetricRootsStatement.lean

import Mathlib
import Definitions.hex_15.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitCoordsBalancedSymmetricRoots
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


