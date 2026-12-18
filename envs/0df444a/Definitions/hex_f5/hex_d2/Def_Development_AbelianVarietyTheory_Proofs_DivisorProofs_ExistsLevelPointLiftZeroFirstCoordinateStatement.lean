-- Prove2me | Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointLiftZeroFirstCoordinateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointLiftZeroFirstCoordinateStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:05:13.714801+00:00
-- url     : https://prove2.me/theorems/f5d243b4-7269-51e2-b2da-1027eba872b4
-- title:
--   Exists Level Point Lift Zero First Coordinate Statement
-- statement:
--   Definitions and structural lemmas for Exists Level Point Lift Zero First Coordinate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelPointLiftZeroFirstCoordinateStatement.lean

import Mathlib
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointLiftZeroFirstCoordinate
import Definitions.hex_05.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodGens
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


