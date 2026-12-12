-- Prove2me | Definitions.hex_f4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCoordinateValueEqOfMapsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCoordinateValueEqOfMapsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:56:38.66435+00:00
-- url     : https://prove2.me/theorems/f4633f23-ef79-5342-bc4f-88779aebcf7a
-- title:
--   Torus Coordinate Value Eq Of Maps Statement
-- statement:
--   Definitions and structural lemmas for Torus Coordinate Value Eq Of Maps Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusCoordinateValueEqOfMapsStatement.lean

import Mathlib
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCoordinateValueEqOfMaps
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMap
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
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


