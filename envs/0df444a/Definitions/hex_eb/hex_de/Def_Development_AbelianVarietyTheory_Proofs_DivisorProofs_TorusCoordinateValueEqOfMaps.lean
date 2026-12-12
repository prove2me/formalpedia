-- Prove2me | Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCoordinateValueEqOfMaps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCoordinateValueEqOfMaps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:28:24.565118+00:00
-- url     : https://prove2.me/theorems/ebde5bd9-6c29-55d2-9553-e651ec326163
-- title:
--   Torus Coordinate Value Eq Of Maps
-- statement:
--   Definitions and structural lemmas for Torus Coordinate Value Eq Of Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusCoordinateValueEqOfMaps.lean

import Mathlib
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMap
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Mum
end GlobalTheory.Mum


