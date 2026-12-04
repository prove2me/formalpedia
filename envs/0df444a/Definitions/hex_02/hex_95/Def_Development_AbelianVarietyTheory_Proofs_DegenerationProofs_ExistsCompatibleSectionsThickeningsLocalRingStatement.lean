-- Prove2me | Definitions.hex_02.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompatibleSectionsThickeningsLocalRingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompatibleSectionsThickeningsLocalRingStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:42:07.552298+00:00
-- url     : https://prove2.me/theorems/0295b1b8-c913-5b27-b56e-6b1ed06db190
-- title:
--   Exists Compatible Sections Thickenings Local Ring Statement
-- statement:
--   Definitions and structural lemmas for Exists Compatible Sections Thickenings Local Ring Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCompatibleSectionsThickeningsLocalRingStatement.lean

import Mathlib
import Definitions.hex_79.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompatibleSectionsThickeningsLocalRing
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


