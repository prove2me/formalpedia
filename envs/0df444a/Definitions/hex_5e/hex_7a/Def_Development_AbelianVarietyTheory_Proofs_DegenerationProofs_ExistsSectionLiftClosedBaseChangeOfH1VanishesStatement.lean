-- Prove2me | Definitions.hex_5e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionLiftClosedBaseChangeOfH1VanishesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionLiftClosedBaseChangeOfH1VanishesStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:10:05.506791+00:00
-- url     : https://prove2.me/theorems/5e7a21ab-b0c9-55a4-b3f1-ff69581f0d0b
-- title:
--   Exists Section Lift Closed Base Change Of H1 Vanishes Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Lift Closed Base Change Of H1 Vanishes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSectionLiftClosedBaseChangeOfH1VanishesStatement.lean

import Mathlib
import Definitions.hex_35.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionLiftClosedBaseChangeOfH1Vanishes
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


