-- Prove2me | Definitions.hex_25.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BimultiplicativeTauOfThetaExpansionPsiRelationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BimultiplicativeTauOfThetaExpansionPsiRelationStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T19:58:53.499266+00:00
-- url     : https://prove2.me/theorems/2504b37b-0a10-56d4-9941-613f8166d3e2
-- title:
--   Bimultiplicative Tau Of Theta Expansion Psi Relation Statement
-- statement:
--   Definitions and structural lemmas for Bimultiplicative Tau Of Theta Expansion Psi Relation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/BimultiplicativeTauOfThetaExpansionPsiRelationStatement.lean

import Mathlib
import Definitions.hex_f2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BimultiplicativeTauOfThetaExpansionPsiRelation
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU


