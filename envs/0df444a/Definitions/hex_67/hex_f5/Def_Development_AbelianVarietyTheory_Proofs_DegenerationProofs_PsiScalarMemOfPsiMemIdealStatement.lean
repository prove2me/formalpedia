-- Prove2me | Definitions.hex_67.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiScalarMemOfPsiMemIdealStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiScalarMemOfPsiMemIdealStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T09:40:26.226296+00:00
-- url     : https://prove2.me/theorems/67f5dfd6-46e0-54e8-969e-0826ec911145
-- title:
--   Psi Scalar Mem Of Psi Mem Ideal Statement
-- statement:
--   Definitions and structural lemmas for Psi Scalar Mem Of Psi Mem Ideal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PsiScalarMemOfPsiMemIdealStatement.lean

import Mathlib
import Definitions.hex_51.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiScalarMemOfPsiMemIdeal
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
open GlobalTheory.PsiRing


