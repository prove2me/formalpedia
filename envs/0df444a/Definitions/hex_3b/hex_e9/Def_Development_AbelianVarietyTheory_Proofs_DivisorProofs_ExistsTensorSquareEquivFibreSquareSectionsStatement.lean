-- Prove2me | Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSquareEquivFibreSquareSectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSquareEquivFibreSquareSectionsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:23:39.721991+00:00
-- url     : https://prove2.me/theorems/3be9224e-fc9e-56bf-b43f-6ee650a1b5a1
-- title:
--   Exists Tensor Square Equiv Fibre Square Sections Statement
-- statement:
--   Definitions and structural lemmas for Exists Tensor Square Equiv Fibre Square Sections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorSquareEquivFibreSquareSectionsStatement.lean

import Mathlib
import Definitions.hex_b9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSquareEquivFibreSquareSections
import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LBDescent
open TensorProduct


