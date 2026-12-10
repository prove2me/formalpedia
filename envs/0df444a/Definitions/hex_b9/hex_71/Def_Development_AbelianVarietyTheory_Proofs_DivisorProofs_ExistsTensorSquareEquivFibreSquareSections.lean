-- Prove2me | Definitions.hex_b9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSquareEquivFibreSquareSections
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSquareEquivFibreSquareSections
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T05:11:30.005365+00:00
-- url     : https://prove2.me/theorems/b971766f-db31-5937-80a0-71d92a053a5b
-- title:
--   Exists Tensor Square Equiv Fibre Square Sections
-- statement:
--   Definitions and structural lemmas for Exists Tensor Square Equiv Fibre Square Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorSquareEquivFibreSquareSections.lean

import Mathlib
import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
import Definitions.hex_7b.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_Affine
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LBDescent
end GlobalTheory.LBDescent


