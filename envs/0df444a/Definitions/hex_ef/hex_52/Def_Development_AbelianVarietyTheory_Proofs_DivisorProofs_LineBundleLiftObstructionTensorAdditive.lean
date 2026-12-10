-- Prove2me | Definitions.hex_ef.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionTensorAdditive
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionTensorAdditive
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T12:46:33.8928+00:00
-- url     : https://prove2.me/theorems/ef52a4f7-337f-5c88-806a-995491e0f186
-- title:
--   Line Bundle Lift Obstruction Tensor Additive
-- statement:
--   Definitions and structural lemmas for Line Bundle Lift Obstruction Tensor Additive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleLiftObstructionTensorAdditive.lean

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_c5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinement
import Definitions.hex_1e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineBundleFrameOnBasisLineBundleCechTensorStatement
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionRefineFinerBasisStatement
import Definitions.hex_99.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigOneAddMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LBObs
end GlobalTheory.LBObs


