-- Prove2me | solution 1 for GlobalTheory.T.isAbelianVarietyAmpleClass_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:33:58.337481+00:00
-- url     : https://prove2.me/submissions/851a2d17-c1c6-433d-9b6f-78bcf755d7f7

import Mathlib
import Definitions.hex_47.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianVarietyAmpleClassAdd
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianVarietyAmpleClassAddStatement
import Theorems.hex_91.hex_39.Thm_GlobalTheory_AV_isAmpleCls_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (A : AbVar K) (c d : Pic A.X.left), IsAmpleCls c → IsAmpleCls d → IsAmpleCls (c + d) := by
  first | exact @GlobalTheory.AV.isAmpleCls_add | exact GlobalTheory.AV.isAmpleCls_add | (intros; apply GlobalTheory.AV.isAmpleCls_add <;> assumption)
end _root_.GlobalTheory.T
