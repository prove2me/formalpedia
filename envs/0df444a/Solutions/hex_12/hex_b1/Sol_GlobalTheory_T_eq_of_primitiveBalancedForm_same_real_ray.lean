-- Prove2me | solution 1 for GlobalTheory.T.eq_of_primitiveBalancedForm_same_real_ray
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:35:27.855499+00:00
-- url     : https://prove2.me/submissions/b787e67a-e217-4333-a3d7-a3cc8a3cdb32

import Mathlib
import Definitions.hex_fe.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPrimitiveBalancedFormSameRealRay
import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_3f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPrimitiveBalancedFormSameRealRayStatement
import Theorems.hex_bc.hex_b6.Thm_GlobalTheory_PolFan_SmoothEnd_eq_of_isPrim_of_toReal_eq_smul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] (bar : O → O) {X : Type} [AddCommGroup X] [Module O X] (x y : LinearMap.BilinForm ℤ X)
    (hx : x ∈ balForms bar X) (hy : y ∈ balForms bar X), IsPrim bar (⟨x, hx⟩ : balForms bar X) →
    IsPrim bar (⟨y, hy⟩ : balForms bar X) → ∀ b : ℝ, 0 < b → toReal x = b • toReal y → x = y := by
  first | exact @GlobalTheory.PolFan.SmoothEnd.eq_of_isPrim_of_toReal_eq_smul | exact GlobalTheory.PolFan.SmoothEnd.eq_of_isPrim_of_toReal_eq_smul | (intros; apply GlobalTheory.PolFan.SmoothEnd.eq_of_isPrim_of_toReal_eq_smul <;> assumption)
end _root_.GlobalTheory.T
