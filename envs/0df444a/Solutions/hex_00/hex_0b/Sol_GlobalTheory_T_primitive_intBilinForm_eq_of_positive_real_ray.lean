-- Prove2me | solution 1 for GlobalTheory.T.primitive_intBilinForm_eq_of_positive_real_ray
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:19:56.801786+00:00
-- url     : https://prove2.me/submissions/74037947-7eaa-445f-98fc-4100c46d8b91

import Mathlib
import Definitions.hex_e7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveIntBilinFormEqOfPositiveRealRay
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_40.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveIntBilinFormEqOfPositiveRealRayStatement
import Theorems.hex_4b.hex_99.Thm_GlobalTheory_PrimRay_eq_of_toReal_eq_smul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution : ∀ {X : Type} [AddCommGroup X] (x y : LinearMap.BilinForm ℤ X) (d : ℝ), 0 < d →
  (∀ (k : ℕ) (β' : LinearMap.BilinForm ℤ X), (k : ℤ) • β' = x → k = 1) → (∀ (k : ℕ) (β' : LinearMap.BilinForm ℤ X), (k : ℤ) • β' = y → k = 1) →
  toReal x = d • toReal y → x = y ∧ d = 1 := by
  first | exact @GlobalTheory.PrimRay.eq_of_toReal_eq_smul | exact GlobalTheory.PrimRay.eq_of_toReal_eq_smul | (intros; apply GlobalTheory.PrimRay.eq_of_toReal_eq_smul <;> assumption)
end _root_.GlobalTheory.T
