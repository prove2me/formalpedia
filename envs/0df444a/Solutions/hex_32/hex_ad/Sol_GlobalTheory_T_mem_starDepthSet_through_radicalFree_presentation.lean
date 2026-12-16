-- Prove2me | solution 1 for GlobalTheory.T.mem_starDepthSet_through_radicalFree_presentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:58:51.897175+00:00
-- url     : https://prove2.me/submissions/e5e44323-daab-4755-b563-b880efac10b5

import Mathlib
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_11.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentationStatement
import Theorems.hex_99.hex_24.Thm_GlobalTheory_PolFan_mem_depthSet_of_rcone
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (bar : O → O) (ψ w : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) (v : LinearMap.BilinForm ℤ X) (t : ℝ), IsCell bar ψ γ → B ∈ rcone γ → v ∈ balForms bar X → (∀ y, 0 ≤ v y y) → w.evalZ v = 1 → InRCone γ v → 0 < t → B - t • toReal v ∈ rcone γ → ∀ (n : ℕ) (π : (Fin n → O) →ₗ[O] X), Function.Surjective π → t ∈ depthSet bar ψ w n (fun a b => B (π a) (π b)) := by
  first | exact @GlobalTheory.PolFan.mem_depthSet_of_rcone | exact GlobalTheory.PolFan.mem_depthSet_of_rcone | (intros; apply GlobalTheory.PolFan.mem_depthSet_of_rcone <;> assumption)
end _root_.GlobalTheory.T
