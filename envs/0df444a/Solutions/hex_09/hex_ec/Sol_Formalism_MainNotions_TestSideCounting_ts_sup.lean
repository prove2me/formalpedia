-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.ts_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:52:06.992948+00:00
-- url     : https://prove2.me/submissions/1ec1813b-34c4-405b-abaa-a46e8bb26916

import Definitions.hex_7f.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoTopStepOfPair
import Definitions.hex_e8.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfThree
import Theorems.hex_de.hex_c5.Thm_Formalism_MainNotions_Pf14_mem_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
variable (p n' : ℕ) {W Qq O Kf : Type} [CommRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [Field Kf]
  [Algebra O Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (w : O) {m : ℕ} (r : ℕ)
variable (TT : Finset (Fin n')) (d : Fin n' → ℕ) (rest lam : Fin n' → Fin (m + 1) → ℤ)
variable {p n' ι σ w r}
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {X : Fin n' → Fin (m + 1) → ℤ} {Ψ : Module.Dual Kf (Vsp Kf X) ≃ₗ[Kf] Vsp Kf X}
    {A : Submodule O (Module.Dual Kf (Vsp Kf X))} {B : Submodule O (Vsp Kf X)} {κ : ℕ}
    (h : scale ((p : Kf) ^ (κ : ℤ)) B ≤ A.map (Ψ.toLinearMap.restrictScalars O)) :
    ∀ y ∈ B, Ψ.symm ((p : Kf) ^ κ • y) ∈ A := by
  intro y hy
  obtain ⟨T, hT, hTe⟩ := h (mem_scale.2 ⟨y, hy, rfl⟩)
  have : Ψ T = (p : Kf) ^ κ • y := by rw [← zpow_natCast]; exact hTe
  rw [← this, Ψ.symm_apply_apply]
  exact hT
end Formalism.MainNotions.TestSideCounting
