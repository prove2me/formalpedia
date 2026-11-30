-- Prove2me | solution 1 for UnitaryThetaMoves.norm_inv_mul_charRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:30:31.290133+00:00
-- url     : https://prove2.me/submissions/ba34f7a6-3ecd-406a-8a2d-5776503a7660

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
import Theorems.hex_74.hex_3e.Thm_UnitaryThetaMoves_norm_chiRatio
import Theorems.hex_33.hex_f4.Thm_UnitaryThetaMoves_norm_sqrt_idx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
variable {V : Type*} [Fintype V]
namespace UnitaryThetaMoves
theorem _root_.solution (χ : Γ →* Cˣ) (H : Subgroup Γ) (hχH : ∀ h ∈ H, χ h = 1)
    (M M' : ℕ) (t : V → Γ) (Q : V → ℕ) (a a' : V → ℤ) (dg dg' dg₁ dg₂ u u' : Γ)
    (hu : u ∈ H) (hu' : u' ∈ H)
    (hk : dg₁ = dg * (∏ v, t v ^ a v) * u) (hk' : dg₂ = dg' * (∏ v, t v ^ a' v) * u')
    (hQ : ∀ v, (Q v : C) ≠ 0) (ht : ∀ v, ‖((χ (t v) : Cˣ) : C)‖ = ‖(Q v : C)‖)
    (n : ℕ) (hn : (n : C) = ∏ v, (Q v : C) ^ idxExp M M' (a v) (a' v)) (s : C) (hs : s * s = n) :
    ‖s⁻¹ * chiRatio χ M M' dg dg' dg₁ dg₂‖ = 1 := by
  have hQn : ∀ v, ‖(Q v : C)‖ ≠ 0 := fun v => norm_ne_zero_iff.mpr (hQ v)
  rw [norm_mul, norm_inv, norm_sqrt_idx M M' Q a a' hQ n hn s hs,
    norm_chiRatio χ H hχH M M' t Q a a' dg dg' dg₁ dg₂ u u' hu hu' hk hk' hQ ht]
  exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (hQn v))
end UnitaryThetaMoves
