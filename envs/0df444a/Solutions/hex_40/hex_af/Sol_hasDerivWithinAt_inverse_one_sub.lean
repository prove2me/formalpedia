-- Prove2me | solution 1 for hasDerivWithinAt_inverse_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:19.348455+00:00
-- url     : https://prove2.me/submissions/95e091c2-11ee-4303-80b2-1dcd7569c6d6

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
theorem _root_.solution {W : ℝ → E →L[ℂ] E} {W' : E →L[ℂ] E} {s : Set ℝ}
    {t : ℝ} (h : HasDerivWithinAt W W' s t) (hu : IsUnit (1 - W t)) :
    HasDerivWithinAt (fun τ => Ring.inverse (1 - W τ))
      (Ring.inverse (1 - W t) * W' * Ring.inverse (1 - W t)) s t := by
  obtain ⟨u, hu⟩ := hu
  have h1 : HasDerivWithinAt (fun τ => 1 - W τ) (-W') s t := by
    simpa using h.const_sub 1
  have h3 : HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℂ] E)
      (↑u⁻¹ : E →L[ℂ] E) ↑u⁻¹) (1 - W t) := hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have h2 := h3.comp_hasDerivWithinAt t h1
  refine (fun {f₁ f₂ d₁ d₂ s x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivWithinAt f₂ d₂ s x) =>
    (by subst ef; subst ed; exact h : HasDerivWithinAt f₁ d₁ s x)) ?_ ?_ h2
  · funext τ
    rfl
  · rw [← hu, Ring.inverse_unit]
    simp [ContinuousLinearMap.mulLeftRight_apply]
