-- Prove2me | solution 1 for norm_isometry_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:06:34.572348+00:00
-- url     : https://prove2.me/submissions/ad776015-7781-41e5-a3f6-de095c37037e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
omit [CompleteSpace E] [FiniteDimensional ℂ F]
theorem _root_.solution {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (hπι : ∀ x, π (ι x) = x) (y : F) :
    ‖ι y‖ = ‖y‖ := by
  have h : ⟪ι y, ι y⟫_ℂ = ⟪y, y⟫_ℂ := by rw [hadj, hπι]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖ι y‖ ^ 2 = ‖y‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'
