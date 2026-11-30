-- Prove2me | solution 1 for apply_ne_zero_of_approx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:21:09.292082+00:00
-- url     : https://prove2.me/submissions/5bd0cf1f-4a92-4c6e-b0ec-3ff448fe5a8d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_07.hex_b0.Thm_norm_isometry_apply
public import Theorems.hex_d7.hex_f7.Thm_norm_sub_smul_le_of_approx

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
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (hπι : ∀ x, π (ι x) = x)
    (V : F →L[ℂ] F) (U : E →L[ℂ] E) {ε c : ℝ}
    (h : ‖ι ∘L V ∘L π + (1 - ι ∘L π) - U‖ ≤ ε)
    (hεc : ε < c) {z : ℂ} (hU : ∀ x, c * ‖x‖ ≤ ‖(U - z • 1) x‖) (y : F) (hy : y ≠ 0) :
    (V - z • 1) y ≠ 0 := by
  intro h0
  have h1 := (norm_sub_smul_le_of_approx hadj hπι V U h z y).1
  rw [h0, norm_zero, zero_add] at h1
  have h2 := hU (ι y)
  rw [norm_isometry_apply hadj hπι] at h2
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  nlinarith
