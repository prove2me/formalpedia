-- Prove2me | solution 1 for CortildKetels2026.sc_imp_PL
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:13:14.041042+00:00
-- url     : https://prove2.me/submissions/e78ac5d7-5e2a-4a52-8725-b44bbe8a1a0a

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient
open CortildKetels2026

namespace CortildKetels2026

theorem sc_imp_PL_arch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (μ : ℝ) (hμ : 0 < μ) (hsc : StronglyConvexGrad μ f) :
    PLIneq μ f := by
  have key : ∀ x y, f x - ‖∇ f x‖ ^ 2 / (2 * μ) ≤ f y := by
    intro x y
    have h := hsc x y
    have hcs : -(‖∇ f x‖ * ‖y - x‖) ≤ ⟪∇ f x, y - x⟫ := by
      have := abs_real_inner_le_norm (∇ f x) (y - x)
      linarith [neg_abs_le ⟪∇ f x, y - x⟫]
    rw [norm_sub_rev x y] at h
    set g := ‖∇ f x‖
    set t := ‖y - x‖
    have hsq : 0 ≤ (μ * t - g) ^ 2 / (2 * μ) := by positivity
    have hexp : (μ * t - g) ^ 2 / (2 * μ) = μ / 2 * t ^ 2 - g * t + g ^ 2 / (2 * μ) := by
      field_simp; ring
    linarith
  refine ⟨⟨f 0 - ‖∇ f 0‖ ^ 2 / (2 * μ), ?_⟩, ?_⟩
  · rintro _ ⟨y, rfl⟩; exact key 0 y
  · intro x
    have : f x - ‖∇ f x‖ ^ 2 / (2 * μ) ≤ ⨅ y, f y := le_ciInf (key x)
    linarith

end CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CortildKetels2026 in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (μ : ℝ) (hμ : 0 < μ) (hsc : StronglyConvexGrad μ f) :
    PLIneq μ f := by
  apply CortildKetels2026.sc_imp_PL_arch <;> assumption
