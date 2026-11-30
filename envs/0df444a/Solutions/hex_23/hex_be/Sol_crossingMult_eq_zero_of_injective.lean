-- Prove2me | solution 1 for crossingMult_eq_zero_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:27.119975+00:00
-- url     : https://prove2.me/submissions/c44ab030-fa66-49d3-a23f-859f9a5f1d7a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {U : ℝ → E →L[ℂ] E} {α t : ℝ}
    (h : ∀ y, y ≠ 0 → (U t - exp (α * I) • 1) y ≠ 0) : crossingMult U α t = 0 := by
  have hker : LinearMap.ker ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)
      = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    by_contra hy0
    exact h y hy0 hy
  have e : crossingMult U α t = (Module.rank ℂ (LinearMap.ker
      ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E))).toENat := rfl
  rw [e, hker, rank_bot, map_zero]
