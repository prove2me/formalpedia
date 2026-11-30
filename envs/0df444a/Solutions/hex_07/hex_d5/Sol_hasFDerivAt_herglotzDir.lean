-- Prove2me | solution 1 for hasFDerivAt_herglotzDir
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:23:27.387708+00:00
-- url     : https://prove2.me/submissions/4c2aeeec-d6e7-4ff3-8c5a-4205ac1edc98

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (k : ℝ) (a : CircFun) (z : ℂ) :
    HasFDerivAt (herglotzDir k a)
      ((ContinuousLinearMap.mul ℝ CircFun (herglotzDir k a z)) ∘L herglotzPhase k) z := by
  have h1 := hasFDerivAt_exp (𝕂 := ℝ) (𝔸 := CircFun) (x := herglotzPhase k z)
  have h2 := h1.comp z (herglotzPhase k).hasFDerivAt
  have h3 := (ContinuousLinearMap.mul ℝ CircFun a).hasFDerivAt.comp z h2
  refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasFDerivAt f₂ d₂ x) =>
    (by subst ef; subst ed; exact h : HasFDerivAt f₁ d₁ x)) ?_ ?_ h3
  · funext w; ext φ
    simp [herglotzDir, mul_apply_eq_comp, smul_apply, smul_eq_mul, mul_assoc]
  · apply ContinuousLinearMap.ext; intro w; ext φ
    simp [herglotzDir, mul_apply_eq_comp, smul_apply, smul_eq_mul, mul_assoc]
