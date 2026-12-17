-- Prove2me | solution 1 for Sublemma.MO.mo_335696
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:24.846859+00:00
-- url     : https://prove2.me/submissions/6776bbc6-7be0-40a4-bda8-b484e2d0b1bd

import Mathlib

set_option autoImplicit false

/-! A line meets a circle in at most two points. With a ≠ 0, eliminating x from
the line equation gives (yᵢ - yⱼ) * ((a² + b²)(yᵢ + yⱼ) - 2bc) = 0 for any two
of the points; three pairwise distinct ordinates would force y₂ = y₃. The case
b ≠ 0 follows by swapping the two coordinates. -/

namespace OMA.P_mo_335696

theorem pair (a b c r xi yi xj yj : ℝ)
    (hi : a*xi+b*yi=c) (hj : a*xj+b*yj=c)
    (ki : xi^2+yi^2=r^2) (kj : xj^2+yj^2=r^2) :
    (yi - yj) * ((a^2+b^2)*(yi+yj) - 2*b*c) = 0 := by
  linear_combination a^2 * (ki - kj) - (a*xi + c - b*yi) * hi + (a*xj + c - b*yj) * hj

theorem same_x (a b c xi yi xj yj : ℝ) (ha : a ≠ 0)
    (hi : a*xi+b*yi=c) (hj : a*xj+b*yj=c) (hy : yi = yj) : xi = xj := by
  subst hy
  exact mul_left_cancel₀ ha (by linarith)

theorem key (a b c r x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) (ha : a ≠ 0)
    (h1 : a*x₁+b*y₁=c) (h2 : a*x₂+b*y₂=c) (h3 : a*x₃+b*y₃=c)
    (k1 : x₁^2+y₁^2=r^2) (k2 : x₂^2+y₂^2=r^2) (k3 : x₃^2+y₃^2=r^2) :
    (x₁=x₂ ∧ y₁=y₂) ∨ (x₁=x₃ ∧ y₁=y₃) ∨ (x₂=x₃ ∧ y₂=y₃) := by
  have hab : (0:ℝ) < a^2 + b^2 := by positivity
  by_cases e12 : y₁ = y₂
  · exact Or.inl ⟨same_x a b c x₁ y₁ x₂ y₂ ha h1 h2 e12, e12⟩
  by_cases e13 : y₁ = y₃
  · exact Or.inr (Or.inl ⟨same_x a b c x₁ y₁ x₃ y₃ ha h1 h3 e13, e13⟩)
  have p12 := pair a b c r x₁ y₁ x₂ y₂ h1 h2 k1 k2
  have p13 := pair a b c r x₁ y₁ x₃ y₃ h1 h3 k1 k3
  have q12 := (mul_eq_zero.mp p12).resolve_left (sub_ne_zero.mpr e12)
  have q13 := (mul_eq_zero.mp p13).resolve_left (sub_ne_zero.mpr e13)
  have e23 : y₂ = y₃ := by
    have h : (a^2+b^2) * (y₂ - y₃) = 0 := by linear_combination q12 - q13
    have := (mul_eq_zero.mp h).resolve_left hab.ne'
    linarith
  exact Or.inr (Or.inr ⟨same_x a b c x₂ y₂ x₃ y₃ ha h2 h3 e23, e23⟩)

end OMA.P_mo_335696

theorem solution : ∀ (a b c r : ℝ) (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ),
  (a ≠ 0 ∨ b ≠ 0) →
  a*x₁+b*y₁=c → a*x₂+b*y₂=c → a*x₃+b*y₃=c →
  x₁^2+y₁^2=r^2 → x₂^2+y₂^2=r^2 → x₃^2+y₃^2=r^2 →
  (x₁=x₂ ∧ y₁=y₂) ∨ (x₁=x₃ ∧ y₁=y₃) ∨ (x₂=x₃ ∧ y₂=y₃) := by
  intro a b c r x₁ y₁ x₂ y₂ x₃ y₃ hab h1 h2 h3 k1 k2 k3
  rcases hab with ha | hb
  · exact OMA.P_mo_335696.key a b c r x₁ y₁ x₂ y₂ x₃ y₃ ha h1 h2 h3 k1 k2 k3
  · have s := OMA.P_mo_335696.key b a c r y₁ x₁ y₂ x₂ y₃ x₃ hb
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    rcases s with s | s | s
    · exact Or.inl s.symm
    · exact Or.inr (Or.inl s.symm)
    · exact Or.inr (Or.inr s.symm)
