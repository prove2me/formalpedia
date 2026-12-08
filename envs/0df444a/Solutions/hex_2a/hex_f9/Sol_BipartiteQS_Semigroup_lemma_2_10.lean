-- Prove2me | solution 1 for BipartiteQS.Semigroup.lemma_2_10
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:13:20.268476+00:00
-- url     : https://prove2.me/submissions/29605d00-ee78-42fe-8a49-c106546ca620

import Mathlib

set_option autoImplicit false

/-- **Lemma 2.10** (p. 42). Let `R` be a graded ring without zero divisors, with graded pieces
`R_τ`, and let `G` act on `R` (by ring automorphisms) preserving the grading. If the invariant
graded pieces `(R^G)_τ` and `(R^G)_{τ'}` are nonzero, then so is `(R^G)_{τ+τ'}`. -/
theorem solution {ι R G : Type} [DecidableEq ι] [AddMonoid ι] [Ring R] [NoZeroDivisors R]
    (𝒜 : ι → AddSubgroup R) [GradedRing 𝒜] [Monoid G] [MulSemiringAction G R]
    (hpres : ∀ (g : G) (τ : ι) (x : R), x ∈ 𝒜 τ → g • x ∈ 𝒜 τ) (τ τ' : ι)
    (h₁ : ∃ a ∈ 𝒜 τ, (∀ g : G, g • a = a) ∧ a ≠ 0)
    (h₂ : ∃ b ∈ 𝒜 τ', (∀ g : G, g • b = b) ∧ b ≠ 0) :
    ∃ c ∈ 𝒜 (τ + τ'), (∀ g : G, g • c = c) ∧ c ≠ 0 := by
  obtain ⟨a, ha, hga, ha0⟩ := h₁
  obtain ⟨b, hb, hgb, hb0⟩ := h₂
  exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb, fun g => by rw [smul_mul', hga, hgb],
    mul_ne_zero ha0 hb0⟩


