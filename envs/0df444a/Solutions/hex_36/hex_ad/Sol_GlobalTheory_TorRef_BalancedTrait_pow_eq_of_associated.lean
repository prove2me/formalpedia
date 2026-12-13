-- Prove2me | solution 1 for GlobalTheory.TorRef.BalancedTrait.pow_eq_of_associated
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:36:57.304027+00:00
-- url     : https://prove2.me/submissions/a799338e-f4e6-409e-904f-e77ba5069980

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {W : Type} [CommRing W] [IsDomain W] {ϖ : W} (hϖ : Irreducible ϖ) {m k : ℕ}
    (h : Associated (ϖ ^ m) (ϖ ^ k)) : m = k := by
  have h0 : ϖ ≠ 0 := hϖ.ne_zero
  have key : ∀ a b : ℕ, Associated (ϖ ^ a) (ϖ ^ b) → a ≤ b → a = b := by
    intro a b hab hle
    by_contra hne
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne hle hne)
    obtain ⟨u, hu⟩ := hab
    have h1 : ϖ ^ a * 1 = ϖ ^ a * (ϖ * (ϖ ^ d * (↑u⁻¹ : W))) := by
      calc ϖ ^ a * 1 = ϖ ^ a * ↑u * ↑u⁻¹ := by simp
        _ = ϖ ^ (a + d + 1) * ↑u⁻¹ := by rw [hu]
        _ = _ := by ring
    have h2 := mul_left_cancel₀ (pow_ne_zero a h0) h1
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, by simpa using h2.symm⟩)
  rcases le_total m k with hmk | hkm
  · exact key m k h hmk
  · exact (key k m h.symm hkm).symm
