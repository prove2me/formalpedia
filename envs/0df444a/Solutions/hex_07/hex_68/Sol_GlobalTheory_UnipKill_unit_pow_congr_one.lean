-- Prove2me | solution 1 for GlobalTheory.UnipKill.unit_pow_congr_one
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:39:44.7238+00:00
-- url     : https://prove2.me/submissions/2274e76e-6593-41e2-9609-43c8efe74122

import Mathlib

open NumberField

theorem solution : ∀ (E : Type) [Field E] [NumberField E] (u : (𝓞 E)ˣ) (M : 𝓞 E),
    M ≠ 0 → ∃ k : ℕ, 0 < k ∧ M ∣ ((u ^ k : (𝓞 E)ˣ) : 𝓞 E) - 1 := by
  intro E _ _ u M hM
  have hI : Ideal.span {M} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hM
  have : Finite (𝓞 E ⧸ Ideal.span {M}) := Ideal.finiteQuotientOfFreeOfNeBot _ hI
  let v : (𝓞 E ⧸ Ideal.span {M})ˣ :=
    Units.map (Ideal.Quotient.mk (Ideal.span {M})).toMonoidHom u
  refine ⟨orderOf v, orderOf_pos v, ?_⟩
  have h1 : v ^ orderOf v = 1 := pow_orderOf_eq_one v
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  rw [Units.val_pow_eq_pow_val, map_pow]
  have h2 : ((v ^ orderOf v : (𝓞 E ⧸ Ideal.span {M})ˣ) : 𝓞 E ⧸ Ideal.span {M}) = 1 := by
    rw [h1]; rfl
  rw [Units.val_pow_eq_pow_val] at h2
  exact h2
