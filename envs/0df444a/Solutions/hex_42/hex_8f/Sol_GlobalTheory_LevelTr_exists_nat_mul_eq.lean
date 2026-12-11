-- Prove2me | solution 1 for GlobalTheory.LevelTr.exists_nat_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:03:37.792781+00:00
-- url     : https://prove2.me/submissions/053a2edf-cdbb-421f-898e-2c0f118295c1

import Mathlib
open scoped Matrix
open NumberField

theorem solution {E : Type} [Field E] [NumberField E] (w : 𝓞 E) (hw : w ≠ 0) :
    ∃ c : ℕ, 0 < c ∧ ∃ q : 𝓞 E, (c : 𝓞 E) = w * q := by
  have h0 : Ideal.absNorm (Ideal.span {w}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hw
  have hm := Ideal.absNorm_mem (Ideal.span {w})
  rw [Ideal.mem_span_singleton'] at hm
  obtain ⟨q, hq⟩ := hm
  exact ⟨_, Nat.pos_of_ne_zero h0, q, by rw [← hq]; ring⟩
