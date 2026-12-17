-- Prove2me | solution 1 for Farhat2026.triple_test
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:31:17.113932+00:00
-- url     : https://prove2.me/submissions/4128b2e5-2581-4274-a28c-060e8b5be465

import Mathlib
import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace Farhat2026

theorem triple_test_arch (η F : ℚ) (ℓ : Fin 3 → ℤ) (s : Fin 3 → ℚ) (hη : 0 < η) (hF : 0 < F)
    (hs : ∀ k, |s k| ≤ F) :
    (∑ k, (1 / 3 + η * (ℓ k - 19 / 3 + s k / (4 * F))) =
        1 + η * ((∑ k, ℓ k : ℤ) - 19 + (∑ k, s k) / (4 * F))) ∧
    (1 ≤ ∑ k, (1 / 3 + η * (ℓ k - 19 / 3 + s k / (4 * F))) → 19 ≤ ∑ k, ℓ k) ∧
    (∑ k, ℓ k = 19 →
      (1 ≤ ∑ k, (1 / 3 + η * (ℓ k - 19 / 3 + s k / (4 * F))) ↔ 0 ≤ ∑ k, s k)) := by
  have hform : ∑ k, (1 / 3 + η * (ℓ k - 19 / 3 + s k / (4 * F))) =
      1 + η * ((∑ k, ℓ k : ℤ) - 19 + (∑ k, s k) / (4 * F)) := by
    simp only [Fin.sum_univ_three]; push_cast; field_simp; ring
  have hsum : |(∑ k, s k) / (4 * F)| ≤ 3 / 4 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℚ) < 4 * F), div_le_iff₀ (by linarith)]
    have := Finset.abs_sum_le_sum_abs (fun k => s k) univ
    have h2 : ∑ k, |s k| ≤ ∑ _k : Fin 3, F := Finset.sum_le_sum (fun k _ => hs k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  have hsum' := abs_le.mp hsum
  refine ⟨hform, ?_, ?_⟩
  · intro h
    rw [hform] at h
    have hp : 0 ≤ ((∑ k, ℓ k : ℤ) : ℚ) - 19 + (∑ k, s k) / (4 * F) := by
      by_contra hc; push Not at hc
      have := mul_neg_of_pos_of_neg hη hc; linarith
    have : ((∑ k, ℓ k : ℤ) : ℚ) > 18 := by linarith
    have : (18 : ℤ) < ∑ k, ℓ k := by exact_mod_cast this
    omega
  · intro h19
    rw [hform, h19]
    push_cast
    constructor
    · intro h
      have hp : 0 ≤ (∑ k, s k) / (4 * F) := by
        by_contra hc; push Not at hc
        have := mul_neg_of_pos_of_neg hη (by linarith : (19 : ℚ) - 19 + (∑ k, s k) / (4 * F) < 0)
        linarith
      exact (div_nonneg_iff.mp hp).elim (fun h => h.1) (fun h => by linarith [h.2])
    · intro h
      have : 0 ≤ (∑ k, s k) / (4 * F) := div_nonneg h (by linarith)
      nlinarith


end Farhat2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Farhat2026 in
theorem solution (η F : ℚ) (ℓ : Fin 3 → ℤ) (s : Fin 3 → ℚ) (hη : 0 < η) (hF : 0 < F)
    (hs : ∀ k, |s k| ≤ F) :
    (∑ k, (1 / 3 + η * (ℓ k - 19 / 3 + s k / (4 * F))) =
        1 + η * ((∑ k, ℓ k : ℤ) - 19 + (∑ k, s k) / (4 * F))) ∧
    (1 ≤ ∑ k, (1 / 3 + η * (ℓ k - 19 / 3 + s k / (4 * F))) → 19 ≤ ∑ k, ℓ k) ∧
    (∑ k, ℓ k = 19 →
      (1 ≤ ∑ k, (1 / 3 + η * (ℓ k - 19 / 3 + s k / (4 * F))) ↔ 0 ≤ ∑ k, s k)) := by
  apply Farhat2026.triple_test_arch <;> assumption
