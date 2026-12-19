-- Prove2me | solution 1 for Erdos617.exists_subset_avg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:42:47.477026+00:00
-- url     : https://prove2.me/submissions/4aa8cff0-6468-4d86-b074-3f011f95bb7e

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools
import Theorems.hex_a1.hex_1f.Thm_Erdos617_exists_erase_le

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution (W : Finset V) (q : ℕ) (hq : q ≤ W.card) :
    ∃ S ⊆ W, S.card = q ∧
      P G S * (W.card * (W.card - 1)) ≤ P G W * (q * (q - 1)) := by
  induction h : W.card - q generalizing q with
  | zero =>
    have : q = W.card := by omega
    subst this
    exact ⟨W, subset_rfl, rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨S', hS'W, hS'c, hS'⟩ := ih (q + 1) (by omega) (by omega)
    have hne : S'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv, hle⟩ := exists_erase_le (G := G) hne
    refine ⟨S'.erase v, (Finset.erase_subset _ _).trans hS'W, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hv, hS'c]; rfl
    · rw [hS'c] at hle
      have hq1 : q + 1 - 1 = q := by omega
      rw [hq1] at hS'
      -- P(S) (q+1) + 2 P(S') ≤ P(S') (q+1), and P(S') n(n-1) ≤ P(W) (q+1) q
      set n := W.card * (W.card - 1)
      set a := P G (S'.erase v)
      set b := P G S'
      set c := P G W
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · subst hq0
        have h0 : a + 2 * b ≤ b := by simpa using hle
        have ha : a = 0 := by omega
        simp [ha]
      · have h1 : a * (q + 1) * n + 2 * b * n ≤ b * n * (q + 1) := by nlinarith
        have h2 : b * n * (q + 1) ≤ c * ((q + 1) * q) * (q + 1) := by nlinarith
        have h3 : a * n * (q + 1) ≤ c * (q * (q - 1)) * (q + 1) := by
          have : b * n * (q + 1) = b * n * (q - 1) + 2 * b * n := by
            rcases q with _ | q
            · omega
            · simp; ring
          have h4 : b * n * (q - 1) ≤ c * ((q + 1) * q) * (q - 1) := by
            have := Nat.mul_le_mul_right (q - 1) hS'
            linarith
          have : c * ((q + 1) * q) * (q - 1) = c * (q * (q - 1)) * (q + 1) := by ring
          nlinarith
        exact Nat.le_of_mul_le_mul_right h3 (by omega)
