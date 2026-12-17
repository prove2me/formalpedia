-- Prove2me | solution 1 for Han2026Stern.stern_rec
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:11:09.188713+00:00
-- url     : https://prove2.me/submissions/6b24f396-08c8-464b-8497-a5cba9fa06fb

import Mathlib
import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
set_option autoImplicit false

set_option autoImplicit false

open Han2026Stern Polynomial

namespace Han2026Stern

lemma sternAux_stable : ∀ (f g n : ℕ), n < f → n < g → sternAux f n = sternAux g n := by
  intro f
  induction f with
  | zero => intro g n h; omega
  | succ f ih =>
    intro g n hf hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    match n, hf, hg with
    | 0, _, _ => rfl
    | 1, _, _ => rfl
    | m + 2, hf, hg =>
      simp only [sternAux]
      split_ifs with hm
      · rw [ih g ((m + 2) / 2) (by omega) (by omega)]
      · rw [ih g ((m + 2) / 2) (by omega) (by omega), ih g ((m + 2) / 2 + 1) (by omega) (by omega)]

lemma stern_eq_aux (f n : ℕ) (h : n < f) : stern n = sternAux f n :=
  sternAux_stable (n + 1) f n (by omega) h

theorem stern_rec_arch :
    stern 0 = 0 ∧ stern 1 = 1 ∧
      ∀ n : ℕ, 1 ≤ n → stern (2 * n) = stern n ∧ stern (2 * n + 1) = stern n + stern (n + 1) := by
  refine ⟨rfl, rfl, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · rw [stern_eq_aux (2 * (m + 1) + 1) _ (by omega)]
    have e : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e]
    simp only [sternAux]
    have h1 : (2 * m + 2) % 2 = 0 := by omega
    have h2 : (2 * m + 2) / 2 = m + 1 := by omega
    rw [if_pos h1, h2, ← stern_eq_aux _ _ (by omega)]
  · rw [stern_eq_aux (2 * (m + 1) + 1 + 1) _ (by omega)]
    have e : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    rw [e]
    simp only [sternAux]
    have h1 : ¬ (2 * m + 1 + 2) % 2 = 0 := by omega
    have h2 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
    rw [if_neg h1, h2, ← stern_eq_aux _ (m + 1) (by omega), ← stern_eq_aux _ (m + 1 + 1) (by omega)]

end Han2026Stern

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Han2026Stern in
theorem solution :
    stern 0 = 0 ∧ stern 1 = 1 ∧
      ∀ n : ℕ, 1 ≤ n → stern (2 * n) = stern n ∧ stern (2 * n + 1) = stern n + stern (n + 1) := by
  apply Han2026Stern.stern_rec_arch <;> assumption
