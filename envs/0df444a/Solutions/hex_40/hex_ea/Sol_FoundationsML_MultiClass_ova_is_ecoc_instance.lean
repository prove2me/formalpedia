-- Prove2me | solution 1 for FoundationsML.MultiClass.ova_is_ecoc_instance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:23:27.470358+00:00
-- url     : https://prove2.me/submissions/6ced939d-b189-4fa3-81f1-6222cc7fcf38

import Mathlib

theorem solution {k : ℕ} (L : ℝ → ℝ) (hL : StrictAnti (fun u => L u - L (-u)))
    (f : Fin k → ℝ) (l : Fin k) :
    (∀ l' : Fin k, ∑ j, L ((if l = j then (1 : ℝ) else -1) * f j) ≤
        ∑ j, L ((if l' = j then (1 : ℝ) else -1) * f j)) ↔ (∀ l' : Fin k, f l' ≤ f l) := by
  have key : ∀ a : Fin k, ∑ j, L ((if a = j then (1 : ℝ) else -1) * f j) =
      ∑ j, L (-f j) + (L (f a) - L (-f a)) := by
    intro a
    have : ∀ j, L ((if a = j then (1 : ℝ) else -1) * f j) =
        L (-f j) + (if a = j then L (f j) - L (-f j) else 0) := by
      intro j; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  simp only [key, add_le_add_iff_left]
  constructor
  · intro h l'
    by_contra hlt
    push_neg at hlt
    have := hL hlt
    have := h l'
    linarith
  · intro h l'
    exact hL.antitone (h l')
