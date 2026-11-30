-- Prove2me | solution 1 for LefebvreVariations.golomb_ruler_le_thirteen
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:34:45.423241+00:00
-- url     : https://prove2.me/submissions/d5f5aa91-6d75-463c-9b13-07b191692842

import Mathlib

theorem solution (n : ℕ) (hn : 1 ≤ n) (hn13 : n ≤ 13) :
    ∃ (ruler : Finset ℕ),
      ruler.card = n ∧
      ∀ a b c d : ℕ, a ∈ ruler → b ∈ ruler → c ∈ ruler → d ∈ ruler →
        a ≠ b → c ≠ d → (a - b : ℤ) = (c - d : ℤ) → a = c ∧ b = d ∧
      ∀ m : ℕ, m ∈ ruler → m ≤ n ^ 2 := by
  interval_cases n
  · have key : ∀ a ∈ ({0} : Finset ℕ), ∀ b ∈ ({0} : Finset ℕ), ∀ c ∈ ({0} : Finset ℕ), ∀ d ∈ ({0} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0} : Finset ℕ), m ≤ 1 ^ 2) := by
      decide +kernel
    exact ⟨({0} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 1} : Finset ℕ), ∀ b ∈ ({0, 1} : Finset ℕ), ∀ c ∈ ({0, 1} : Finset ℕ), ∀ d ∈ ({0, 1} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 1} : Finset ℕ), m ≤ 2 ^ 2) := by
      decide +kernel
    exact ⟨({0, 1} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 1, 3} : Finset ℕ), ∀ b ∈ ({0, 1, 3} : Finset ℕ), ∀ c ∈ ({0, 1, 3} : Finset ℕ), ∀ d ∈ ({0, 1, 3} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 1, 3} : Finset ℕ), m ≤ 3 ^ 2) := by
      decide +kernel
    exact ⟨({0, 1, 3} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 1, 4, 6} : Finset ℕ), ∀ b ∈ ({0, 1, 4, 6} : Finset ℕ), ∀ c ∈ ({0, 1, 4, 6} : Finset ℕ), ∀ d ∈ ({0, 1, 4, 6} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 1, 4, 6} : Finset ℕ), m ≤ 4 ^ 2) := by
      decide +kernel
    exact ⟨({0, 1, 4, 6} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 1, 4, 9, 11} : Finset ℕ), ∀ b ∈ ({0, 1, 4, 9, 11} : Finset ℕ), ∀ c ∈ ({0, 1, 4, 9, 11} : Finset ℕ), ∀ d ∈ ({0, 1, 4, 9, 11} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 1, 4, 9, 11} : Finset ℕ), m ≤ 5 ^ 2) := by
      decide +kernel
    exact ⟨({0, 1, 4, 9, 11} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 1, 4, 10, 12, 17} : Finset ℕ), ∀ b ∈ ({0, 1, 4, 10, 12, 17} : Finset ℕ), ∀ c ∈ ({0, 1, 4, 10, 12, 17} : Finset ℕ), ∀ d ∈ ({0, 1, 4, 10, 12, 17} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 1, 4, 10, 12, 17} : Finset ℕ), m ≤ 6 ^ 2) := by
      decide +kernel
    exact ⟨({0, 1, 4, 10, 12, 17} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 1, 4, 10, 18, 23, 25} : Finset ℕ), ∀ b ∈ ({0, 1, 4, 10, 18, 23, 25} : Finset ℕ), ∀ c ∈ ({0, 1, 4, 10, 18, 23, 25} : Finset ℕ), ∀ d ∈ ({0, 1, 4, 10, 18, 23, 25} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 1, 4, 10, 18, 23, 25} : Finset ℕ), m ≤ 7 ^ 2) := by
      decide +kernel
    exact ⟨({0, 1, 4, 10, 18, 23, 25} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 1, 4, 9, 15, 22, 32, 34} : Finset ℕ), ∀ b ∈ ({0, 1, 4, 9, 15, 22, 32, 34} : Finset ℕ), ∀ c ∈ ({0, 1, 4, 9, 15, 22, 32, 34} : Finset ℕ), ∀ d ∈ ({0, 1, 4, 9, 15, 22, 32, 34} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 1, 4, 9, 15, 22, 32, 34} : Finset ℕ), m ≤ 8 ^ 2) := by
      decide +kernel
    exact ⟨({0, 1, 4, 9, 15, 22, 32, 34} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 1, 5, 12, 25, 27, 35, 41, 44} : Finset ℕ), ∀ b ∈ ({0, 1, 5, 12, 25, 27, 35, 41, 44} : Finset ℕ), ∀ c ∈ ({0, 1, 5, 12, 25, 27, 35, 41, 44} : Finset ℕ), ∀ d ∈ ({0, 1, 5, 12, 25, 27, 35, 41, 44} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 1, 5, 12, 25, 27, 35, 41, 44} : Finset ℕ), m ≤ 9 ^ 2) := by
      decide +kernel
    exact ⟨({0, 1, 5, 12, 25, 27, 35, 41, 44} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 1, 6, 10, 23, 26, 34, 41, 53, 55} : Finset ℕ), ∀ b ∈ ({0, 1, 6, 10, 23, 26, 34, 41, 53, 55} : Finset ℕ), ∀ c ∈ ({0, 1, 6, 10, 23, 26, 34, 41, 53, 55} : Finset ℕ), ∀ d ∈ ({0, 1, 6, 10, 23, 26, 34, 41, 53, 55} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 1, 6, 10, 23, 26, 34, 41, 53, 55} : Finset ℕ), m ≤ 10 ^ 2) := by
      decide +kernel
    exact ⟨({0, 1, 6, 10, 23, 26, 34, 41, 53, 55} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 1, 4, 13, 28, 33, 47, 54, 64, 70, 72} : Finset ℕ), ∀ b ∈ ({0, 1, 4, 13, 28, 33, 47, 54, 64, 70, 72} : Finset ℕ), ∀ c ∈ ({0, 1, 4, 13, 28, 33, 47, 54, 64, 70, 72} : Finset ℕ), ∀ d ∈ ({0, 1, 4, 13, 28, 33, 47, 54, 64, 70, 72} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 1, 4, 13, 28, 33, 47, 54, 64, 70, 72} : Finset ℕ), m ≤ 11 ^ 2) := by
      decide +kernel
    exact ⟨({0, 1, 4, 13, 28, 33, 47, 54, 64, 70, 72} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 2, 6, 24, 29, 40, 43, 55, 68, 75, 76, 85} : Finset ℕ), ∀ b ∈ ({0, 2, 6, 24, 29, 40, 43, 55, 68, 75, 76, 85} : Finset ℕ), ∀ c ∈ ({0, 2, 6, 24, 29, 40, 43, 55, 68, 75, 76, 85} : Finset ℕ), ∀ d ∈ ({0, 2, 6, 24, 29, 40, 43, 55, 68, 75, 76, 85} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 2, 6, 24, 29, 40, 43, 55, 68, 75, 76, 85} : Finset ℕ), m ≤ 12 ^ 2) := by
      decide +kernel
    exact ⟨({0, 2, 6, 24, 29, 40, 43, 55, 68, 75, 76, 85} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
  · have key : ∀ a ∈ ({0, 2, 5, 25, 37, 43, 59, 70, 85, 89, 98, 99, 106} : Finset ℕ), ∀ b ∈ ({0, 2, 5, 25, 37, 43, 59, 70, 85, 89, 98, 99, 106} : Finset ℕ), ∀ c ∈ ({0, 2, 5, 25, 37, 43, 59, 70, 85, 89, 98, 99, 106} : Finset ℕ), ∀ d ∈ ({0, 2, 5, 25, 37, 43, 59, 70, 85, 89, 98, 99, 106} : Finset ℕ),
        (a ≠ b → c ≠ d → ((a : ℤ) - b = c - d) → a = c ∧ b = d ∧ ∀ m ∈ ({0, 2, 5, 25, 37, 43, 59, 70, 85, 89, 98, 99, 106} : Finset ℕ), m ≤ 13 ^ 2) := by
      decide +kernel
    exact ⟨({0, 2, 5, 25, 37, 43, 59, 70, 85, 89, 98, 99, 106} : Finset ℕ), by decide, fun a b c d ha hb hc hd => key a ha b hb c hc d hd⟩
