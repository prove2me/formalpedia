-- Prove2me | solution 1 for LefebvreVariations.matiyasevich_integer_le_one_hundred
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:14:16.155637+00:00
-- url     : https://prove2.me/submissions/9754a79f-6817-4fab-b59b-8ffdd3206da5

import Mathlib


set_option maxRecDepth 100000 in
theorem matiyasevich_aux : ∀ n < 101, 1 ≤ n →
    let evenFact (m : ℕ) := 2^m * m.factorial
    let d (n : ℕ) : ℤ := ∑ k ∈ Finset.Ico 1 n,
      (-1 : ℤ)^(k+1) * ((evenFact (n-1) / k : ℕ) : ℤ)
    let l (n : ℕ) := Nat.log2 ((Finset.Icc 1 n).lcm id)
    let f₀ (n : ℕ) := evenFact n / 2
    let f₃ (n : ℕ) : ℕ := ∏ j ∈ Finset.Icc 2 n, (2*j+3)
    (Nat.primeCounting n : ℤ)^2 *
      (d n * (l n : ℤ) - (f₀ n : ℤ)) < (f₃ n : ℤ) := by decide +kernel

theorem solution :
    let evenFact (m : ℕ) := 2^m * m.factorial
    let d (n : ℕ) : ℤ := ∑ k ∈ Finset.Ico 1 n,
      (-1 : ℤ)^(k+1) * ((evenFact (n-1) / k : ℕ) : ℤ)
    let l (n : ℕ) := Nat.log2 ((Finset.Icc 1 n).lcm id)
    let f₀ (n : ℕ) := evenFact n / 2
    let f₃ (n : ℕ) : ℕ := ∏ j ∈ Finset.Icc 2 n, (2*j+3)
    ∀ n : ℕ, 1 ≤ n → n ≤ 100 → (Nat.primeCounting n : ℤ)^2 *
      (d n * (l n : ℤ) - (f₀ n : ℤ)) < (f₃ n : ℤ) := by
  intro evenFact d l f₀ f₃ n h1 h2
  exact matiyasevich_aux n (by omega) h1
