-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.rounds_stop_by_d
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:51:39.093524+00:00
-- url     : https://prove2.me/submissions/d4b45e11-dce6-4832-8a90-a2011a5fc817

import Mathlib.Tactic

theorem solution (n d i : ℕ) (hd : 1 ≤ d) (parts NS : ℕ → ℕ)
    (h0 : parts 0 ≤ n) (hc : ∀ j < i, parts (j + 1) + NS j ≤ parts j) (hpos : 1 ≤ parts i)
    (hfail : ∀ j < i, n / d < NS j) : i < d := by
  have key : ∀ j ≤ i, (n / d + 1) * j + parts j ≤ n := by
    intro j hj
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := hc j (by omega)
      have h3 := hfail j (by omega)
      have : (n / d + 1) * (j + 1) = (n / d + 1) * j + (n / d + 1) := by ring
      omega
  have h4 := key i le_rfl
  by_contra hdi
  push_neg at hdi
  have h1 : (n / d + 1) * d ≤ (n / d + 1) * i := Nat.mul_le_mul_left _ hdi
  have h2 : n < (n / d + 1) * d := by
    have := Nat.div_add_mod n d
    have := Nat.mod_lt n (by omega : d > 0)
    nlinarith
  omega
