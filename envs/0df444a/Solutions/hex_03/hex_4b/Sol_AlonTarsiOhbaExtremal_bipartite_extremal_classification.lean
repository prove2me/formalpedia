-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.bipartite_extremal_classification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:49:27.0777+00:00
-- url     : https://prove2.me/submissions/3a8fe1e2-7d30-448f-b531-faec5dedc8f0

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
import Theorems.hex_a3.hex_cd.Thm_AlonTarsiOhbaExtremal_extremal_formula_eq_bipartite

open AlonTarsiOhbaExtremal

theorem solution (n a b : Nat) (hn : 5 ≤ n) (hab : a ≥ b) (hb : 1 ≤ b) (hsum : a + b = n) :
    (((a - 1) * (b - 1)) / 2 = ((n - 2) * (n - 2)) / 8) ↔
      ((a = (n + 1) / 2 ∧ b = n / 2) ∨ (n % 4 = 0 ∧ a = n / 2 + 1 ∧ b = n / 2 - 1)) := by
  have hdiff : (a - b) * (a - b) + 4 * ((a - 1) * (b - 1)) = (n - 2) * (n - 2) := by
    have ha : a - 1 = (b - 1) + (a - b) := by omega
    have hns : n - 2 = 2 * (b - 1) + (a - b) := by omega
    generalize a - b = d at ha hns ⊢
    generalize b - 1 = x at ha hns ⊢
    rw [ha, hns, Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add d (2 * x) d,
        Nat.mul_comm d (2 * x)]
    have h1 : 2 * x * (2 * x) = 4 * (x * x) := by
      rw [Nat.mul_assoc 2 x (2 * x), ← Nat.mul_assoc x 2 x, Nat.mul_comm x 2,
          Nat.mul_assoc 2 x x, ← Nat.mul_assoc 2 2 (x * x)]
    have h2 : 2 * x * d = 2 * (x * d) := Nat.mul_assoc 2 x d
    rw [h1, h2, Nat.mul_comm d x]
    omega
  constructor
  · intro heq
    -- From hdiff, (a - b)^2 <= 7 (else RHS / 8 exceeds LHS / 2), so a - b in {0, 1, 2}!
    have hd_lt3 : a - b ≤ 2 := by
      cases Nat.decLe 3 (a - b) with
      | isFalse hlt => omega
      | isTrue hge3 =>
        have hsq : 9 ≤ (a - b) * (a - b) := Nat.mul_le_mul hge3 hge3
        omega
    have hcases : a - b = 0 ∨ a - b = 1 ∨ a - b = 2 := by omega
    cases hcases with
    | inl hd0 => exact Or.inl ⟨by omega, by omega⟩
    | inr h12 =>
      cases h12 with
      | inl hd1 => exact Or.inl ⟨by omega, by omega⟩
      | inr hd2 =>
        right
        -- Here a - b = 2, so n = 2*b + 2 is even and (a-b)^2 = 4.
        -- Since ((n-2)^2 - 4)/8 = (n-2)^2/8, we must have ((n-2)^2) % 8 >= 4, i.e., n % 4 = 0!
        have hn_ev : n % 2 = 0 := by omega
        have h4 : (a - b) * (a - b) = 4 := by rw [hd2]
        rw [h4] at hdiff
        have hmod4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
        cases hmod4 with
        | inl h0 => exact ⟨h0, by omega, by omega⟩
        | inr h2 =>
          -- If n = 4k + 2, then (n - 2)^2 = 16 k^2 == 0 (mod 8), contradicting (16k^2 - 4)/8 = 16k^2/8!
          have hk : n - 2 = 4 * ((n - 2) / 4) := by omega
          generalize (n - 2) / 4 = k at hk
          have hsq : (n - 2) * (n - 2) = 16 * (k * k) := by
            rw [hk, Nat.mul_assoc 4 k (4 * k), ← Nat.mul_assoc k 4 k, Nat.mul_comm k 4,
                Nat.mul_assoc 4 k k, ← Nat.mul_assoc 4 4 (k * k)]
          rw [hsq] at hdiff heq
          omega
  · intro hdisj
    cases hdisj with
    | inl hbal =>
      rcases hbal with ⟨ha, hb_eq⟩
      rw [ha, hb_eq, ← extremal_formula_eq_bipartite n (by omega)]
    | inr h4 =>
      rcases h4 with ⟨hmod, ha, hb_eq⟩
      have hd : a - b = 2 := by omega
      have h4sq : (a - b) * (a - b) = 4 := by rw [hd]
      rw [h4sq] at hdiff
      have hk : n - 2 = 4 * ((n - 2) / 4) + 2 := by omega
      generalize (n - 2) / 4 = k at hk
      have hsq : (n - 2) * (n - 2) = 16 * (k * k) + 16 * k + 4 := by
        rw [hk, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have h1 : 4 * k * (4 * k) = 16 * (k * k) := by
          rw [Nat.mul_assoc 4 k (4 * k), ← Nat.mul_assoc k 4 k, Nat.mul_comm k 4,
              Nat.mul_assoc 4 k k, ← Nat.mul_assoc 4 4 (k * k)]
        omega
      rw [hsq] at hdiff ⊢
      omega
