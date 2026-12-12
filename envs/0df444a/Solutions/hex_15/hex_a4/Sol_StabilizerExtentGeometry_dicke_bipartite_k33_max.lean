-- Prove2me | solution 1 for StabilizerExtentGeometry.dicke_bipartite_k33_max
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:05:00.237704+00:00
-- url     : https://prove2.me/submissions/e3660d6f-c4fe-4ae3-a0f8-14d2b318a844

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_28.hex_3c.Thm_StabilizerExtentGeometry_mul_sq_expand

open StabilizerExtentGeometry

theorem solution :
    ∀ s a b : Nat, 1 ≤ a → 1 ≤ b → a + b = s →
      16 * (a * b) * (a * b) ≤ 81 * 2 ^ (s - 2) := by
  intro s
  induction s with
  | zero => intro a b ha _ hab; omega
  | succ s ih =>
    intro a b ha hb hab
    match s with
    | 0 => omega
    | 1 =>
      have ha1 : a = 1 := by omega
      have hb1 : b = 1 := by omega
      subst ha1; subst hb1; decide
    | 2 =>
      have hcases : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | 3 =>
      have hcases : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | 4 =>
      have hcases : (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | 5 =>
      have hcases :
          (a = 1 ∧ b = 5) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 3) ∨
          (a = 4 ∧ b = 2) ∨ (a = 5 ∧ b = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | 6 =>
      have hcases :
          (a = 1 ∧ b = 6) ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4) ∨
          (a = 4 ∧ b = 3) ∨ (a = 5 ∧ b = 2) ∨ (a = 6 ∧ b = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | k + 7 =>
      have hsq_step : ∀ t : Nat, 3 ≤ t → (t + 1) * (t + 1) ≤ 2 * (t * t) := by
        intro t ht
        rw [mul_sq_expand t 1]
        have h2 : 3 * t ≤ t * t := Nat.mul_le_mul_right t ht
        omega
      by_cases hle : a ≤ b
      · have hprev := ih a (b - 1) ha (by omega) (by omega)
        have hratio : b * b ≤ 2 * ((b - 1) * (b - 1)) := by
          have hb_eq : b = (b - 1) + 1 := by omega
          have h3 : 3 ≤ b - 1 := by omega
          have := hsq_step (b - 1) h3
          rw [← hb_eq] at this
          exact this
        have hmul : 16 * (a * b) * (a * b) ≤ 2 * (16 * (a * (b - 1)) * (a * (b - 1))) := by
          have h1 : 16 * (a * b) * (a * b) = (16 * a * a) * (b * b) := by ac_rfl
          have h2 : 2 * (16 * (a * (b - 1)) * (a * (b - 1))) = (16 * a * a) * (2 * ((b - 1) * (b - 1))) := by ac_rfl
          rw [h1, h2]
          exact Nat.mul_le_mul_left _ hratio
        have hpow : 81 * 2 ^ (k + 6) = 2 * (81 * 2 ^ (k + 5)) := by
          rw [Nat.pow_succ]; omega
        have hsub1 : k + 7 + 1 - 2 = k + 6 := by omega
        have hsub2 : k + 7 - 2 = k + 5 := by omega
        rw [hsub1, hpow]
        rw [hsub2] at hprev
        omega
      · have hprev := ih (a - 1) b (by omega) hb (by omega)
        have hratio : a * a ≤ 2 * ((a - 1) * (a - 1)) := by
          have ha_eq : a = (a - 1) + 1 := by omega
          have h3 : 3 ≤ a - 1 := by omega
          have := hsq_step (a - 1) h3
          rw [← ha_eq] at this
          exact this
        have hmul : 16 * (a * b) * (a * b) ≤ 2 * (16 * ((a - 1) * b) * ((a - 1) * b)) := by
          have h1 : 16 * (a * b) * (a * b) = (16 * b * b) * (a * a) := by ac_rfl
          have h2 : 2 * (16 * ((a - 1) * b) * ((a - 1) * b)) = (16 * b * b) * (2 * ((a - 1) * (a - 1))) := by ac_rfl
          rw [h1, h2]
          exact Nat.mul_le_mul_left _ hratio
        have hpow : 81 * 2 ^ (k + 6) = 2 * (81 * 2 ^ (k + 5)) := by
          rw [Nat.pow_succ]; omega
        have hsub1 : k + 7 + 1 - 2 = k + 6 := by omega
        have hsub2 : k + 7 - 2 = k + 5 := by omega
        rw [hsub1, hpow]
        rw [hsub2] at hprev
        omega
