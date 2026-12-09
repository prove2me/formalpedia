-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.am_gm_two_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:01:27.438302+00:00
-- url     : https://prove2.me/submissions/d6bf6e00-c6bc-4a14-89b8-10a516e552dd

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution (a b : Nat) : 4 * a * b ≤ (a + b) * (a + b) := by
  suffices hsorted : ∀ x d : Nat, 4 * x * (x + d) ≤ (x + (x + d)) * (x + (x + d)) by
    by_cases h : a ≤ b
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hsorted a d
    · have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      have hcomm : (b + d + b) * (b + d + b) = (b + (b + d)) * (b + (b + d)) := by
        have : b + d + b = b + (b + d) := by omega
        rw [this]
      have hl : 4 * (b + d) * b = 4 * b * (b + d) := by
        calc 4 * (b + d) * b = 4 * ((b + d) * b) := Nat.mul_assoc _ _ _
          _ = 4 * (b * (b + d)) := by rw [Nat.mul_comm (b + d) b]
          _ = 4 * b * (b + d) := (Nat.mul_assoc _ _ _).symm
      rw [hcomm, hl]
      exact hsorted b d
  intro x d
  have h1 : x + (x + d) = 2 * x + d := by omega
  rw [h1]
  have h2x2 : (2 * x) * (2 * x) = 4 * (x * x) := by
    calc (2 * x) * (2 * x) = 2 * (x * (2 * x)) := Nat.mul_assoc _ _ _
      _ = 2 * (2 * (x * x)) := by rw [Nat.mul_left_comm x 2 x]
      _ = 4 * (x * x) := (Nat.mul_assoc 2 2 _).symm
  have hdx : d * (2 * x) = 2 * (x * d) := by
    calc d * (2 * x) = (2 * x) * d := Nat.mul_comm _ _
      _ = 2 * (x * d) := Nat.mul_assoc _ _ _
  have h2xd : (2 * x) * d = 2 * (x * d) := Nat.mul_assoc _ _ _
  have hsq : (2 * x + d) * (2 * x + d) = 4 * (x * x) + 4 * (x * d) + d * d := by
    simp only [Nat.mul_add, Nat.add_mul, h2x2, hdx, h2xd]
    omega
  have hr : 4 * x * (x + d) = 4 * (x * x) + 4 * (x * d) := by
    simp only [Nat.mul_add, Nat.mul_assoc]
  rw [hsq, hr]
  omega
