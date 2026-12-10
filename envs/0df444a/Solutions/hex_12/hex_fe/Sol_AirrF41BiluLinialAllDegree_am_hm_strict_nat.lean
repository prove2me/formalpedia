-- Prove2me | solution 1 for AirrF41BiluLinialAllDegree.am_hm_strict_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:15:59.746684+00:00
-- url     : https://prove2.me/submissions/33c3106d-cb6f-496f-bcfe-1dcfed868e71

import Definitions.hex_dc.hex_a0.Def_BiluLinialAllDegreeCore_9E28MD

open AirrF41BiluLinialAllDegree

theorem solution (a b : Nat) (hne : a ≠ b) :
    4 * (a * b) < (a + b) * (a + b) := by
  have hexp : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
    omega
  rw [hexp]
  by_cases h : a < b
  · have hba : 1 ≤ b - a := by omega
    have hpos : 1 * 1 ≤ (b - a) * (b - a) := Nat.mul_le_mul hba hba
    have hb : b = a + (b - a) := by omega
    have hsq : a * a + b * b ≥ 2 * (a * b) + 1 := by
      rw [hb]
      have e1 : (a + (b - a)) * (a + (b - a)) = a * a + 2 * (a * (b - a)) + (b - a) * (b - a) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (b - a) a]; omega
      have e2 : 2 * (a * (a + (b - a))) = 2 * (a * a) + 2 * (a * (b - a)) := by
        rw [Nat.mul_add, Nat.mul_add]
      rw [e1, e2]; omega
    omega
  · have hab : 1 ≤ a - b := by omega
    have hpos : 1 * 1 ≤ (a - b) * (a - b) := Nat.mul_le_mul hab hab
    have ha : a = b + (a - b) := by omega
    have hsq : a * a + b * b ≥ 2 * (a * b) + 1 := by
      rw [ha]
      have e1 : (b + (a - b)) * (b + (a - b)) = b * b + 2 * (b * (a - b)) + (a - b) * (a - b) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (a - b) b]; omega
      have e2 : 2 * ((b + (a - b)) * b) = 2 * (b * b) + 2 * (b * (a - b)) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm (a - b) b]
      rw [e1, e2]; omega
    omega
