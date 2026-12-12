-- Prove2me | solution 1 for BealCycle20.q5_3torsion_and_f49_x2_plus_4_kills
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:10:07.721938+00:00
-- url     : https://prove2.me/submissions/e7905144-9e59-4254-8f4e-4d2bac867155

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem solution (a5 x : Int)
    (hhasse : a5 * a5 ≤ 20) (htors : (6 - a5) % 3 = 0) :
    (a5 % 7 ≠ 2 ∧ a5 % 7 ≠ 5 ∧ (6 : Int) % 7 ≠ 2 ∧ (6 : Int) % 7 ≠ 5 ∧
     (-6 : Int) % 7 ≠ 2 ∧ (-6 : Int) % 7 ≠ 5) ∧
    (x * x + 4) % 7 ≠ 0 := by
  have hhi : a5 ≤ 4 := by
    if h : a5 ≥ 5 then
      have hsq : 5 * 5 ≤ a5 * a5 := Int.mul_le_mul h h (by omega) (by omega)
      omega
    else omega
  have hlo : -4 ≤ a5 := by
    if h : a5 ≤ -5 then
      have hn : 5 ≤ -a5 := by omega
      have hsq : 5 * 5 ≤ (-a5) * (-a5) := Int.mul_le_mul hn hn (by omega) (by omega)
      have heq : (-a5) * (-a5) = a5 * a5 := Int.neg_mul_neg a5 a5
      omega
    else omega
  have hq5 : a5 % 7 ≠ 2 ∧ a5 % 7 ≠ 5 ∧ (6 : Int) % 7 ≠ 2 ∧ (6 : Int) % 7 ≠ 5 ∧
      (-6 : Int) % 7 ≠ 2 ∧ (-6 : Int) % 7 ≠ 5 := by omega
  have hf49 : (x * x + 4) % 7 ≠ 0 := by
    have hrem : (x * x + 4) % 7 = ((x % 7) * (x % 7) + 4) % 7 := by
      have hr : x = 7 * (x / 7) + x % 7 := by omega
      have h1 : x * x + 4 = (x % 7) * (x % 7) + 4 + 7 * (x / 7 * (7 * (x / 7) + 2 * (x % 7))) := by
        grind
      rw [h1]
      omega
    rw [hrem]
    have h0 : 0 ≤ x % 7 ∧ x % 7 < 7 := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
    have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> decide
  exact ⟨hq5, hf49⟩
