-- Prove2me | solution 2 for SpecialFunctionMonotonicity.wallis_lower_monotone_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:51:07.099816+00:00
-- url     : https://prove2.me/submissions/e70fc40e-fb36-4d3c-8019-7ea32a7b2282

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution :
    ∀ n : Nat,
      0 < oddDF n ∧
      0 < evenDF n ∧
      (4 * n + 5) * (2 * n + 1) ^ 2 = (4 * n + 1) * (2 * n + 2) ^ 2 + 1 ∧
      (4 * n + 1) * (oddDF n) ^ 2 * (evenDF (n + 1)) ^ 2
        < (4 * (n + 1) + 1) * (oddDF (n + 1)) ^ 2 * (evenDF n) ^ 2
  | 0 => ⟨by decide, by decide, by decide, by decide⟩
  | n + 1 => by
    have ih := solution n
    have hodd : 0 < oddDF (n + 1) := Nat.mul_pos ih.1 (by omega)
    have heven : 0 < evenDF (n + 1) := Nat.mul_pos ih.2.1 (by omega)
    have hstep : (4 * (n + 1) + 5) * (2 * (n + 1) + 1) ^ 2
                 = (4 * (n + 1) + 1) * (2 * (n + 1) + 2) ^ 2 + 1 := by grind
    have hpos : 0 < (oddDF (n + 1)) ^ 2 * (evenDF (n + 1)) ^ 2 := by
      have ho2 : 0 < (oddDF (n + 1)) ^ 2 := by
        have : (oddDF (n + 1)) ^ 2 = oddDF (n + 1) * oddDF (n + 1) := by grind
        rw [this]; exact Nat.mul_pos hodd hodd
      have he2 : 0 < (evenDF (n + 1)) ^ 2 := by
        have : (evenDF (n + 1)) ^ 2 = evenDF (n + 1) * evenDF (n + 1) := by grind
        rw [this]; exact Nat.mul_pos heven heven
      exact Nat.mul_pos ho2 he2
    refine ⟨hodd, heven, hstep, ?_⟩
    change (4 * (n + 1) + 1) * (oddDF (n + 1)) ^ 2 * (evenDF (n + 1) * (2 * (n + 1) + 2)) ^ 2
           < (4 * (n + 2) + 1) * (oddDF (n + 1) * (2 * (n + 1) + 1)) ^ 2 * (evenDF (n + 1)) ^ 2
    have hlhs :
        (4 * (n + 1) + 1) * (oddDF (n + 1)) ^ 2 * (evenDF (n + 1) * (2 * (n + 1) + 2)) ^ 2
          = ((4 * (n + 1) + 1) * (2 * (n + 1) + 2) ^ 2) * ((oddDF (n + 1)) ^ 2 * (evenDF (n + 1)) ^ 2) := by
      grind
    have hrhs :
        (4 * (n + 2) + 1) * (oddDF (n + 1) * (2 * (n + 1) + 1)) ^ 2 * (evenDF (n + 1)) ^ 2
          = ((4 * (n + 1) + 5) * (2 * (n + 1) + 1) ^ 2) * ((oddDF (n + 1)) ^ 2 * (evenDF (n + 1)) ^ 2) := by
      grind
    rw [hlhs, hrhs]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
