-- Prove2me | solution 1 for SinkhornTropicalCore.birkhoff_quadratic_exponent_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:11:28.185064+00:00
-- url     : https://prove2.me/submissions/315c9b03-8c04-4081-8ac1-3508b4f1a4da

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (n : Int) (hn : 3 ≤ n) :
    (n - 1) * (n - 1) - 1 = n * (n - 2) ∧ 3 ≤ (n - 1) * (n - 1) - 1 := by
  have heq : (n - 1) * (n - 1) - 1 = n * (n - 2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 : 1 ≤ n - 2 := by omega
  have h2 : 3 * 1 ≤ n * (n - 2) := by
    have ha : 3 * 1 ≤ 3 * (n - 2) := Int.mul_le_mul_of_nonneg_left h1 (by decide)
    have hb : 3 * (n - 2) ≤ n * (n - 2) := Int.mul_le_mul_of_nonneg_right hn (by omega)
    exact Int.le_trans ha hb
  omega
