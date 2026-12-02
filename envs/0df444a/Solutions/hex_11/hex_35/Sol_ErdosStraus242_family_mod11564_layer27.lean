-- Prove2me | solution 1 for ErdosStraus242.family_mod11564_layer27
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-01T18:57:03.256694+00:00
-- url     : https://prove2.me/submissions/0c663b10-a863-4714-9837-4aa33b63b8b7

import Mathlib
import Definitions.hex_c0.hex_0a.Def_ErdosStraus242
private theorem es_layer27_family (t n : ℕ) (ht : 0 < t) (h : n + 27 = 11564*t) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hn : 15 ≤ n := by omega
  refine ⟨2891*t, 196*n*t, 236*n*t, by omega, ?_, ?_, ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (by omega) ht
  · exact Nat.mul_lt_mul_of_pos_right (by omega) ht
  · have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    have he : (n : ℚ) + 27 = 11564*(t : ℚ) := by exact_mod_cast h
    push_cast
    field_simp
    linarith only [he]

theorem solution (n : ℕ) (h : n % 11564 = 11537) :
    ErdosStraus242.IsErdosStraus n := by
  exact es_layer27_family (n / 11564 + 1) n (by omega) (by omega)
