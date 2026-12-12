-- Prove2me | solution 2 for ModPHammingCapacity.barLambdaMinP3_le_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:55:53.635696+00:00
-- url     : https://prove2.me/submissions/a04cd54a-64fd-4db9-82af-4e858370c873

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_ef.hex_f8.Thm_ModPHammingCapacity_barLambdaMinAux_le
import Theorems.hex_c0.hex_cc.Thm_ModPHammingCapacity_zwPow_one_plus_mod6

open ModPHammingCapacity

theorem solution (n : Nat) (hn : 3 ≤ n) :
    barLambdaMinP3 n ≤ -1 := by
  unfold barLambdaMinP3
  have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5
  · have hle := barLambdaMinAux_le n n 4 (by omega) (by omega)
    have hrem : (n - 4) % 6 = 2 := by omega
    have hval : barLambdaP3 n 4 = -6 := by
      simp only [barLambdaP3]; rw [zwPow_one_plus_mod6, hrem]; decide
    omega
  · have hle := barLambdaMinAux_le n n 1 (by omega) (by omega)
    have hrem : (n - 1) % 6 = 0 := by omega
    have hval : barLambdaP3 n 1 = -1 := by
      simp only [barLambdaP3]; rw [zwPow_one_plus_mod6, hrem]; decide
    omega
  · have hle := barLambdaMinAux_le n n 1 (by omega) (by omega)
    have hrem : (n - 1) % 6 = 1 := by omega
    have hval : barLambdaP3 n 1 = -1 := by
      simp only [barLambdaP3]; rw [zwPow_one_plus_mod6, hrem]; decide
    omega
  · have hle := barLambdaMinAux_le n n 2 (by omega) (by omega)
    have hrem : (n - 2) % 6 = 1 := by omega
    have hval : barLambdaP3 n 2 = -2 := by
      simp only [barLambdaP3]; rw [zwPow_one_plus_mod6, hrem]; decide
    omega
  · have hle := barLambdaMinAux_le n n 2 (by omega) (by omega)
    have hrem : (n - 2) % 6 = 2 := by omega
    have hval : barLambdaP3 n 2 = -1 := by
      simp only [barLambdaP3]; rw [zwPow_one_plus_mod6, hrem]; decide
    omega
  · have hle := barLambdaMinAux_le n n 3 (by omega) (by omega)
    have hrem : (n - 3) % 6 = 2 := by omega
    have hval : barLambdaP3 n 3 = -3 := by
      simp only [barLambdaP3]; rw [zwPow_one_plus_mod6, hrem]; decide
    omega
