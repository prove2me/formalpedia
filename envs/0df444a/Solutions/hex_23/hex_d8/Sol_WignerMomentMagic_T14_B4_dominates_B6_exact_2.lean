-- Prove2me | solution 2 for WignerMomentMagic.T14_B4_dominates_B6_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:44:42.243424+00:00
-- url     : https://prove2.me/submissions/ddc8ead8-e16c-4ebc-a550-12c4f2467989

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_f6.hex_bc.Thm_WignerMomentMagic_T13_reverse_monotonicity_B4_ge_B6
import Theorems.hex_ea.hex_4c.Thm_WignerMomentMagic_sumSq_iabs
import Theorems.hex_a0.hex_9a.Thm_WignerMomentMagic_sumSq_nonneg

open WignerMomentMagic

theorem solution (xs : List Int) :
    ipowInt (sumPow 2 xs) 5 * (sumPow 4 xs * sumPow 4 xs) ≤
      ipowInt (sumPow 2 xs) 6 * sumPow 6 xs := by
  have h13 := T13_reverse_monotonicity_B4_ge_B6 xs
  have hS2_nn : 0 ≤ sumPow 2 xs := by rw [← sumSq_iabs]; exact sumSq_nonneg _
  have h5_nn : 0 ≤ ipowInt (sumPow 2 xs) 5 := by
    simp only [ipowInt, Int.mul_one]
    exact Int.mul_nonneg hS2_nn (Int.mul_nonneg hS2_nn (Int.mul_nonneg hS2_nn (Int.mul_nonneg hS2_nn hS2_nn)))
  have hmul := Int.mul_le_mul_of_nonneg_left h13 h5_nn
  have h6 : ipowInt (sumPow 2 xs) 5 * (sumPow 2 xs * sumPow 6 xs) = ipowInt (sumPow 2 xs) 6 * sumPow 6 xs := by
    rw [← Int.mul_assoc, Int.mul_comm (ipowInt (sumPow 2 xs) 5) (sumPow 2 xs)]
    rfl
  rw [h6] at hmul
  exact hmul
