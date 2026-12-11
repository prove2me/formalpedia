-- Prove2me | solution 2 for CoadjointFlagSync.quantitative_strict_saddle_cs_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:49:48.730898+00:00
-- url     : https://prove2.me/submissions/dd3aabba-9560-403e-9b4d-547b8b4fbc43

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
import Theorems.hex_25.hex_03.Thm_CoadjointFlagSync_cs_weighted_2
import Theorems.hex_26.hex_b3.Thm_CoadjointFlagSync_mul_pair_sq
import Theorems.hex_ef.hex_7d.Thm_CoadjointFlagSync_pow2_eq
import Theorems.hex_22.hex_7b.Thm_CoadjointFlagSync_pow4_eq
import Theorems.hex_17.hex_64.Thm_CoadjointFlagSync_sq_mono_nonneg
import Theorems.hex_19.hex_b1.Thm_CoadjointFlagSync_sq_nonneg
import Theorems.hex_93.hex_19.Thm_CoadjointFlagSync_two_sq_sum

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D1 D2 x1 x2 : Int)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) :
    (D1 * x1 + D2 * x2) ^ 4 ≤ 2 * (D1 + D2) ^ 2 * (D1 ^ 2 * x1 ^ 4 + D2 ^ 2 * x2 ^ 4) := by
  rw [pow4_eq, pow2_eq, pow2_eq, pow2_eq, pow4_eq, pow4_eq]
  have s1 : (D1 * x1 + D2 * x2) * (D1 * x1 + D2 * x2)
      ≤ (D1 + D2) * (D1 * (x1 * x1) + D2 * (x2 * x2)) := by
    have hd := cs_weighted_2 D1 D2 x1 x2
    have hnn : 0 ≤ D1 * D2 * ((x1 - x2) * (x1 - x2)) :=
      Int.mul_nonneg (Int.mul_nonneg hD1 hD2) (sq_nonneg _)
    omega
  have hsq1 : ((D1 * x1 + D2 * x2) * (D1 * x1 + D2 * x2))
      * ((D1 * x1 + D2 * x2) * (D1 * x1 + D2 * x2))
      ≤ ((D1 + D2) * (D1 * (x1 * x1) + D2 * (x2 * x2)))
      * ((D1 + D2) * (D1 * (x1 * x1) + D2 * (x2 * x2))) :=
    sq_mono_nonneg (sq_nonneg _) s1
  have hrew : ((D1 + D2) * (D1 * (x1 * x1) + D2 * (x2 * x2)))
      * ((D1 + D2) * (D1 * (x1 * x1) + D2 * (x2 * x2)))
      = ((D1 + D2) * (D1 + D2))
      * ((D1 * (x1 * x1) + D2 * (x2 * x2)) * (D1 * (x1 * x1) + D2 * (x2 * x2))) :=
    mul_pair_sq _ _
  have s2 : (D1 * (x1 * x1) + D2 * (x2 * x2)) * (D1 * (x1 * x1) + D2 * (x2 * x2))
      ≤ 2 * (D1 * D1 * ((x1 * x1) * (x1 * x1)) + D2 * D2 * ((x2 * x2) * (x2 * x2))) := by
    have hd := two_sq_sum (D1 * (x1 * x1)) (D2 * (x2 * x2))
    have hnn : 0 ≤ (D1 * (x1 * x1) - D2 * (x2 * x2)) * (D1 * (x1 * x1) - D2 * (x2 * x2)) :=
      sq_nonneg _
    rw [mul_pair_sq D1 (x1 * x1), mul_pair_sq D2 (x2 * x2)] at hd
    omega
  have hstep2 : ((D1 + D2) * (D1 + D2))
      * ((D1 * (x1 * x1) + D2 * (x2 * x2)) * (D1 * (x1 * x1) + D2 * (x2 * x2)))
      ≤ ((D1 + D2) * (D1 + D2))
      * (2 * (D1 * D1 * ((x1 * x1) * (x1 * x1)) + D2 * D2 * ((x2 * x2) * (x2 * x2)))) :=
    Int.mul_le_mul_of_nonneg_left s2 (sq_nonneg _)
  have hcomm : ((D1 + D2) * (D1 + D2))
      * (2 * (D1 * D1 * ((x1 * x1) * (x1 * x1)) + D2 * D2 * ((x2 * x2) * (x2 * x2))))
      = 2 * ((D1 + D2) * (D1 + D2))
      * (D1 * D1 * ((x1 * x1) * (x1 * x1)) + D2 * D2 * ((x2 * x2) * (x2 * x2))) := by
    rw [← Int.mul_assoc, Int.mul_comm ((D1 + D2) * (D1 + D2)) 2]
  rw [hrew] at hsq1
  exact Int.le_trans hsq1 (hcomm ▸ hstep2)
