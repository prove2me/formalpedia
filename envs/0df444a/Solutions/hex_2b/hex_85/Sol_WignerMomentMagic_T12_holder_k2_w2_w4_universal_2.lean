-- Prove2me | solution 2 for WignerMomentMagic.T12_holder_k2_w2_w4_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:44:08.819709+00:00
-- url     : https://prove2.me/submissions/06bcf70d-9e8a-46a2-8d05-5e9eb2231bf8

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_16.hex_89.Thm_WignerMomentMagic_T08_cauchy_schwarz_finite_list
import Theorems.hex_3c.hex_05.Thm_WignerMomentMagic_T09_nonneg_dist_H1_psd
import Theorems.hex_d6.hex_9a.Thm_WignerMomentMagic_dotProd_iabs_sq
import Theorems.hex_81.hex_23.Thm_WignerMomentMagic_sumAbs_nonneg
import Theorems.hex_77.hex_a6.Thm_WignerMomentMagic_sumPow1_iabs
import Theorems.hex_07.hex_93.Thm_WignerMomentMagic_sumPow2_iabs
import Theorems.hex_f7.hex_61.Thm_WignerMomentMagic_sumPow3_iabs_nonneg
import Theorems.hex_ea.hex_4c.Thm_WignerMomentMagic_sumSq_iabs
import Theorems.hex_a0.hex_9a.Thm_WignerMomentMagic_sumSq_nonneg
import Theorems.hex_62.hex_3b.Thm_WignerMomentMagic_sumSq_sq

open WignerMomentMagic

theorem solution (xs : List Int) :
    sumPow 2 xs * sumPow 2 xs * sumPow 2 xs ≤ sumAbs xs * sumAbs xs * sumPow 4 xs := by
  have hnn : ∀ y ∈ xs.map iabs, 0 ≤ y := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    unfold iabs
    cases Int.decLt x 0 with
    | isTrue h => simp only [h, ↓reduceIte]; omega
    | isFalse h => simp only [h, ↓reduceIte]; omega
  have hlen : (xs.map iabs).length = (xs.map (fun x => x * x)).length := by simp
  have hcs := T08_cauchy_schwarz_finite_list (xs.map iabs) (xs.map (fun x => x * x)) hlen
  rw [dotProd_iabs_sq, sumSq_iabs, sumSq_sq] at hcs
  have ht9 := T09_nonneg_dist_H1_psd (xs.map iabs) hnn
  rw [sumPow1_iabs, sumPow2_iabs] at ht9
  have hS2_nn : 0 ≤ sumPow 2 xs := by rw [← sumSq_iabs]; exact sumSq_nonneg _
  have hS1_nn : 0 ≤ sumAbs xs := sumAbs_nonneg xs
  have hS3_nn : 0 ≤ sumPow 3 (xs.map iabs) := sumPow3_iabs_nonneg xs
  have hstep1 : sumPow 2 xs * sumPow 2 xs * (sumPow 2 xs * sumPow 2 xs)
      ≤ sumAbs xs * sumPow 3 (xs.map iabs) * (sumAbs xs * sumPow 3 (xs.map iabs)) := by
    have hmul1 := Int.mul_le_mul_of_nonneg_right ht9 (Int.mul_nonneg hS2_nn hS2_nn)
    have hmul2 := Int.mul_le_mul_of_nonneg_left ht9 (Int.mul_nonneg hS1_nn hS3_nn)
    exact Int.le_trans hmul1 hmul2
  have hstep2 : sumAbs xs * sumPow 3 (xs.map iabs) * (sumAbs xs * sumPow 3 (xs.map iabs))
      = sumAbs xs * sumAbs xs * (sumPow 3 (xs.map iabs) * sumPow 3 (xs.map iabs)) := by
    rw [Int.mul_assoc (sumAbs xs) (sumPow 3 (xs.map iabs)),
        Int.mul_left_comm (sumPow 3 (xs.map iabs)) (sumAbs xs),
        ← Int.mul_assoc (sumAbs xs) (sumAbs xs)]
  rw [hstep2] at hstep1
  have hstep3 := Int.mul_le_mul_of_nonneg_left hcs (Int.mul_nonneg hS1_nn hS1_nn)
  have hcomb := Int.le_trans hstep1 hstep3
  cases Int.decEq (sumPow 2 xs) 0 with
  | isTrue hz =>
    rw [hz]
    have hS4_nn : 0 ≤ sumPow 4 xs := by rw [← sumSq_sq]; exact sumSq_nonneg _
    have hrhs := Int.mul_nonneg (Int.mul_nonneg hS1_nn hS1_nn) hS4_nn
    omega
  | isFalse hnz =>
    have hpos : 0 < sumPow 2 xs := by omega
    have hL : sumPow 2 xs * sumPow 2 xs * (sumPow 2 xs * sumPow 2 xs)
        = sumPow 2 xs * (sumPow 2 xs * sumPow 2 xs * sumPow 2 xs) := by
      rw [Int.mul_assoc (sumPow 2 xs) (sumPow 2 xs) (sumPow 2 xs * sumPow 2 xs),
          ← Int.mul_assoc (sumPow 2 xs) (sumPow 2 xs) (sumPow 2 xs)]
    have hR : sumAbs xs * sumAbs xs * (sumPow 2 xs * sumPow 4 xs)
        = sumPow 2 xs * (sumAbs xs * sumAbs xs * sumPow 4 xs) := by
      rw [Int.mul_left_comm (sumAbs xs * sumAbs xs) (sumPow 2 xs) (sumPow 4 xs)]
    rw [hL, hR] at hcomb
    cases Int.decLt (sumAbs xs * sumAbs xs * sumPow 4 xs) (sumPow 2 xs * sumPow 2 xs * sumPow 2 xs) with
    | isTrue hbad =>
      have hlt := Int.mul_lt_mul_of_pos_left hbad hpos
      omega
    | isFalse hok => omega
