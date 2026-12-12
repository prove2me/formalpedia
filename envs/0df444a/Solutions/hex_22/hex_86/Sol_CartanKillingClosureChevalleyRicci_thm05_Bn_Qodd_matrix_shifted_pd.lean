-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm05_Bn_Qodd_matrix_shifted_pd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:20:11.130417+00:00
-- url     : https://prove2.me/submissions/91e9b000-8f25-47c3-aeb6-53df1a42e9a7

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_63.hex_3e.Thm_CartanKillingClosureChevalleyRicci_horner_pos

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let M := mat_Bn_Qodd_shifted n
    let den := 4 * (2 * n - 3)
    0 < den ∧
    M.tr = (2 * n - 3) * (8 * n + 3) ∧
    M.det = 4 * (2 * n - 3) * ((16 * m + 76) * m + 81) ∧
    0 < M.tr ∧ 0 < M.det := by
  intro m M den
  have hm : 0 ≤ m := by omega
  have et : M.tr = (2 * n - 3) * (8 * n + 3) := by simp only [M, mat_Bn_Qodd_shifted, Mat2.tr]; grind
  have ed : M.det = 4 * (2 * n - 3) * ((16 * m + 76) * m + 81) := by
    simp only [M, mat_Bn_Qodd_shifted, Mat2.det]; grind
  have hpd : 0 < (16 * m + 76) * m + 81 :=
    horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)
  refine ⟨by omega, et, ed, ?_, ?_⟩
  · rw [et]; exact Int.mul_pos (by omega) (by omega)
  · rw [ed]; exact Int.mul_pos (by omega) hpd
