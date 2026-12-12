-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm09_Bn_QSeven_matrix_shifted_pd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:08:07.828341+00:00
-- url     : https://prove2.me/submissions/46d4e268-cb65-45e8-b941-ada0621c69b3

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_63.hex_3e.Thm_CartanKillingClosureChevalleyRicci_horner_pos

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let M : Mat2 := ⟨6 * n + 3, -(2 * n - 2), -(2 * n - 2), 6 * n + 1⟩
    M.tr = 4 * (3 * n + 1) ∧
    M.det = (32 * m + 224) * m + 383 ∧
    0 < M.tr ∧ 0 < M.det := by
  intro m M
  have hm : 0 ≤ m := by omega
  have et : M.tr = 4 * (3 * n + 1) := by simp only [M, Mat2.tr]; grind
  have ed : M.det = (32 * m + 224) * m + 383 := by simp only [M, Mat2.det]; grind
  have hd : 0 < M.det := by rw [ed]; exact horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)
  exact ⟨et, ed, by omega, hd⟩
