-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm02_Cn_Qm_matrix_sylvester
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:19:10.80371+00:00
-- url     : https://prove2.me/submissions/23d374e1-ec88-4f04-8a77-8bfb90e1756a

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_63.hex_3e.Thm_CartanKillingClosureChevalleyRicci_horner_pos

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let M := mat_Cn_Qm n
    M.a12 = M.a21 ∧ M.a13 = M.a31 ∧ M.a23 = M.a32 ∧
    M.minor1 = 3 * (4 * m + 7) ∧
    M.minor2 = 3 * ((88 * m + 302) * m + 211) ∧
    M.minor3 = 36 * ((((88 * m + 726) * m + 2013) * m + 2173) * m + 798) ∧
    0 < M.minor1 ∧ 0 < M.minor2 ∧ 0 < M.minor3 := by
  intro m M
  have hm : 0 ≤ m := by omega
  have e1 : M.minor1 = 3 * (4 * m + 7) := by simp only [M, mat_Cn_Qm, Mat3.minor1]; grind
  have e2 : M.minor2 = 3 * ((88 * m + 302) * m + 211) := by simp only [M, mat_Cn_Qm, Mat3.minor2]; grind
  have e3 : M.minor3 = 36 * ((((88 * m + 726) * m + 2013) * m + 2173) * m + 798) := by
    simp only [M, mat_Cn_Qm, Mat3.minor3]; grind
  have hp2 : 0 < (88 * m + 302) * m + 211 :=
    horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)
  have hp3 : 0 < (((88 * m + 726) * m + 2013) * m + 2173) * m + 798 :=
    horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)) (by decide)) (by decide)
  refine ⟨rfl, rfl, rfl, e1, e2, e3, by omega, ?_, ?_⟩
  · rw [e2]; exact Int.mul_pos (by decide) hp2
  · rw [e3]; exact Int.mul_pos (by decide) hp3
