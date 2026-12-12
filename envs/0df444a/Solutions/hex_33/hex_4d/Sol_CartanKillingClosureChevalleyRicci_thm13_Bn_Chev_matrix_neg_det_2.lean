-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm13_Bn_Chev_matrix_neg_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:09:03.691908+00:00
-- url     : https://prove2.me/submissions/e7397111-c026-4df8-ba93-3251dc6a469a

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_63.hex_3e.Thm_CartanKillingClosureChevalleyRicci_horner_pos

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let E := n * (17 * n ^ 2 - 32 * n + 14)
    let M := mat_Bn_Chev_QStriv n
    0 < E ∧
    M.tr = 5 * (4624 * n ^ 4 - 12223 * n ^ 3 + 10432 * n ^ 2 - 1858 * n - 1560) ∧
    M.det = -680 * E * (((((92480 * m + 818788) * m + 2730082) * m + 4237362) * m + 2990536) * m + 732663) ∧
    M.det < 0 := by
  intro m E M
  have hm : 0 ≤ m := by omega
  have eE : 17 * n ^ 2 - 32 * n + 14 = (17 * m + 70) * m + 71 := by grind
  have hE : 0 < E := by
    have hfac : 0 < 17 * n ^ 2 - 32 * n + 14 := by
      rw [eE]; exact horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)
    exact Int.mul_pos (by omega) hfac
  have et : M.tr = 5 * (4624 * n ^ 4 - 12223 * n ^ 3 + 10432 * n ^ 2 - 1858 * n - 1560) := by
    simp only [M, mat_Bn_Chev_QStriv, Mat2.tr]; grind
  have ed : M.det = -680 * E * (((((92480 * m + 818788) * m + 2730082) * m + 4237362) * m + 2990536) * m + 732663) := by
    simp only [M, mat_Bn_Chev_QStriv, Mat2.det, E]; grind
  have hpos : 0 < (((((92480 * m + 818788) * m + 2730082) * m + 4237362) * m + 2990536) * m + 732663) :=
    horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (horner_pos hm (by decide) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  have hneg : M.det < 0 := by
    rw [ed]
    have h1 : 0 < 680 * E * (((((92480 * m + 818788) * m + 2730082) * m + 4237362) * m + 2990536) * m + 732663) :=
      Int.mul_pos (Int.mul_pos (by decide) hE) hpos
    have h2 : -680 * E * (((((92480 * m + 818788) * m + 2730082) * m + 4237362) * m + 2990536) * m + 732663) =
      -(680 * E * (((((92480 * m + 818788) * m + 2730082) * m + 4237362) * m + 2990536) * m + 732663)) := by grind
    omega
  exact ⟨hE, et, ed, hneg⟩
