-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm13_Bn_Chev_matrix_neg_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:17:53.47736+00:00
-- url     : https://prove2.me/submissions/dc8dd20a-70e8-4612-91bf-eda27ef11f71

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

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
  obtain ⟨k, rfl⟩ : ∃ k : Int, n = k + 3 := ⟨n - 3, by ring⟩
  have hk : 0 ≤ k := by linarith
  have hE : 0 < E := by
    show 0 < (k+3) * (17 * (k+3) ^ 2 - 32 * (k+3) + 14)
    nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk]
  have hm : m = k := by show k + 3 - 3 = k; ring
  have h3 : M.det = -680 * E * (((((92480 * m + 818788) * m + 2730082) * m + 4237362) * m + 2990536) * m + 732663) := by
    simp only [M, E, hm, Mat2.det, mat_Bn_Chev_QStriv]; ring
  refine ⟨hE, ?_, h3, ?_⟩
  · simp only [M, Mat2.tr, mat_Bn_Chev_QStriv]; ring
  · rw [h3]
    have : 0 < ((((92480 * m + 818788) * m + 2730082) * m + 4237362) * m + 2990536) * m + 732663 := by
      rw [hm]; positivity
    nlinarith
