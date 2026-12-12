-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm09_Bn_QSeven_matrix_shifted_pd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:08:32.566295+00:00
-- url     : https://prove2.me/submissions/ad1ce69d-fca6-4fe8-ba79-dcc54588ba17

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let M : Mat2 := ⟨6 * n + 3, -(2 * n - 2), -(2 * n - 2), 6 * n + 1⟩
    M.tr = 4 * (3 * n + 1) ∧
    M.det = (32 * m + 224) * m + 383 ∧
    0 < M.tr ∧ 0 < M.det := by
  intro m M
  simp only [m, M, Mat2.tr, Mat2.det]
  refine ⟨by ring, by ring, by omega, by nlinarith⟩
