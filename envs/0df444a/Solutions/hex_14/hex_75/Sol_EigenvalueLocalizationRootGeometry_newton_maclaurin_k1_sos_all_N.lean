-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.newton_maclaurin_k1_sos_all_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:08:54.806901+00:00
-- url     : https://prove2.me/submissions/d6df7479-b39f-4c44-a75c-014eb6fdf0c7

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_2a.hex_46.Thm_EigenvalueLocalizationRootGeometry_sq_nonneg_int
import Theorems.hex_38.hex_b5.Thm_EigenvalueLocalizationRootGeometry_sum1_congr
import Theorems.hex_a5.hex_c8.Thm_EigenvalueLocalizationRootGeometry_sum1_mul_left
import Theorems.hex_d1.hex_d1.Thm_EigenvalueLocalizationRootGeometry_sumPairs_nonneg
import Theorems.hex_ee.hex_93.Thm_EigenvalueLocalizationRootGeometry_sumPairs_sq_diff_identity

open EigenvalueLocalizationRootGeometry

theorem solution (r : Nat → Int) :
    ∀ N : Nat,
      ((N : Int) - 1) * (sum1 r N) ^ 2 - 2 * (N : Int) * sumPairs (fun i j => r i * r j) N
        = sumPairs (fun i j => (r i - r j) ^ 2) N ∧
      2 * (N : Int) * sumPairs (fun i j => r i * r j) N ≤ ((N : Int) - 1) * (sum1 r N) ^ 2 := by
  intro N
  have hsq : (sum1 r N) ^ 2 = sum1 (fun i => r i ^ 2) N + 2 * sumPairs (fun i j => r i * r j) N := by
    induction N with
    | zero => simp [sum1, sumPairs]
    | succ m ihm =>
      have h1 : sum1 r (m + 1) = sum1 r m + r (m + 1) := rfl
      have h2 : sum1 (fun i => r i ^ 2) (m + 1) = sum1 (fun i => r i ^ 2) m + r (m + 1) ^ 2 := rfl
      rw [h1, h2, sumPairs]
      have hline : sum1 (fun i => r i * r (m + 1)) m = r (m + 1) * sum1 r m := by
        rw [sum1_mul_left]; exact sum1_congr m (fun i _ _ => by grind)
      rw [hline]; grind
  have hdiff := sumPairs_sq_diff_identity r N
  have hid : ((N : Int) - 1) * (sum1 r N) ^ 2 - 2 * (N : Int) * sumPairs (fun i j => r i * r j) N
      = sumPairs (fun i j => (r i - r j) ^ 2) N := by
    grind
  have hnn : 0 ≤ sumPairs (fun i j => (r i - r j) ^ 2) N :=
    sumPairs_nonneg N (fun _ _ _ _ _ => sq_nonneg_int _)
  exact ⟨hid, by omega⟩
