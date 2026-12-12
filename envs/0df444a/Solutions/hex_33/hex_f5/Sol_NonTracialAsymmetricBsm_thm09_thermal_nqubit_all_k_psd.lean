-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm09_thermal_nqubit_all_k_psd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:20:20.355535+00:00
-- url     : https://prove2.me/submissions/079344fd-8b89-45d7-8a17-3a54c10a342f

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (n k a b P C : Int)
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    (ha : 0 < a) (hb : a ≤ b)
    (hP : 4 ≤ P) (hC : C = P - 1) :
    let a11 := 2 * (a * (n * P - 2 * C * k) + b * n * (2 * C - P))
    let a22 := 4 * b * C * k
    let a12sq := 16 * C * C * a * b * k * (n - k)
    0 < a11 ∧ 0 < a22 ∧
    a11 * a22 - a12sq = 8 * n * b * C * k * (b - a) * (2 * C - P) ∧
    0 ≤ a11 * a22 - a12sq := by
  have h2CP : 0 < 2 * C - P := by omega
  have hCpos : 0 < C := by omega
  have hbpos : 0 < b := by omega
  have hnk : 0 < n - k := by omega
  have ha11_rew :
      2 * (a * (n * P - 2 * C * k) + b * n * (2 * C - P)) =
      2 * ((b - a) * n * (2 * C - P) + a * (2 * C * (n - k))) := by grind
  have ht1 : 0 ≤ (b - a) * n * (2 * C - P) :=
    int_mul_nonneg (int_mul_nonneg (by omega) (by omega)) (by omega)
  have ht2 : 0 < 2 * C * (n - k) := int_mul_pos (by omega) hnk
  have ht4 : 0 < a * (2 * C * (n - k)) := int_mul_pos ha ht2
  have ha11_pos : 0 < 2 * (a * (n * P - 2 * C * k) + b * n * (2 * C - P)) := by omega
  have ha22_pos : 0 < 4 * b * C * k :=
    int_mul_pos (int_mul_pos (int_mul_pos (by omega) hbpos) hCpos) (by omega)
  have hdet_eq :
      2 * (a * (n * P - 2 * C * k) + b * n * (2 * C - P)) * (4 * b * C * k) -
      16 * C * C * a * b * k * (n - k) =
      8 * n * b * C * k * (b - a) * (2 * C - P) := by grind
  have hdet_nn : 0 ≤ 8 * n * b * C * k * (b - a) * (2 * C - P) := by
    have hA : 0 ≤ 8 * n := by omega
    have hB : 0 ≤ b * C * k := int_mul_nonneg (int_mul_nonneg (by omega) (by omega)) (by omega)
    have hC' : 0 ≤ (b - a) * (2 * C - P) := int_mul_nonneg (by omega) (by omega)
    have hAB : 0 ≤ (8 * n) * (b * C * k) := int_mul_nonneg hA hB
    have hABC : 0 ≤ ((8 * n) * (b * C * k)) * ((b - a) * (2 * C - P)) := int_mul_nonneg hAB hC'
    grind
  exact ⟨ha11_pos, ha22_pos, hdet_eq, by omega⟩
