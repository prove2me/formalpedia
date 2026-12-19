-- Prove2me | solution 1 for ProperEqExtensive.Sec3.partDelta_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:08:34.246035+00:00
-- url     : https://prove2.me/submissions/ea03d29d-7d14-4744-9f0a-387914bdb879

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem wz_abs_le {d : ℕ} (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) (hv : ∀ i : Fin d, |v i.succ| ≤ 1) :
    |wz w v| ≤ wnorm1 w := by
  unfold wz wnorm1
  calc |∑ i, (w i : ℝ) * v i.succ| ≤ ∑ i, |(w i : ℝ) * v i.succ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |(w i : ℝ)| := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul]
        calc |(w i : ℝ)| * |v i.succ| ≤ |(w i : ℝ)| * 1 :=
              mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
          _ = |(w i : ℝ)| := mul_one _

theorem wnorm1_nonneg {d : ℕ} (w : Fin d → ℤ) : 0 ≤ wnorm1 w :=
  Finset.sum_nonneg fun i _ => abs_nonneg _

theorem partDelta_bounds' {d : ℕ} (w : Fin d → ℤ) :
    (∀ v ∈ partX w, ∀ y : ℝ, 0 ≤ y → y ≤ 1 → |partDelta w v y| ≤ 1 / 3) ∧
      Pi.single 0 1 ∈ partX w ∧ partDelta w (Pi.single 0 1) 1 < 0 := by
  have hN := wnorm1_nonneg w
  have hD : 0 < 3 * (1 + wnorm1 w) := by linarith
  have hwz0 : wz w (Pi.single 0 1) = 0 := by
    unfold wz; simp [Pi.single_apply, Fin.succ_ne_zero]
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨ht0, ht1, hz, hw⟩ y hy0 hy1
    have hz1 : ∀ i : Fin d, |v i.succ| ≤ 1 := fun i => (hz i).trans (by linarith)
    have hwzb := wz_abs_le w v hz1
    have hE : |1 - wz w v - 2 * v 0| ≤ 1 + wnorm1 w := by
      rw [abs_le]; constructor
      · linarith
      · linarith [neg_abs_le (wz w v)]
    unfold partDelta
    rw [abs_mul, abs_div, abs_of_nonneg hy0, abs_of_pos hD]
    calc y / (3 * (1 + wnorm1 w)) * |1 - wz w v - 2 * v 0|
        ≤ 1 / (3 * (1 + wnorm1 w)) * (1 + wnorm1 w) := by
          apply mul_le_mul (div_le_div_of_nonneg_right hy1 hD.le) hE (abs_nonneg _) (by positivity)
      _ = 1 / 3 := by field_simp
  · refine ⟨by simp, by simp, fun i => ?_, ?_⟩
    · simp [Pi.single_apply, Fin.succ_ne_zero]
    · rw [hwz0]; simp
  · unfold partDelta
    rw [hwz0]
    simp only [Pi.single_eq_same]
    have : (1 : ℝ) / (3 * (1 + wnorm1 w)) > 0 := by positivity
    nlinarith

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {d : ℕ} (w : Fin d → ℤ) :
    (∀ v ∈ partX w, ∀ y : ℝ, 0 ≤ y → y ≤ 1 → |partDelta w v y| ≤ 1 / 3) ∧
      Pi.single 0 1 ∈ partX w ∧ partDelta w (Pi.single 0 1) 1 < 0 :=
  ProperEqExtensive.Sec3.partDelta_bounds' w
