-- Prove2me | solution 1 for OnlineBudgetAlloc.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:29:04.988006+00:00
-- url     : https://prove2.me/submissions/23963ba7-120c-4bbb-bafc-45257509d1f6

import Mathlib
import Definitions.hex_f3.hex_77.Def_OnlineBudgetAlloc_Fpot

open OnlineBudgetAlloc

lemma obal7_int (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, (1 - c / x) = (b - a) - c * Real.log (b / a) := by
  have hc : IntervalIntegrable (fun x : ℝ => c / x) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro x hx
    rcases Set.mem_uIcc.1 hx with h | h <;> simp <;> linarith [h.1]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hc]
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

theorem solution (N : ℝ) (hN : 0 < N) :
    11 * (N / Real.exp 1) / 12 +
        3 / 4 * (∫ x in (2 * N / 3)..N, (1 - N / Real.exp 1 / x)) +
        (∫ x in (0 : ℝ)..(2 * N / 3), OnlineBudgetAlloc.Fpot (N / Real.exp 1) x) =
      (1 - 1 / Real.exp 1) * (11 * N / 12) := by
  set H := N / Real.exp 1 with hHdef
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : Real.exp 1 < 3 / 2 * 2 := by linarith [Real.exp_one_lt_d9]
  have he1 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hH : 0 < H := div_pos hN he
  have hHM : H < 2 * N / 3 := by
    rw [hHdef, div_lt_iff₀ he]; nlinarith
  have hHN : H * Real.exp 1 = N := by rw [hHdef]; field_simp
  have hF0 : ∀ x ∈ Set.Ioc 0 (2 * H / 3), Fpot H x = 0 := by
    intro x hx
    have hx0 := hx.1
    have h1 : H / x ≥ 3 / 2 := by rw [ge_iff_le, le_div_iff₀ hx0]; linarith [hx.2]
    unfold Fpot
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have hF1 : ∀ x ∈ Set.uIcc (2 * H / 3) H, Fpot H x = 1 / 4 * (1 - 2 / 3 * (H / x)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 : H / x ≥ 1 := by rw [ge_iff_le, le_div_iff₀ hx0]; linarith [hx.2]
    have h2 : H / x ≤ 3 / 2 := by rw [div_le_iff₀ hx0]; linarith [hx.1]
    unfold Fpot
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hF2 : ∀ x ∈ Set.uIcc H (2 * N / 3),
      Fpot H x = 3 / 4 * (1 - H / x) + 1 / 4 * (1 - 2 / 3 * (H / x)) := by
    intro x hx
    rw [Set.uIcc_of_le hHM.le] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 : H / x ≤ 1 := by rw [div_le_iff₀ hx0]; linarith [hx.1]
    unfold Fpot
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  have hFc : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable (Fpot H) MeasureTheory.volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    unfold Fpot
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hx0)
  have hI0 : IntervalIntegrable (Fpot H) MeasureTheory.volume 0 (2 * H / 3) := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
    exact (MeasureTheory.integrableOn_zero).congr_fun (fun x hx => (hF0 x hx).symm)
      measurableSet_Ioc
  have hI1 := hFc (2 * H / 3) H (by linarith) (by linarith)
  have hI2 := hFc H (2 * N / 3) hH hHM.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hI0 (hI1.trans hI2),
    ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  have e0 : ∫ x in (0 : ℝ)..(2 * H / 3), Fpot H x = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
      (Filter.Eventually.of_forall fun x hx => by
        rw [Set.uIoc_of_le (by linarith)] at hx; exact hF0 x hx)]
    simp
  have e1 : ∫ x in (2 * H / 3)..H, Fpot H x
      = 1 / 4 * ((H - 2 * H / 3) - 2 / 3 * H * Real.log (H / (2 * H / 3))) := by
    rw [intervalIntegral.integral_congr hF1, intervalIntegral.integral_const_mul]
    rw [← obal7_int _ _ (2 / 3 * H) (by linarith) hH]
    congr 1; congr 1; ext x; ring
  have e2 : ∫ x in H..(2 * N / 3), Fpot H x
      = 3 / 4 * ((2 * N / 3 - H) - H * Real.log (2 * N / 3 / H))
        + 1 / 4 * ((2 * N / 3 - H) - 2 / 3 * H * Real.log (2 * N / 3 / H)) := by
    rw [intervalIntegral.integral_congr hF2]
    have hc1 := obal7_int H (2 * N / 3) H hH (by linarith)
    have hc2 := obal7_int H (2 * N / 3) (2 / 3 * H) hH (by linarith)
    have i1 : IntervalIntegrable (fun x : ℝ => 1 - H / x) MeasureTheory.volume H (2 * N / 3) := by
      apply ContinuousOn.intervalIntegrable
      intro x hx; rw [Set.uIcc_of_le hHM.le] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      apply ContinuousAt.continuousWithinAt; fun_prop (disch := exact hx0)
    have i2 : IntervalIntegrable (fun x : ℝ => 1 - 2 / 3 * H / x) MeasureTheory.volume H
        (2 * N / 3) := by
      apply ContinuousOn.intervalIntegrable
      intro x hx; rw [Set.uIcc_of_le hHM.le] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      apply ContinuousAt.continuousWithinAt; fun_prop (disch := exact hx0)
    have : (fun x => 3 / 4 * (1 - H / x) + 1 / 4 * (1 - 2 / 3 * (H / x)))
        = fun x => 3 / 4 * (1 - H / x) + 1 / 4 * (1 - 2 / 3 * H / x) := by ext x; ring
    rw [this, intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc1, hc2]
  rw [e0, e1, e2, obal7_int _ _ H (by linarith) hN]
  have l1 : Real.log (H / (2 * H / 3)) = Real.log 3 - Real.log 2 := by
    rw [show H / (2 * H / 3) = 3 / 2 by field_simp, Real.log_div (by norm_num) (by norm_num)]
  have l2 : Real.log (2 * N / 3 / H) = Real.log 2 + 1 - Real.log 3 := by
    rw [show 2 * N / 3 / H = 2 * Real.exp 1 / 3 by rw [← hHN]; field_simp,
      Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) he.ne',
      Real.log_exp]
  have l3 : Real.log (N / (2 * N / 3)) = Real.log 3 - Real.log 2 := by
    rw [show N / (2 * N / 3) = 3 / 2 by field_simp, Real.log_div (by norm_num) (by norm_num)]
  rw [l1, l2, l3]
  have : N = H * Real.exp 1 := hHN.symm
  rw [show (1 : ℝ) - 1 / Real.exp 1 = 1 - H / N by rw [hHdef]; field_simp]
  field_simp
  ring
