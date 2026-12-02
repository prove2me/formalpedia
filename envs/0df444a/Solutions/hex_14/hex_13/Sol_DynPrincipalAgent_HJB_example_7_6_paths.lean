-- Prove2me | solution 1 for DynPrincipalAgent.HJB.example_7_6_paths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:06:40.661715+00:00
-- url     : https://prove2.me/submissions/31af38ec-0670-4909-b0cb-a25a62e368e4

import Mathlib

open MeasureTheory Set Real

namespace DynPrincipalAgent.HJB
namespace Ex76

theorem paths (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) :
    let x0 := -2 * exp (-C₀)
    let η : ℝ → ℝ := fun t => if t < 1 / 2 then C₀ else C₀ - log 3
    let X : ℝ → ℝ := fun s => x0 - ∫ r in (0:ℝ)..s, -exp (-(η r))
    let R0 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t)
    let R1 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t)
    let Lbar : ℝ → ℝ := fun t => ∫ _r in t..(1:ℝ), -exp (-C₀)
    let ηt : ℝ := -log (n + 4 * exp (-C₀))
    (∀ t ∈ Icc (0:ℝ) 1, R1 t ≤ R0 t ∧ R0 t ≤ Lbar t ∧ Lbar t = -exp (-C₀) * (1 - t)) ∧
    (∀ s ∈ Ico (0:ℝ) (1 / 2), R0 s - exp (-C₀) < X s) ∧
    X (1 / 2) = R0 (1 / 2) - exp (-C₀) ∧ X 1 = 0 ∧
    (x0 - n / 2) - (∫ _r in (1 / 2 : ℝ)..1, -exp (-ηt)) = 0 ∧
    ∫ _r in (1 / 2 : ℝ)..1, (0 - ηt) = (1 / 2) * log (n + 4 * exp (-C₀)) := by
  intro x0 η X R0 R1 Lbar ηt
  have he : 0 < exp (-C₀) := exp_pos _
  have h3 : exp (-(C₀ - log 3)) = 3 * exp (-C₀) := by
    rw [show -(C₀ - log 3) = log 3 + -C₀ by ring, exp_add, exp_log (by norm_num)]
  -- integral of η on [0, s] for s ≤ 1/2
  have hI1 : ∀ s, 0 ≤ s → s ≤ 1 / 2 → ∫ r in (0:ℝ)..s, -exp (-(η r)) = -exp (-C₀) * s := by
    intro s h0 hs
    rw [intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => -exp (-C₀)) fun r hr => ?_]
    · rw [setIntegral_const, Real.volume_real_Ioo_of_le h0, smul_eq_mul]; ring
    · simp only [η, if_pos (lt_of_lt_of_le hr.2 hs)]
  have hI2 : ∫ r in (1/2:ℝ)..1, -exp (-(η r)) = -(3 * exp (-C₀)) * (1 / 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ => -(3 * exp (-C₀))) fun r hr => ?_]
    · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
    · simp only [η, if_neg (not_lt.2 hr.1.le), h3]
  have hm : Measurable (fun r => -exp (-(η r))) := by
    have : Measurable η := Measurable.ite measurableSet_Iio measurable_const measurable_const
    exact (Real.measurable_exp.comp this.neg).neg
  have hII : ∀ a b : ℝ, IntervalIntegrable (fun r => -exp (-(η r))) volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := 3 * exp (-C₀)) (by simp)
      hm.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (exp_pos _)]
    by_cases hr : r < 1 / 2
    · simp only [η, if_pos hr]; linarith
    · simp only [η, if_neg hr, h3]; rfl
  have hpos : 0 < n + 4 * exp (-C₀) := by linarith
  have hηt : exp (-ηt) = n + 4 * exp (-C₀) := by
    simp only [ηt, neg_neg, exp_log hpos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hL : Lbar t = -exp (-C₀) * (1 - t) := by
      simp only [Lbar, intervalIntegral.integral_const, smul_eq_mul]; ring
    refine ⟨?_, ?_, hL⟩
    · by_cases h : t < 1 / 2
      · simp only [R1, R0, if_pos h, x0]; nlinarith [ht.1]
      · simp only [R1, R0, if_neg h, x0]; nlinarith [ht.2]
    · rw [hL]
      by_cases h : t < 1 / 2
      · simp only [R0, if_pos h, x0]; nlinarith
      · simp only [R0, if_neg h]; rfl
  · intro s hs
    have hX : X s = x0 + exp (-C₀) * s := by
      simp only [X, hI1 s hs.1 hs.2.le]; ring
    rw [hX]
    simp only [R0, if_pos hs.2, x0]
    nlinarith [hs.2]
  · have hX : X (1 / 2) = x0 + exp (-C₀) * (1 / 2) := by
      simp only [X, hI1 (1/2) (by norm_num) le_rfl]; ring
    rw [hX]
    simp only [R0, lt_irrefl, if_false, x0]; ring
  · simp only [X]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 (1/2)) (hII (1/2) 1),
      hI1 (1/2) (by norm_num) le_rfl, hI2]
    simp only [x0]; ring
  · rw [intervalIntegral.integral_const, smul_eq_mul, hηt]
    simp only [x0]; ring
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    simp only [ηt]; ring
end Ex76
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) :
    let x0 := -2 * exp (-C₀)
    let η : ℝ → ℝ := fun t => if t < 1 / 2 then C₀ else C₀ - log 3
    let X : ℝ → ℝ := fun s => x0 - ∫ r in (0:ℝ)..s, -exp (-(η r))
    let R0 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t)
    let R1 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t)
    let Lbar : ℝ → ℝ := fun t => ∫ _r in t..(1:ℝ), -exp (-C₀)
    let ηt : ℝ := -log (n + 4 * exp (-C₀))
    (∀ t ∈ Icc (0:ℝ) 1, R1 t ≤ R0 t ∧ R0 t ≤ Lbar t ∧ Lbar t = -exp (-C₀) * (1 - t)) ∧
    (∀ s ∈ Ico (0:ℝ) (1 / 2), R0 s - exp (-C₀) < X s) ∧
    X (1 / 2) = R0 (1 / 2) - exp (-C₀) ∧ X 1 = 0 ∧
    (x0 - n / 2) - (∫ _r in (1 / 2 : ℝ)..1, -exp (-ηt)) = 0 ∧
    ∫ _r in (1 / 2 : ℝ)..1, (0 - ηt) = (1 / 2) * log (n + 4 * exp (-C₀)) :=
  DynPrincipalAgent.HJB.Ex76.paths C₀ hC n hn
