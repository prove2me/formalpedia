-- Prove2me | solution 1 for OnlinePerceptronIsolation.Binary.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:38:39.198054+00:00
-- url     : https://prove2.me/submissions/1af7ef81-e843-4b07-9c35-32e03771c8da

import Theorems.hex_d0.hex_a1.Thm_OnlinePerceptronIsolation_Binary_lemma_A_3
import Theorems.hex_07.hex_f3.Thm_OnlinePerceptronIsolation_Binary_shell_bound
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open OnlinePerceptronIsolation.Binary

theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ (m r : ℕ), 3 ≤ m → 3 ≤ r →
      ∀ (ϕ : (Fin m → ℝ) → ℝ), Measurable ϕ →
        (∀ y, ϕ y = 1 ∨ ϕ y = -1) → ∀ θ : Fin m → ℝ,
        (ABPOnline.gaussMat m r).real (uniquenessEvent ϕ θ) ≤
          C * (1 / m +
            ((Real.log m) ^ (3 / 2 : ℝ) * Real.log r + (Real.log m) ^ 2) /
              Real.sqrt r + Real.log m / Real.sqrt r) := by
  obtain ⟨C, hC, hS⟩ := shell_bound
  refine ⟨6 * C + 2, by positivity, ?_⟩
  intro m r hm hr ϕ hϕ hsign θ
  have hA := lemma_A_3 m r (by omega) (by omega) ϕ hϕ hsign θ
  have hδ : 0 ≤ 6 * Real.sqrt (Real.log m / r) := by positivity
  have hB := hS m r hm hr ϕ hϕ hsign θ _ hδ
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
  -- δ √log m = 6 log m / √r
  have hkey : 6 * Real.sqrt (Real.log m / r) * Real.sqrt (Real.log m)
      = 6 * (Real.log m / Real.sqrt r) := by
    rw [Real.sqrt_div hlog, mul_assoc, div_mul_eq_mul_div, Real.mul_self_sqrt hlog]
  rw [hkey] at hB
  set R := ((Real.log m) ^ (3 / 2 : ℝ) * Real.log r + (Real.log m) ^ 2) / Real.sqrt r with hR
  have hR0 : 0 ≤ R := by positivity
  have hL0 : 0 ≤ Real.log m / Real.sqrt r := by positivity
  have hm0 : 0 < (1 / (m : ℝ)) := by positivity
  have h2m : (2 : ℝ) / m = 2 * (1 / m) := by ring
  calc (ABPOnline.gaussMat m r).real (uniquenessEvent ϕ θ)
      ≤ C * (6 * (Real.log m / Real.sqrt r) + R) + 2 / m := by linarith
    _ ≤ (6 * C + 2) * (1 / m + R + Real.log m / Real.sqrt r) := by
      rw [h2m]; nlinarith
