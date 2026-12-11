-- Prove2me | solution 1 for Mata2024.Bridges.stitchedPolicyMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:35.979625+00:00
-- url     : https://prove2.me/submissions/22699d11-8504-4894-a8ff-776db6f46fc2

import Theorems.hex_f3.hex_c5.Thm_Mata2024_Bridges_stitchedStieltjesRegulator
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (A : ℕ → StieltjesFunction ℝ) (hA : ∀ n t, t < 0 → A n t = 0)
    (τ : ℕ → ℝ) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (N : ℝ → ℕ)
    (hN : ∀ t ≥ 0, τ (N t) ≤ t ∧ t < τ (N t+1))
    (L : ℝ≥0 → ℝ) (hL : Monotone L) (hL₀ : 0 ≤ L 0) (hLc : ∀ t, ContinuousWithinAt L (Ici t) t)
    (hF : ∀ t : ℝ≥0, L t = (∑ n ∈ Finset.range (N t), leftLim (A n) (τ (n+1)-τ n)) +
      A (N t) (t-τ (N t))) :
    pathMeasure L = Measure.sum (fun n => ((A n).measure.restrict (Iio (τ (n+1)-τ n))).map (fun s => τ n+s)) := by
  obtain ⟨B,hB0,hBμ,hBF⟩ :=
    Mata2024.Bridges.stitchedStieltjesRegulator A hA τ hτ hτ₀ N hN
  obtain ⟨V,hV0,hVF,hVμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes L hL hL₀ hLc
  have he : V = B := by
    ext t
    by_cases h : 0 ≤ t
    · have h₁ := hVF t.toNNReal
      have h₂ := hF t.toNNReal
      rw [Real.coe_toNNReal _ h] at h₁ h₂
      exact h₁.trans (h₂.trans (hBF t h).symm)
    · rw [hV0 t (lt_of_not_ge h),hB0 t (lt_of_not_ge h)]
  rw [← hVμ,he,hBμ]
