-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_uniform_bound_pi_sq_div_six
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:43:30.416222+00:00
-- url     : https://prove2.me/submissions/ac3678e4-165c-4ceb-8754-496d7d9ccd4e

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex
import Theorems.hex_a3.hex_b6.Thm_FoundationsML_ModelSelection_srm_deviation_tail_bound_pi_sq_div_six
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (hsep : ∀ k, 1 ≤ k → ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ Hk k ∧
      ∀ h ∈ Hk k, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ h, (∃ k, 1 ≤ k ∧ h ∈ Hk k) →
        GeneralizationError D c h ≤ EmpiricalError S c h +
          RademacherComplexity D (Hk (LeastIndex Hk h)) m +
          Real.sqrt (Real.log (LeastIndex Hk h) / m) +
          Real.sqrt (Real.log (Real.pi ^ 2 / (6 * δ)) / (2 * m))}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set ε := Real.sqrt (Real.log (Real.pi ^ 2 / (6 * δ)) / (2 * m)) with hε
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi9 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hq : 1 < Real.pi ^ 2 / (6 * δ) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hlog : 0 < Real.log (Real.pi ^ 2 / (6 * δ)) := Real.log_pos hq
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hval : Real.pi ^ 2 / 6 * Real.exp (-2 * m * ε ^ 2) = δ := by
    rw [hε, Real.sq_sqrt (by positivity),
      show -2 * (m : ℝ) * (Real.log (Real.pi ^ 2 / (6 * δ)) / (2 * m)) =
        -Real.log (Real.pi ^ 2 / (6 * δ)) by field_simp,
      Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hT := srm_deviation_tail_bound_pi_sq_div_six D c hc hc_meas Hk hHk hHk_meas hNested hsep m
    hm hHk_sup ε hε0
  rw [hval] at hT
  refine prob_ge_one_sub_of_compl_le μ _ δ hδ.le (le_trans (measure_mono ?_) hT)
  intro S hS
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le, exists_prop] at hS ⊢
  obtain ⟨h, hmem, hlt⟩ := hS
  exact ⟨h, hmem, by linarith⟩
