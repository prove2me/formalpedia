-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_inverse_square_penalty_expected_fast_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:43:41.13665+00:00
-- url     : https://prove2.me/submissions/e66a4d51-0f15-460c-b78c-ce8ed792591d

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_3c.hex_27.Thm_FoundationsML_ModelSelection_srm_prior_weighted_expected_fast_rate

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ k, MeasurableSet {x | h k x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → ℕ) (hsel_meas : Measurable sel)
    (hsel1 : ∀ S, 1 ≤ sel S)
    (hopt : ∀ S k, 1 ≤ k →
      EmpiricalError S c (h (sel S)) + Real.log (Real.pi ^ 2 * (sel S : ℝ) ^ 2 / 6) / m ≤
        EmpiricalError S c (h k) + Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / m)
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ S, GeneralizationError D c (h (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      2 * GeneralizationError D c (h k) + 2 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / m := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set w : ℕ → ℝ := fun n => 6 / Real.pi ^ 2 * (1 / (n : ℝ) ^ 2) with hw
  have hHas : HasSum w 1 := by
    have := hasSum_zeta_two.mul_left (6 / Real.pi ^ 2)
    have e : 6 / Real.pi ^ 2 * (Real.pi ^ 2 / 6) = 1 := by field_simp
    rw [e] at this
    exact this
  have hw0 : ∀ n, 0 ≤ w n := fun n => by simp only [hw]; positivity
  have hwpos : ∀ n, 0 < w n → 1 ≤ n := by
    intro n hn
    by_contra hc
    have : n = 0 := by omega
    subst this
    simp [hw] at hn
  have hwpos' : ∀ n, 1 ≤ n → 0 < w n := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hw]; positivity
  have hlog : ∀ n, 1 ≤ n → Real.log (1 / w n) = Real.log (Real.pi ^ 2 * (n : ℝ) ^ 2 / 6) := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    congr 1
    simp only [hw]
    field_simp
  have hopt' : ∀ S i, 0 < w i →
      EmpiricalError S c (h (sel S)) + Real.log (1 / w (sel S)) / m ≤
        EmpiricalError S c (h i) + Real.log (1 / w i) / m := by
    intro S i hi
    rw [hlog _ (hsel1 S), hlog _ (hwpos i hi)]
    exact hopt S i (hwpos i hi)
  have key := srm_prior_weighted_expected_fast_rate D c h hA w hw0 hHas.summable
    (le_of_eq hHas.tsum_eq) m hm sel hsel_meas (fun S => hwpos' _ (hsel1 S)) hopt' k (hwpos' k hk)
  rw [hlog k hk] at key
  exact key
