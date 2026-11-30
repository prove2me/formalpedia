-- Prove2me | solution 1 for FoundationsML.MultiClass.empirical_error_deviation_inverse_margin_profile_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:44:29.45868+00:00
-- url     : https://prove2.me/submissions/adca3468-7c88-42c4-8c16-266ad65cbbb2

import Mathlib
import Theorems.hex_f0.hex_94.Thm_FoundationsML_MultiClass_empirical_error_deviation_true_margin_band_bound
import Theorems.hex_9a.hex_79.Thm_FoundationsML_MultiClass_empirical_error_deviation_empirical_margin_band_bound
import Theorems.hex_4c.hex_a6.Thm_FoundationsML_MultiClass_margin_inverse_scale_plugin_bound

open MeasureTheory ProbabilityTheory Finset

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    0 < Rn →
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j,
        |(1 / (n : ℝ)) * ∑ i, (if F j (X i) ≤ 0 then (1 : ℝ) else 0) - (P {x | F j x ≤ 0}).toReal| >
        9 * Rn / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * (P {x | |F j x| ≤ δ}).toReal ≤ Rn} +
          Real.sqrt (Real.log (Real.logb 2
            (2 / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * (P {x | |F j x| ≤ δ}).toReal ≤ Rn})) / n) +
          t / Real.sqrt n} ≤
      ENNReal.ofReal (4 * Real.exp (-2 * t ^ 2)) ∧
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j,
        |(1 / (n : ℝ)) * ∑ i, (if F j (X i) ≤ 0 then (1 : ℝ) else 0) - (P {x | F j x ≤ 0}).toReal| >
        9 * Rn / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 |
            δ * ((1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0)) ≤ Rn} +
          Real.sqrt (Real.log (Real.logb 2
            (2 / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 |
              δ * ((1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0)) ≤ Rn})) / n) +
          t / Real.sqrt n} ≤
      ENNReal.ofReal (4 * Real.exp (-2 * t ^ 2)) := by
  intro Rn hR
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have key : ∀ (p : ℝ → ℝ), (∀ δ, 0 ≤ p δ) → (∀ δ, p δ ≤ 1) → ∀ (A : ℝ),
      A > 9 * Rn / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ Rn} +
          Real.sqrt (Real.log (Real.logb 2 (2 / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ Rn})) / n) +
          t / Real.sqrt n →
      A > (⨅ δ : Set.Ioc (0 : ℝ) 1, (p δ + (8 / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)))) + t / Real.sqrt n := by
    intro p hp0 hp1 A hA
    obtain ⟨-, -, hη⟩ := FoundationsML.MultiClass.margin_inverse_scale_plugin_bound p hp1 Rn hR n
    set D := A - (9 * Rn / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ Rn} +
          Real.sqrt (Real.log (Real.logb 2 (2 / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * p δ ≤ Rn})) / n) +
          t / Real.sqrt n) with hD
    obtain ⟨δ, hδ, hle⟩ := hη (D / 2) (by linarith)
    have hbdd : BddBelow (Set.range fun δ : Set.Ioc (0 : ℝ) 1 => p δ + (8 / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) := by
      refine ⟨0, ?_⟩; rintro _ ⟨δ, rfl⟩
      have h2 : 0 ≤ 8 / (δ : ℝ) * Rn := mul_nonneg (div_nonneg (by norm_num) δ.2.1.le) hR.le
      have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / (δ : ℝ))) / n)
      linarith [hp0 δ]
    have hinf := ciInf_le hbdd ⟨δ, hδ⟩
    simp only at hinf
    linarith
  refine ⟨(measure_mono ?_).trans
    (FoundationsML.MultiClass.empirical_error_deviation_true_margin_band_bound P F hFm hFb n hn t ht),
    (measure_mono ?_).trans
    (FoundationsML.MultiClass.empirical_error_deviation_empirical_margin_band_bound P F hFm hFb n hn t ht)⟩
  · rintro X ⟨j, hj⟩
    exact ⟨j, key (fun δ => (P {x | |F j x| ≤ δ}).toReal) (fun δ => ENNReal.toReal_nonneg)
      (fun δ => ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one))
      _ hj⟩
  · rintro X ⟨j, hj⟩
    refine ⟨j, key (fun δ => (1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0))
      (fun δ => mul_nonneg (by positivity) (sum_nonneg fun i _ => by split_ifs <;> norm_num))
      (fun δ => ?_) _ hj⟩
    calc (1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0)
        ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => by split_ifs <;> norm_num) (by positivity)
      _ = 1 := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; field_simp
