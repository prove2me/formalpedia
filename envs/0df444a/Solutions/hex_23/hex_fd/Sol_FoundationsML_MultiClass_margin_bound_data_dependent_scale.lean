-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_bound_data_dependent_scale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:29:21.923429+00:00
-- url     : https://prove2.me/submissions/4a0de8d2-9f2f-4347-a9ba-e09e66815065

import Mathlib
import Theorems.hex_25.hex_af.Thm_FoundationsML_MultiClass_margin_cost_family_rademacher_bound
import Theorems.hex_39.hex_d2.Thm_FoundationsML_MultiClass_margin_cost_family_gaussian_bound
import Theorems.hex_40.hex_4f.Thm_FoundationsML_MultiClass_margin_cost_dyadic_scale_comparison

open MeasureTheory ProbabilityTheory Finset

namespace KPT2FAux

lemma step {n : ℕ} (hn : 0 < n) (φ : ℝ → ℝ) (hφa : Antitone φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x ≤ 0, 1 ≤ φ x) (L κ C : ℝ) (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (f : Fin n → ℝ) (p s : ℝ)
    (h : p > (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (f i / δ) + 2 * κ * L / δ * C +
        Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + s) :
    p > (⨅ k : ℕ, ((1 / (n : ℝ)) * ∑ i, min (φ (f i / (2⁻¹ : ℝ) ^ (k + 1))) 1 +
        κ * (L * 2 ^ (k + 1)) * C + Real.sqrt (Real.log (k + 1) / n))) + s := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hbddδ : BddBelow (Set.range fun δ : Set.Ioc (0 : ℝ) 1 =>
      (1 / (n : ℝ)) * ∑ i, φ (f i / δ) + 2 * κ * L / δ * C +
        Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨δ, rfl⟩
    have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, φ (f i / δ) :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => hφ0 _)
    have h2 : 0 ≤ 2 * κ * L / δ * C :=
      mul_nonneg (div_nonneg (by positivity) δ.2.1.le) hC
    have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / δ)) / n)
    linarith
  obtain ⟨δ, hδ⟩ := exists_lt_of_ciInf_lt (show _ < p - s by linarith)
  have hδ0 : 0 < (δ : ℝ) := δ.2.1
  have hδ1 : (δ : ℝ) ≤ 1 := δ.2.2
  let ψ : ℝ → ℝ := fun x => min (φ x) 1
  have hψa : Antitone ψ := fun a b hab => min_le_min (hφa hab) le_rfl
  have hψ1 : ∀ x ≤ 0, ψ x = 1 := fun x hx => min_eq_right (hφ1 x hx)
  obtain ⟨k, hk1, -, -, h2⟩ := FoundationsML.MultiClass.margin_cost_dyadic_scale_comparison hn L
    (κ / 4 * C) hL (by positivity) ψ hψa hψ1 f δ hδ0 hδ1
  rw [show 4 * (L * 2 ^ k) * (κ / 4 * C) = κ * (L * 2 ^ k) * C by ring,
    show 8 * L / (δ : ℝ) * (κ / 4 * C) = 2 * κ * L / δ * C by ring] at h2
  have hψφ : (1 / (n : ℝ)) * ∑ i, ψ (f i / δ) ≤ (1 / (n : ℝ)) * ∑ i, φ (f i / δ) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => min_le_left _ _) (by positivity)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbddk : BddBelow (Set.range fun k : ℕ =>
      (1 / (n : ℝ)) * ∑ i, min (φ (f i / (2⁻¹ : ℝ) ^ (k + 1))) 1 +
        κ * (L * 2 ^ (k + 1)) * C + Real.sqrt (Real.log (k + 1) / n)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨k, rfl⟩
    have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, min (φ (f i / (2⁻¹ : ℝ) ^ (k + 1))) 1 :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => le_min (hφ0 _) zero_le_one)
    have h2 : 0 ≤ κ * (L * 2 ^ (k + 1)) * C := by positivity
    have h3 := Real.sqrt_nonneg (Real.log (k + 1) / n)
    linarith
  have hle := ciInf_le hbddk k'
  simp only [ψ] at h2 hψφ
  push_cast at h2
  linarith

end KPT2FAux

open KPT2FAux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφa : Antitone φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hind : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ x)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    let Gn : ℝ := ∫ X, (∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (F j (X i) / δ) + 8 * L / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) ∧
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (F j (X i) / δ) +
          2 * Real.sqrt (2 * Real.pi) * L / δ * Gn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + (t + 2) / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by
  intro Rn Gn
  have hφ0 : ∀ x, 0 ≤ φ x := fun x =>
    (Set.indicator_nonneg (fun _ _ => zero_le_one) x).trans (hind x)
  have hφ1 : ∀ x ≤ 0, 1 ≤ φ x := fun x hx => by
    have := hind x; rwa [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx)] at this
  have hc : ∀ k : ℕ, (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := fun k => by positivity
  have hlip' : ∀ (k : ℕ) (x y : ℝ), |min (φ (x / (2⁻¹ : ℝ) ^ (k + 1))) 1 -
      min (φ (y / (2⁻¹ : ℝ) ^ (k + 1))) 1| ≤ L * 2 ^ (k + 1) * |x - y| := by
    intro k x y
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    refine max_le ((hlip _ _).trans (le_of_eq ?_)) (by positivity)
    rw [inv_pow, div_inv_eq_mul, div_inv_eq_mul, ← sub_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))]; ring
  have hind' : ∀ (k : ℕ) (x : ℝ), Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤
      min (φ (x / (2⁻¹ : ℝ) ^ (k + 1))) 1 := by
    intro k x
    by_cases hx : x ≤ 0
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx),
        min_eq_right (hφ1 _ (div_nonpos_of_nonpos_of_nonneg hx (hc k).le))]
      simp
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from hx)]
      exact le_min (hφ0 _) zero_le_one
  have hL' : ∀ k : ℕ, 0 ≤ L * 2 ^ (k + 1) := fun k => by positivity
  have hRn0 : 0 ≤ Rn := integral_nonneg fun X => mul_nonneg (by positivity)
    (sum_nonneg fun σ _ => Real.iSup_nonneg fun j => abs_nonneg _)
  have hGn0 : 0 ≤ Gn := integral_nonneg fun X => integral_nonneg fun g =>
    Real.iSup_nonneg fun j => abs_nonneg _
  constructor
  · have h1 := FoundationsML.MultiClass.margin_cost_family_rademacher_bound P F hFm hFb
      (fun k x => min (φ (x / (2⁻¹ : ℝ) ^ (k + 1))) 1) (fun k => L * 2 ^ (k + 1)) hL' hlip' hind'
      n hn t ht
    refine (measure_mono ?_).trans h1
    rintro X ⟨j, hj⟩
    refine ⟨j, ?_⟩
    simp_rw [show ∀ x : ℝ, 8 * L / x * Rn = 2 * 4 * L / x * Rn from fun x => by ring] at hj
    exact step hn φ hφa hφ0 hφ1 L 4 Rn hL (by norm_num) hRn0 (fun i => F j (X i)) _ _ hj
  · have h1 := FoundationsML.MultiClass.margin_cost_family_gaussian_bound P F hFm hFb
      (fun k x => min (φ (x / (2⁻¹ : ℝ) ^ (k + 1))) 1) (fun k => L * 2 ^ (k + 1)) hL' hlip' hind'
      n hn t ht
    refine (measure_mono ?_).trans h1
    rintro X ⟨j, hj⟩
    exact ⟨j, step hn φ hφa hφ0 hφ1 L _ Gn hL (Real.sqrt_nonneg _) hGn0 (fun i => F j (X i)) _ _ hj⟩
