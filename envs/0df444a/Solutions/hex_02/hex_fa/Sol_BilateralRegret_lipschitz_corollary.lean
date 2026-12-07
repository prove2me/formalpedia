-- Prove2me | solution 1 for BilateralRegret.lipschitz_corollary
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T13:56:43.650664+00:00
-- url     : https://prove2.me/submissions/3d9f4afd-b733-4bc7-b373-70bdf47b84b7

import Mathlib
import Definitions.hex_bc.hex_b1.Def_BilateralRegret_regret

open MeasureTheory Set

namespace BilateralRegretLipschitz

open BilateralRegret

lemma gft_le (p q s b : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    GFT q s b ≤ GFT p s b + (Ioc p q).indicator 1 s + (Ico q p).indicator 1 b := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hb0, hb1⟩ := hb
  simp only [GFT, ind, Set.indicator, Set.mem_Ioc, Set.mem_Ico, Pi.one_apply]
  rcases lt_or_ge p s with h1 | h1 <;> rcases lt_or_ge b p with h2 | h2 <;>
    rcases lt_or_ge q s with h3 | h3 <;> rcases lt_or_ge b q with h4 | h4 <;>
    split_ifs <;> first | linarith | (exfalso; simp_all)

lemma gft_comp_measurable {Ω : Type*} [MeasurableSpace Ω] (S B : Ω → ℝ) (hSm : Measurable S)
    (hBm : Measurable B) (p : ℝ) : Measurable (fun ω => GFT p (S ω) (B ω)) := by
  have : (fun ω => GFT p (S ω) (B ω)) = fun ω =>
      Set.indicator {x : ℝ × ℝ | x.1 ≤ p ∧ p ≤ x.2} (fun x => x.2 - x.1) (S ω, B ω) := by
    funext ω
    simp only [GFT, ind, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp
  rw [this]
  refine (Measurable.indicator (by fun_prop) ?_).comp (hSm.prodMk hBm)
  exact (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_const measurable_snd)

lemma gft_comp_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S B : Ω → ℝ) (hSm : Measurable S) (hBm : Measurable B)
    (hS : ∀ ω, S ω ∈ Icc (0 : ℝ) 1) (hB : ∀ ω, B ω ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    Integrable (fun ω => GFT p (S ω) (B ω)) P := by
  refine Integrable.of_bound (C := 1) (gft_comp_measurable S B hSm hBm p).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  obtain ⟨hs0, hs1⟩ := hS ω
  obtain ⟨hb0, hb1⟩ := hB ω
  simp only [GFT, ind, Real.norm_eq_abs]
  split_ifs with h
  · rw [abs_le]; constructor <;> linarith [h.1, h.2]
  · simp

lemma real_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (hX : Measurable X)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : DensityBoundedBy M (P.map X)) (A : Set ℝ) (hA : MeasurableSet A)
    (c : ℝ) (hc : volume A ≤ ENNReal.ofReal c) (hc0 : 0 ≤ c) :
    P.real (X ⁻¹' A) ≤ M * c := by
  have h1 : P (X ⁻¹' A) ≤ ENNReal.ofReal (M * c) := by
    rw [← Measure.map_apply hX hA, ENNReal.ofReal_mul hM0]
    exact (hM A hA).trans (mul_le_mul_right hc _)
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 hc0) h1

lemma one_side {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S B : Ω → ℝ) (hSm : Measurable S) (hBm : Measurable B)
    (hS : ∀ ω, S ω ∈ Icc (0 : ℝ) 1) (hB : ∀ ω, B ω ∈ Icc (0 : ℝ) 1)
    (M : ℝ) (hM0 : 0 ≤ M) (hMS : DensityBoundedBy M (P.map S))
    (hMB : DensityBoundedBy M (P.map B)) (p q : ℝ) :
    ∫ ω, GFT q (S ω) (B ω) ∂P - ∫ ω, GFT p (S ω) (B ω) ∂P ≤ 2 * M * |p - q| := by
  have hmS : MeasurableSet (S ⁻¹' Ioc p q) := hSm measurableSet_Ioc
  have hmB : MeasurableSet (B ⁻¹' Ico q p) := hBm measurableSet_Ico
  have i1 : Integrable ((S ⁻¹' Ioc p q).indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator hmS
  have i2 : Integrable ((B ⁻¹' Ico q p).indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator hmB
  have i0 := gft_comp_integrable P S B hSm hBm hS hB p
  have hint : ∫ ω, GFT q (S ω) (B ω) ∂P ≤ ∫ ω, GFT p (S ω) (B ω) ∂P
      + P.real (S ⁻¹' Ioc p q) + P.real (B ⁻¹' Ico q p) := by
    calc ∫ ω, GFT q (S ω) (B ω) ∂P
        ≤ ∫ ω, (GFT p (S ω) (B ω) + (S ⁻¹' Ioc p q).indicator 1 ω
            + (B ⁻¹' Ico q p).indicator 1 ω) ∂P := by
          refine integral_mono (gft_comp_integrable P S B hSm hBm hS hB q)
            ((i0.add i1).add i2) fun ω => ?_
          have := gft_le p q (S ω) (B ω) (hS ω) (hB ω)
          simpa [Set.indicator] using this
      _ = _ := by
          rw [integral_add (f := fun ω => GFT p (S ω) (B ω) + (S ⁻¹' Ioc p q).indicator 1 ω)
            (i0.add i1) i2, integral_add i0 i1, integral_indicator_one hmS,
            integral_indicator_one hmB]
  have hvS : volume (Ioc p q) ≤ ENNReal.ofReal |p - q| := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (by rw [abs_sub_comm]; exact le_abs_self _)
  have hvB : volume (Ico q p) ≤ ENNReal.ofReal |p - q| := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have e1 := real_le P S hSm M hM0 hMS _ measurableSet_Ioc _ hvS (abs_nonneg _)
  have e2 := real_le P B hBm M hM0 hMB _ measurableSet_Ico _ hvB (abs_nonneg _)
  linarith

end BilateralRegretLipschitz

open MeasureTheory BilateralRegret BilateralRegretLipschitz in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S B : Ω → ℝ) (hSm : Measurable S) (hBm : Measurable B)
    (hS : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ ω, B ω ∈ Set.Icc (0 : ℝ) 1)
    (M : ℝ) (hMS : DensityBoundedBy M (P.map S)) (hMB : DensityBoundedBy M (P.map B)) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      |∫ ω, GFT p (S ω) (B ω) ∂P - ∫ ω, GFT q (S ω) (B ω) ∂P| ≤ 4 * M * |p - q| := by
  intro p _ q _
  have hM0 : 0 ≤ M := by
    by_contra h
    have h1 := hMS Set.univ MeasurableSet.univ
    rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h), zero_mul,
      Measure.map_apply hSm MeasurableSet.univ, Set.preimage_univ, measure_univ] at h1
    exact one_ne_zero (le_antisymm h1 zero_le)
  have a1 := one_side P S B hSm hBm hS hB M hM0 hMS hMB p q
  have a2 := one_side P S B hSm hBm hS hB M hM0 hMS hMB q p
  rw [abs_sub_comm q p] at a2
  have : 0 ≤ M * |p - q| := mul_nonneg hM0 (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith
