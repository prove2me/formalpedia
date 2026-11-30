-- Prove2me | solution 2 for AvramDividend.Classical.avram_gfinite47_original_cash_physical_mesh_error
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-10T18:31:50.162162+00:00
-- url     : https://prove2.me/submissions/67be48c0-e727-40b9-a544-5e81fde837b1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Probability.Process.Stopping
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_c0.hex_3e.Thm_AvramDividend_Classical_avram_gfinite48_original_fixed_band_cash_error
import Theorems.hex_e9.hex_76.Thm_AvramDividend_Classical_avram_p3_grid4_finite_cap_corner_scalar_defect_tendsto_zero
import Theorems.hex_d1.hex_56.Thm_AvramDividend_Classical_avram_gfinite49_cofinal_positive_error_diagonal
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Topology
noncomputable section

open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hFiniteCap : C ≠ ⊤)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (σ : ℕ → Ω → ℝ≥0)
    (hσstop : ∀ k, IsStoppingTime 𝓕.rightCont
      (fun ω => (σ k ω : WithTop ℝ≥0)))
    (hσle : ∀ k ω, σ k ω ≤ τ ω) :
    ∀ k (ρ : Ω → ℝ≥0)
      (hρstop : IsStoppingTime 𝓕.rightCont
        (fun ω => (ρ ω : WithTop ℝ≥0)))
      (hρle : ∀ ω, ρ ω ≤ σ k ω)
      (δ : ℝ) (hδ : 0 < δ)
      (hFloor : ∀ ω (t : ℝ≥0), 0 < t → t < ρ ω →
        δ ≤ riskProcess X x D t ω)
      (A : Set Ω), MeasurableSet[𝓕.rightCont 0] A →
      ∃ (N : ℕ → ℕ),
        let Δ : ℕ → ℝ≥0 := fun j =>
          (n : ℝ≥0) / ((N j + 1 : ℕ) : ℝ≥0)
        let s : ℕ → ℕ → ℝ≥0 := fun j i => (i : ℝ≥0) * Δ j
        let a : ℝ := δ / 2
        let b : ℕ → ℝ := fun j =>
          C.toReal * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
        let Y : ℕ → ℕ → Ω → ℝ := fun j i ω =>
          x + X.X (s j i) ω - rightLimit D (s j i) ω
        let Z : ℕ → ℕ → Ω → ℝ := fun j i ω =>
          X.X (s j i + Δ j) ω - X.X (s j i) ω - (Δ j : ℝ) * X.c
        let G : ℕ → ℕ → Ω → ℝ := fun j i ω =>
          if s j i < ρ ω then Real.exp (-(q * (s j i : ℝ))) *
            (if Y j i ω ∈ Icc a (b j) then deriv w (Y j i ω)
             else 1) else 0
        let H : ℕ → ℕ → Ω → ℝ := fun j i ω =>
          if s j i < ρ ω then (1 / 2 : ℝ) *
            Real.exp (-(q * (s j i : ℝ))) *
            (if Y j i ω ∈ Icc a (b j)
             then iteratedDeriv 2 w (Y j i ω) else 0) else 0
        let M : ℕ → Ω → ℝ := fun j ω =>
          (Finset.range (N j + 1)).sum (fun i =>
            G j i ω * Z j i ω + H j i ω *
              (Z j i ω ^ 2 - (Δ j : ℝ) * X.σ ^ 2))
        let F : Ω → ℝ := fun ω =>
          if ρ ω = 0 then w x else
            Real.exp (-(q * (ρ ω : ℝ))) *
              w (riskProcess X x D (ρ ω) ω) +
            (∫⁻ z in paymentTimes (ruinTime X x D ω) ∩ Iio (ρ ω : ℝ),
              ENNReal.ofReal (Real.exp (-(q * z)))
              ∂(dividendMeasure D ω)).toReal
        StrictMono N ∧
        ∃ (E : ℕ → Ω → ℝ),
          (∀ j, IntegrableOn (E j) A P) ∧
          Tendsto (fun j => ∫ ω in A, max (E j ω) 0 ∂P)
            atTop (𝓝 (0 : ℝ)) ∧
          (∀ j, ∀ᵐ ω ∂(P.restrict A),
            F ω ≤ w x + M j ω + E j ω) := by
  classical
  intro k ρ hρstop hρle δ hδ hFloor A hA
  let c : ℝ := C.toReal
  let b : ℕ → ℝ := fun j => c * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
  let eps : ℕ → ℝ := fun j => (1 : ℝ) / ((j : ℝ) + 1)
  let theta : ℕ → ℝ := fun j => (w c - w (b j)) - (c - b j)
  let F : Ω → ℝ := fun ω =>
    if ρ ω = 0 then w x else
      Real.exp (-(q * (ρ ω : ℝ))) * w (riskProcess X x D (ρ ω) ω) +
      (∫⁻ z in paymentTimes (ruinTime X x D ω) ∩ Iio (ρ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * z))) ∂(dividendMeasure D ω)).toReal
  let Grid : ℕ → ℕ → Ω → ℝ := fun j m ω =>
    let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
    let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
    let a : ℝ := δ / 2
    let Y : ℕ → Ω → ℝ := fun i ω => x + X.X (s i) ω - rightLimit D (s i) ω
    let Z : ℕ → Ω → ℝ := fun i ω =>
      X.X (s i + Δ) ω - X.X (s i) ω - (Δ : ℝ) * X.c
    let G : ℕ → Ω → ℝ := fun i ω =>
      if s i < ρ ω then Real.exp (-(q * (s i : ℝ))) *
        (if Y i ω ∈ Icc a (b j) then deriv w (Y i ω) else 1) else 0
    let H : ℕ → Ω → ℝ := fun i ω =>
      if s i < ρ ω then (1 / 2 : ℝ) * Real.exp (-(q * (s i : ℝ))) *
        (if Y i ω ∈ Icc a (b j)
         then iteratedDeriv 2 w (Y i ω) else 0) else 0
    (Finset.range (m + 1)).sum (fun i =>
      G i ω * Z i ω + H i ω * (Z i ω ^ 2 - (Δ : ℝ) * X.σ ^ 2))
  have hSmall : Tendsto eps atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hDen : Tendsto (fun j => 1 + eps j) atTop (𝓝 (1 : ℝ)) := by
    convert tendsto_const_nhds.add hSmall using 1 <;> simp [eps]
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
  have hRatio : Tendsto (fun j => (1 : ℝ) / (1 + eps j)) atTop (𝓝 (1 : ℝ)) := by
    convert (hOne.div hDen (by norm_num : (1 : ℝ) ≠ 0)) using 1
      <;> first | rfl | (funext j; rfl) | norm_num
  have hb : Tendsto b atTop (𝓝 c) := by
    convert tendsto_const_nhds.mul hRatio using 1
    · funext j
      dsimp [b, eps]
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · ring
  have hTheta : Tendsto theta atTop (𝓝 (0 : ℝ)) :=
    avram_p3_grid4_finite_cap_corner_scalar_defect_tendsto_zero
      w c (ENNReal.toReal_pos (ne_of_gt hC) hFiniteCap) hw_cont b hb
  refine avram_gfinite49_cofinal_positive_error_diagonal
    P A F (w x) Grid theta eps hTheta hSmall ?_
  intro j K
  simpa [Grid, F, theta, b, c, eps] using
    (avram_gfinite48_original_fixed_band_cash_error
      X hX hBV hν q hq w C hC hFiniteCap hw0 hw_cont hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas
      hτstop σ hσstop hσle k ρ hρstop hρle δ hδ hFloor A hA
      j (eps j) (by dsimp [eps]; positivity) K)
