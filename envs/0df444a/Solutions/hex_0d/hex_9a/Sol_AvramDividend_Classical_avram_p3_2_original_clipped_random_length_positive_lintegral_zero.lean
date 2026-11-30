-- Prove2me | solution 1 for AvramDividend.Classical.avram_p3_2_original_clipped_random_length_positive_lintegral_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T17:27:13.792741+00:00
-- url     : https://prove2.me/submissions/d11f8827-f4e7-466d-b70b-9b285592ab65

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_3c.hex_2f.Thm_AvramDividend_Classical_avram_p3_2_original_caplinear_intrinsic_uniform_stopping_grids
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- Clipping every cell of a possibly sample-dependent original-X grid at a random clock
preserves nonpositivity of its nonlinear BV correction, for even a sample-dependent
number of cells; no endpoint or extra L1 hypothesis on the raw grid is needed. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w
      {z : ℝ | 0 < z ∧ ENNReal.ofReal z < C})
    (hw_grad : ∀ z : ℝ, 0 < z →
      ENNReal.ofReal z < C → 1 ≤ deriv w z)
    (q : ℝ) (τ : Ω → ℝ≥0) (u : Ω → ℕ → ℝ≥0)
    (hu : ∀ ω, Monotone (u ω))
    (n : Ω → ℕ) :
    let V : ℝ → ℝ := fun z =>
      if C = ⊤ then w z else if z ≤ C.toReal then w z
      else w C.toReal + (z - C.toReal)
    let G : Ω → ℝ := fun ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u ω i) (τ ω)
      let R : ℝ≥0 → ℝ := fun t =>
        ((t : ℝ) * X.drift - X.X t ω) -
          (∑' s : ℝ≥0, if 0 < s ∧ s ≤ t then
            ENNReal.ofReal
              (Function.leftLim (fun z : ℝ≥0 => X.X z ω) s - X.X s ω)
            else 0).toReal
      ∑ i : Fin (n ω),
        Real.exp (-(q * (v i : ℝ))) *
          (V (riskProcess X x D (v i) ω -
            (R (v (i + 1)) - R (v i))) -
           V (riskProcess X x D (v i) ω))
    (∫⁻ ω, ENNReal.ofReal (G ω) ∂P) = 0 := by
  let V : ℝ → ℝ := fun z =>
    if C = ⊤ then w z else if z ≤ C.toReal then w z
    else w C.toReal + (z - C.toReal)
  let G : Ω → ℝ := fun ω =>
    let v : ℕ → ℝ≥0 := fun i => min (u ω i) (τ ω)
    let R : ℝ≥0 → ℝ := fun t =>
      ((t : ℝ) * X.drift - X.X t ω) -
        (∑' s : ℝ≥0, if 0 < s ∧ s ≤ t then
          ENNReal.ofReal
            (Function.leftLim (fun z : ℝ≥0 => X.X z ω) s - X.X s ω)
          else 0).toReal
    ∑ i : Fin (n ω),
      Real.exp (-(q * (v i : ℝ))) *
        (V (riskProcess X x D (v i) ω -
          (R (v (i + 1)) - R (v i))) -
         V (riskProcess X x D (v i) ω))
  have h := avram_p3_2_original_caplinear_intrinsic_uniform_stopping_grids
    X hBV x D w C hC hw_cont hw0 hw_neg hw_smooth hw_grad q
  dsimp only at h ⊢
  have hNonpos : ∀ᵐ ω ∂P, G ω ≤ 0 := by
    filter_upwards [h] with ω hω
    have hv : Monotone (fun i : ℕ => min (u ω i) (τ ω)) := by
      intro i j hij
      exact le_min ((min_le_left _ _).trans (hu ω hij)) (min_le_right _ _)
    exact hω.2 τ (fun i : ℕ => min (u ω i) (τ ω)) hv
      (n ω) (min_le_right _ _)
  have hZero : (fun ω => ENNReal.ofReal (G ω)) =ᵐ[P]
      (fun _ : Ω => (0 : ℝ≥0∞)) := by
    filter_upwards [hNonpos] with ω hω
    exact ENNReal.ofReal_eq_zero.mpr hω
  calc
    (∫⁻ ω, ENNReal.ofReal (G ω) ∂P) =
        ∫⁻ _ω : Ω, (0 : ℝ≥0∞) ∂P := lintegral_congr_ae hZero
    _ = 0 := by simp
