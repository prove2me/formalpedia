-- Prove2me | solution 2 for AvramDividend.Classical.avram_p3_grid4_original_physical_stopped_cell_error_witness
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-06T19:16:47.645198+00:00
-- url     : https://prove2.me/submissions/2f27c4e7-3092-4cd2-a493-b8dce0c9e249
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_50.hex_55.Thm_AvramDividend_Classical_avram_a19_physical_strict_horizon_uniform_grid
import Theorems.hex_00.hex_71.Thm_AvramDividend_Classical_avram_p3_grid4_original_uniform_strict_mesh_cofinal_at_horizon
import Theorems.hex_60.hex_5f.Thm_AvramDividend_Classical_avram_p3_grid4_original_cash_prefix_positive_F_and_fatou
import Theorems.hex_ed.hex_b6.Thm_AvramDividend_Classical_avram_redux9_original_uniform_grid_generator_residual_L1
import Theorems.hex_84.hex_ae.Thm_AvramDividend_Classical_avram_p3_comp8_original_uniform_signed_mean_gap_vanishes
import Theorems.hex_5b.hex_29.Thm_AvramDividend_Classical_avram_p3_grid4_centered_gap_positive_error_aggregation
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

/-- Construct the stopped source by centring the exact cash/terminal payoff. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 < T) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    ∃ (u : ℕ → ℕ → ℝ≥0) (M B Err : ℕ → Ω → ℝ),
      (∀ n, u n 0 = 0 ∧ ((u n (n + 1) : ℝ) = T - δ n)) ∧
      (∀ n i, i < n + 1 → u n i ≤ u n (i + 1)) ∧
      (∀ n ω,
        let Z : ℕ → ℝ := fun i => Function.leftLim
          (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
        B n ω =
          (∑ i ∈ Finset.range (n + 1),
            if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
                0 < Z i ∧ ENNReal.ofReal (Z i) < C then
              Real.exp (-(q * (u n i : ℝ))) *
                (X.generator w (Z i) - q * w (Z i)) *
                ((u n (i + 1) : ℝ) - (u n i : ℝ))
            else 0) +
          (let J : ℝ≥0 → ℝ := fun t =>
            ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
              Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
            else 0
           let R : ℝ≥0 → ℝ := fun t =>
            ((t : ℝ) * X.drift - X.X t ω) - J t
           ∑ i ∈ Finset.range (n + 1),
             (if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
                 0 < Z i ∧ ENNReal.ofReal (Z i) < C then
               Real.exp (-(q * (u n i : ℝ))) * deriv w (Z i)
             else 0) * (R (u n i) - R (u n (i + 1))))) ∧
      (∀ n, Integrable (M n) P ∧
        (∫ ω, M n ω ∂P) = 0 ∧ Integrable (B n) P) ∧
      (∀ n, Integrable (fun ω => max (Err n ω) 0) P) ∧
      Tendsto (fun n => ∫ ω, max (Err n ω) 0 ∂P) atTop (𝓝 0) ∧
      (∀ n, ∀ᵐ ω ∂P,
        (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
          ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
          (if (S : ℝ≥0∞) < ruinTime X x D ω then
            Real.exp (-(q * T)) * w (riskProcess X x D S ω)
          else 0) ≤
        w x + (M n ω + B n ω) + max (Err n ω) 0) := by
  dsimp
  let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
  let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
  obtain ⟨u, hgrid, hmono, huniform⟩ :=
    avram_a19_physical_strict_horizon_uniform_grid T hT
  obtain ⟨B, hBdef, hBI⟩ :=
    avram_redux9_original_uniform_grid_generator_residual_L1
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      T hT u hgrid hmono huniform
  have hδpos : ∀ n, 0 < δ n := by
    intro n
    dsimp [δ]
    positivity
  have hδle : ∀ n, δ n ≤ T := by
    intro n
    dsimp [δ]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2
    nlinarith [mul_nonneg (le_of_lt hT) hn]
  have hδanti : Antitone δ := by
    intro m n hmn
    dsimp [δ]
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    apply (div_le_div_iff₀ hn hm).2
    nlinarith [mul_nonneg (le_of_lt hT) (sub_nonneg.mpr hcast)]
  have hδzero : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
    have hco := (avram_p3_grid4_original_uniform_strict_mesh_cofinal_at_horizon T hT).2
    have hconst : Tendsto (fun _ : ℕ => T) atTop (𝓝 T) :=
      tendsto_const_nhds
    have h := hconst.sub hco
    convert h using 1
    · funext n
      dsimp [δ]
      ring
    · ring
  let F : ℕ → Ω → ℝ := fun n ω =>
    (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
    (if (S : ℝ≥0∞) < ruinTime X x D ω then
      Real.exp (-(q * T)) * w (riskProcess X x D S ω)
     else 0)
  have hFI : ∀ n, Integrable (F n) P := by
    have hF :=
      (avram_p3_grid4_original_cash_prefix_positive_F_and_fatou
        X hBV x C D hD w hw_cont hw_neg q (le_of_lt hq) T hT
        hw_nonneg δ hδpos hδle hδanti hδzero).1
    intro n
    exact (hF n).2.1
  have hgap : Tendsto
      (fun n => max ((∫ ω, F n ω ∂P) - w x -
        (∫ ω, B n ω ∂P)) 0) atTop (𝓝 (0 : ℝ)) := by
    exact avram_p3_comp8_original_uniform_signed_mean_gap_vanishes
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      T hT u hgrid hmono huniform B hBdef hBI
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨M, Err, hMI, hErrI, hErrZero, hBudget⟩ :=
    avram_p3_grid4_centered_gap_positive_error_aggregation
      F B (w x) hFI hBI hgap
  refine ⟨u, M, B, Err, hgrid, hmono, hBdef, ?_, hErrI, hErrZero, ?_⟩
  · intro n
    exact ⟨(hMI n).1, (hMI n).2, hBI n⟩
  · intro n
    filter_upwards [] with ω
    exact hBudget n ω
