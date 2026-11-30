-- Prove2me | solution 1 for AvramDividend.Classical.avram_gledger21_original_topcap_stopped_positive_residual_vanish
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-20T10:01:21.028464+00:00
-- url     : https://prove2.me/submissions/832049be-a717-4580-a3d4-23d06a54e184
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_7f.hex_1f.Thm_AvramDividend_Classical_avram_agentB_topcap_gaussian_original_spatial_HJB_source_L1
import Theorems.hex_8c.hex_48.Thm_AvramDividend_Classical_avram_gledger37_original_topcap_stopped_cash_source_explicit_mesh_error
import Theorems.hex_0b.hex_0c.Thm_AvramDividend_Classical_avram_gledger39_original_bounded_stop_discount_mesh_error_L1
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The original Gaussian stopped HJB cash is the sum of a proved vanishing
cash-contact mesh error and the isolated spatial Gaussian HJB remainder. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hSigmaNonzero : X.σ ≠ 0) (hNuZero : X.ν = 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hTopCap : C = ⊤) (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0)) (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0) (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) - w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0) (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0))) (ρ : Ω → ℝ≥0)
    (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0))) (hρle : ∀ ω, ρ ω ≤ τ ω) (j : ℕ)
    (hprefix : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t < ρ ω → (1 : ℝ) / ((j : ℝ) + 1) ≤ riskProcess X x D t ω ∧
      riskProcess X x D t ω ≤ x + ((j : ℝ) + 1)) :
    let H : Ω → ℝ := fun ω => if ρ ω = 0 then w x else Real.exp (-(q * (ρ ω : ℝ))) * w (riskProcess X x D (ρ ω) ω) +
        (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iio (ρ ω : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧
      let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
      let M : Ω → ℝ := fun ω =>
        ∑ i ∈ Finset.range m,
          let s : ℝ≥0 := (i : ℝ≥0) * Δ
          if s < ρ ω then
            let y := riskProcess X x D s ω
            let Z := X.X (s + Δ) ω - X.X s ω - (Δ : ℝ) * X.c
            Real.exp (-(q * (s : ℝ))) *
              (deriv w y * Z +
                (iteratedDeriv 2 w y / 2) * (Z ^ 2 - (Δ : ℝ) * X.σ ^ 2))
          else 0
      (∫ ω, max (H ω - w x - M ω) (0 : ℝ) ∂P) ≤ ε := by
  intro H ε hε
  let S : ℕ → Ω → ℝ := fun m ω =>
      let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * Δ) (ρ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      Finset.sum (Finset.range (m + 1)) (fun i =>
        (E (v (i + 1)) - E (v i)) * w (Y (v i)) + E (v (i + 1)) * (w (Z i) - w (Y (v i))))
  let M : ℕ → Ω → ℝ := fun m ω =>
      let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
      ∑ i ∈ Finset.range m, let s : ℝ≥0 := (i : ℝ≥0) * Δ
          if s < ρ ω then let y := riskProcess X x D s ω
            let Z := X.X (s + Δ) ω - X.X s ω - (Δ : ℝ) * X.c
            Real.exp (-(q * (s : ℝ))) * (deriv w y * Z +
                (iteratedDeriv 2 w y / 2) * (Z ^ 2 - (Δ : ℝ) * X.σ ^ 2))
          else 0
  have hρbound (η : Ω) : ρ η ≤ (n : ℝ≥0) := (hρle η).trans (by
    rw [hτeq η]; exact ENNReal.toNNReal_mono (by simp) (min_le_right _ _))
  have hρruin (η : Ω) : (ρ η : ℝ≥0∞) ≤ ruinTime X x D η := by
    calc
      (ρ η : ℝ≥0∞) ≤ (τ η : ℝ≥0∞) := by exact_mod_cast hρle η
      _ = min (ruinTime X x D η) (n : ℝ≥0∞) := by rw [hτeq η]; simp [ENNReal.coe_toNNReal]
      _ ≤ ruinTime X x D η := min_le_left _ _
  obtain ⟨hMainI, hSpace⟩ := avram_agentB_topcap_gaussian_original_spatial_HJB_source_L1
    X hX hBV hSigmaNonzero hNuZero q hq w C hC hTopCap hw0 hw_cont hw_neg
    hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτstop
    ρ hρstop hρle j hprefix
  have hContact := avram_gledger37_original_topcap_stopped_cash_source_explicit_mesh_error
    X hX q hq w C hC hTopCap hw0 hw_cont hw_neg hw_grad x hx hxc D hD hjump
    n hn τ hτeq ρ hρstop hρle j hprefix
  have hCash := avram_gledger39_original_bounded_stop_discount_mesh_error_L1
    X hX x C D hD q hq n hn ρ hρstop hρbound hρruin
  obtain ⟨ks, hks⟩ := hSpace (ε / 2) (by linarith)
  obtain ⟨kc, hkc⟩ := hCash (ε / 2) (by linarith)
  let m : ℕ := max ks kc + 1
  have hms : ks ≤ m := by dsimp [m]; omega
  have hmc : kc ≤ m := by dsimp [m]; omega
  obtain ⟨hSpaceI, hSpaceBound⟩ := hks m hms
  obtain ⟨hCashI, hCashBound⟩ := hkc m hmc
  let B : Ω → ℝ := fun ω =>
    let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
    q * (Δ : ℝ) * (dividendMeasure D ω (Ioo (0 : ℝ) (ρ ω : ℝ))).toReal +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Ioo ((ρ ω - Δ : ℝ≥0) : ℝ) (ρ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal
  have hContactAE : ∀ᵐ ω ∂P, max (H ω - w x - S m ω) (0 : ℝ) ≤ B ω := by
    simpa only [H, S, B] using hContact m
  have hPoint : ∀ᵐ ω ∂P, max (H ω - w x - M m ω) (0 : ℝ) ≤
      B ω + max (S m ω - M m ω) (0 : ℝ) := by
    filter_upwards [hContactAE] with ω h
    have h₁ := le_max_left (H ω - w x - S m ω) (0 : ℝ)
    have h₂ := le_max_right (H ω - w x - S m ω) (0 : ℝ)
    have h₃ := le_max_left (S m ω - M m ω) (0 : ℝ)
    have h₄ := le_max_right (S m ω - M m ω) (0 : ℝ)
    exact max_le (by linarith) (by linarith)
  have hUpperI : Integrable (fun ω => B ω + max (S m ω - M m ω) (0 : ℝ)) P :=
    hCashI.add hSpaceI
  have hIntegral := integral_mono_ae (hMainI m) hUpperI hPoint
  rw [integral_add hCashI hSpaceI] at hIntegral
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  change (∫ ω, max (H ω - w x - M m ω) (0 : ℝ) ∂P) ≤ ε
  linarith
