-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.step_2_square_integrability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:53:47.937451+00:00
-- url     : https://prove2.me/submissions/b41760fc-1108-4e39-9942-18310d57e10e

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Theorems.hex_47.hex_a2.Thm_SmoothAmbEq_Gaussian_step_2_growth_bounds
import Theorems.hex_a1.hex_e4.Thm_SmoothAmbEq_Gaussian_step_2_moment_bound

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open SmoothAmbEq.Gaussian

namespace S2Sq

lemma sq_bound {G p C₁ C₂ k e y B Z : ℝ} (ρ : ℝ) (hρ : ρ = 0 ∨ ρ = 2)
    (hG : |G| ≤ C₁ * Real.exp (-k * e * y + C₂ * B ^ 2 + Z))
    (hp : ρ = 0 → p = 1) :
    |G * p| ^ 2 ≤ C₁ ^ 2 * Real.exp (2 * Z) *
      (Real.exp (-2 * k * e * y + 2 * C₂ * B ^ 2) * |p| ^ ρ) := by
  have h0 : 0 ≤ |G| := abs_nonneg G
  have h1 : |G| ^ 2 ≤ (C₁ * Real.exp (-k * e * y + C₂ * B ^ 2 + Z)) ^ 2 := pow_le_pow_left₀ h0 hG 2
  have h2 : (C₁ * Real.exp (-k * e * y + C₂ * B ^ 2 + Z)) ^ 2
      = C₁ ^ 2 * Real.exp (2 * Z) * Real.exp (-2 * k * e * y + 2 * C₂ * B ^ 2) := by
    have e1 : Real.exp (-k * e * y + C₂ * B ^ 2 + Z) ^ 2
        = Real.exp (2 * Z) * Real.exp (-2 * k * e * y + 2 * C₂ * B ^ 2) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, e1]; ring
  rcases hρ with h | h
  · subst h; rw [hp rfl]; simp only [mul_one, abs_one, Real.rpow_zero]
    rw [← h2]; simpa [abs_mul] using h1
  · subst h
    have e3 : |p| ^ (2 : ℝ) = |p| ^ 2 := by rw [← Real.rpow_natCast]; norm_num
    rw [e3, abs_mul, mul_pow]
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg |p|)
    rw [h2] at this
    linarith [this, show C₁ ^ 2 * Real.exp (2 * Z) * Real.exp (-2 * k * e * y + 2 * C₂ * B ^ 2) * |p| ^ 2
      = C₁ ^ 2 * Real.exp (2 * Z) * (Real.exp (-2 * k * e * y + 2 * C₂ * B ^ 2) * |p| ^ 2) by ring]

theorem step2_sq (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (π : Strategy)
    (hπ : AdmissibleII M P W π) {t : ℝ} (ht : t ∈ Ico 0 M.T) (x β ε : ℝ) (hε : 0 < ε) :
    ∃ tt ∈ Ioo t M.T, ∃ C > (0 : ℝ), ∀ z : ℝ, ∀ X : ℝ → Ω → ℝ,
      IsInsideWealth M P W π z t x β X → ∀ s ∈ Icc t tt,
        (∫⁻ ω, ENNReal.ofReal (|deriv (fun y => gz M c z s y (betaZ M W z t β s ω)) (X s ω)
            * π s (X s ω) (betaZ M W z t β s ω)| ^ 2) ∂P)
          ≤ ENNReal.ofReal (C * Real.exp (ε * z ^ 2)) ∧
        (∫⁻ ω, ENNReal.ofReal (|deriv (fun b => gz M c z s (X s ω) b) (betaZ M W z t β s ω)
            * M.ζ s| ^ 2) ∂P)
          ≤ ENNReal.ofReal (C * Real.exp (ε * z ^ 2)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hg⟩ := step_2_growth_bounds M a ha hα c hc (ε / 3) (by positivity)
  obtain ⟨tt, htt, D₂, hD₂, hm2⟩ := step_2_moment_bound M P W hW π hπ ht x β (ε / 3) (2 * C₂) 2
    (by positivity) (by positivity) (by norm_num)
  obtain ⟨tt', htt', D₀, hD₀, hm0⟩ := step_2_moment_bound M P W hW π hπ ht x β (ε / 3) (2 * C₂) 0
    (by positivity) (by positivity) le_rfl
  refine ⟨min tt tt', ⟨lt_min htt.1 htt'.1, (min_le_left _ _).trans_lt htt.2⟩,
    C₁ ^ 2 * (D₂ + D₀), by positivity, ?_⟩
  intro z X hX s hs
  have hs0 : s ∈ Icc 0 M.T := ⟨ht.1.trans hs.1, (hs.2.trans (min_le_left _ _)).trans htt.2.le⟩
  have hsA : s ∈ Icc t tt := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hsB : s ∈ Icc t tt' := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have hK : ENNReal.ofReal (C₁ ^ 2 * Real.exp (2 * (ε / 3 * z ^ 2))) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin : ∀ D : ℝ, 0 ≤ D → D ≤ D₂ + D₀ →
      ENNReal.ofReal (C₁ ^ 2 * Real.exp (2 * (ε / 3 * z ^ 2))) *
        ENNReal.ofReal (D * Real.exp (ε / 3 * z ^ 2))
        ≤ ENNReal.ofReal (C₁ ^ 2 * (D₂ + D₀) * Real.exp (ε * z ^ 2)) := by
    intro D hD0 hD
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have e : C₁ ^ 2 * Real.exp (2 * (ε / 3 * z ^ 2)) * (D * Real.exp (ε / 3 * z ^ 2))
        = C₁ ^ 2 * D * Real.exp (ε * z ^ 2) := by
      rw [show C₁ ^ 2 * Real.exp (2 * (ε / 3 * z ^ 2)) * (D * Real.exp (ε / 3 * z ^ 2))
          = C₁ ^ 2 * D * (Real.exp (2 * (ε / 3 * z ^ 2)) * Real.exp (ε / 3 * z ^ 2)) by ring,
        ← Real.exp_add]
      ring_nf
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)
  constructor
  · calc (∫⁻ ω, ENNReal.ofReal (|deriv (fun y => gz M c z s y (betaZ M W z t β s ω)) (X s ω)
            * π s (X s ω) (betaZ M W z t β s ω)| ^ 2) ∂P)
        ≤ ∫⁻ ω, ENNReal.ofReal (C₁ ^ 2 * Real.exp (2 * (ε / 3 * z ^ 2))) *
            ENNReal.ofReal (Real.exp (-2 * M.k * Real.exp (M.r * (M.T - s)) * X s ω
              + 2 * C₂ * betaZ M W z t β s ω ^ 2) * |π s (X s ω) (betaZ M W z t β s ω)| ^ (2 : ℝ))
              ∂P := by
          apply lintegral_mono; intro ω
          dsimp only
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          exact sq_bound (C₂ := C₂) (2 : ℝ) (Or.inr rfl)
            (hg z s hs0 (X s ω) (betaZ M W z t β s ω)).2.1 (fun h => by norm_num at h)
      _ = ENNReal.ofReal (C₁ ^ 2 * Real.exp (2 * (ε / 3 * z ^ 2))) *
            ∫⁻ ω, ENNReal.ofReal (Real.exp (-2 * M.k * Real.exp (M.r * (M.T - s)) * X s ω
              + 2 * C₂ * betaZ M W z t β s ω ^ 2) * |π s (X s ω) (betaZ M W z t β s ω)| ^ (2 : ℝ))
              ∂P := lintegral_const_mul' _ _ hK
      _ ≤ ENNReal.ofReal (C₁ ^ 2 * Real.exp (2 * (ε / 3 * z ^ 2))) *
            ENNReal.ofReal (D₂ * Real.exp (ε / 3 * z ^ 2)) := by
          gcongr; exact hm2 z X hX s hsA
      _ ≤ _ := by
          rw [mul_assoc]
          exact (hfin D₂ hD₂.le (by linarith)).trans_eq (by ring_nf)
  · calc (∫⁻ ω, ENNReal.ofReal (|deriv (fun b => gz M c z s (X s ω) b) (betaZ M W z t β s ω)
            * M.ζ s| ^ 2) ∂P)
        ≤ ∫⁻ ω, ENNReal.ofReal (C₁ ^ 2 * Real.exp (2 * (ε / 3 * z ^ 2))) *
            ENNReal.ofReal (Real.exp (-2 * M.k * Real.exp (M.r * (M.T - s)) * X s ω
              + 2 * C₂ * betaZ M W z t β s ω ^ 2) * |π s (X s ω) (betaZ M W z t β s ω)| ^ (0 : ℝ))
              ∂P := by
          apply lintegral_mono; intro ω
          dsimp only
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h := sq_bound (C₂ := C₂) (p := 1) (0 : ℝ) (Or.inl rfl)
            (hg z s hs0 (X s ω) (betaZ M W z t β s ω)).2.2 (fun _ => rfl)
          simp only [mul_one, abs_one, Real.rpow_zero] at h ⊢
          exact h
      _ = ENNReal.ofReal (C₁ ^ 2 * Real.exp (2 * (ε / 3 * z ^ 2))) *
            ∫⁻ ω, ENNReal.ofReal (Real.exp (-2 * M.k * Real.exp (M.r * (M.T - s)) * X s ω
              + 2 * C₂ * betaZ M W z t β s ω ^ 2) * |π s (X s ω) (betaZ M W z t β s ω)| ^ (0 : ℝ))
              ∂P := lintegral_const_mul' _ _ hK
      _ ≤ ENNReal.ofReal (C₁ ^ 2 * Real.exp (2 * (ε / 3 * z ^ 2))) *
            ENNReal.ofReal (D₀ * Real.exp (ε / 3 * z ^ 2)) := by
          gcongr; exact hm0 z X hX s hsB
      _ ≤ _ := by
          rw [mul_assoc]
          exact (hfin D₀ hD₀.le (by linarith)).trans_eq (by ring_nf)

end S2Sq

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (π : Strategy)
    (hπ : AdmissibleII M P W π) {t : ℝ} (ht : t ∈ Ico 0 M.T) (x β ε : ℝ) (hε : 0 < ε) :
    ∃ tt ∈ Ioo t M.T, ∃ C > (0 : ℝ), ∀ z : ℝ, ∀ X : ℝ → Ω → ℝ,
      IsInsideWealth M P W π z t x β X → ∀ s ∈ Icc t tt,
        (∫⁻ ω, ENNReal.ofReal (|deriv (fun y => gz M c z s y (betaZ M W z t β s ω)) (X s ω)
            * π s (X s ω) (betaZ M W z t β s ω)| ^ 2) ∂P)
          ≤ ENNReal.ofReal (C * Real.exp (ε * z ^ 2)) ∧
        (∫⁻ ω, ENNReal.ofReal (|deriv (fun b => gz M c z s (X s ω) b) (betaZ M W z t β s ω)
            * M.ζ s| ^ 2) ∂P)
          ≤ ENNReal.ofReal (C * Real.exp (ε * z ^ 2)) :=
  S2Sq.step2_sq M a ha hα c hc P W hW π hπ ht x β ε hε
