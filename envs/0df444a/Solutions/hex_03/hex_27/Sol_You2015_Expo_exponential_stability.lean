-- Prove2me | solution 1 for You2015.Expo.exponential_stability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:58:20.836492+00:00
-- url     : https://prove2.me/submissions/6bf424cb-a410-4f75-a184-fc6a29b94258

import Mathlib
import Theorems.hex_46.hex_f8.Thm_You2015_Expo_weighted_moment_bound
import Theorems.hex_df.hex_d6.Thm_You2015_Expo_mean_square_to_almost_sure
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions
import Definitions.hex_d4.hex_83.Def_You2015_Expo_Constants

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

open You2015.Expo

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (hU : C21 U Ut Ux Uxx) (lam₁ lam₂ : ℝ) (h31 : Assumption31 Γ f u g U Ut Ux Uxx lam₁ lam₂)
    (c₁ c₂ : ℝ) (h41 : Assumption41 U c₁ c₂)
    (τ : ℝ≥0) (h35 : Condition35 K₁ K₂ K₃ lam₁ lam₂ τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    (∃! γ : ℝ, 0 < γ ∧
        rateEquationLHS K₁ K₂ K₃ lam₁ c₂ τ γ = lam K₁ K₂ K₃ lam₁ lam₂ τ) ∧
    ∀ γ : ℝ, 0 < γ → rateEquationLHS K₁ K₂ K₃ lam₁ c₂ τ γ = lam K₁ K₂ K₃ lam₁ lam₂ τ →
      (∀ γ' : ℝ, γ' < γ → ∀ᶠ t : ℝ≥0 in atTop,
          ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (Real.exp (-(γ' * t)))) ∧
      (∀ᵐ ω ∂P, ∀ γ' : ℝ, γ' < γ →
          ∀ᶠ t : ℝ≥0 in atTop, ‖x t ω‖ ≤ Real.exp (-(γ' * t / 2))) := by
  have hl1 : 0 < lam₁ := h31.1
  have hc1 : 0 < c₁ := h41.1
  have hc2 : 0 < c₂ := h41.2.1
  have hK3 : 0 < K₃ := h22.1
  have hτ : (0 : ℝ) < τ := by exact_mod_cast h35.1
  have hτK : (τ : ℝ) * K₃ ≤ 1 / 4 := by
    have h := h35.2.2
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hden : 0 < 1 - 6 * (τ : ℝ) ^ 2 * K₃ ^ 2 := by
    have : ((τ : ℝ) * K₃) ^ 2 ≤ 1 / 16 := by
      have h0 : 0 ≤ (τ : ℝ) * K₃ := by positivity
      nlinarith
    nlinarith
  have hth : 0 < theta K₃ lam₁ := by unfold theta; positivity
  have hH : 0 ≤ H1 K₁ K₂ K₃ lam₁ τ + τ * H2 K₁ K₂ K₃ lam₁ τ := by
    unfold H1 H2
    have := hth.le
    positivity
  have hlam : 0 < lam K₁ K₂ K₃ lam₁ lam₂ τ := by
    have h := h35.2.1
    unfold lam theta
    have e : K₃ ^ 2 / lam₁ * (τ : ℝ) * (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2)
        = (τ : ℝ) * K₃ ^ 2 / lam₁ * (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) := by ring
    rw [e]; linarith
  set H := H1 K₁ K₂ K₃ lam₁ τ + τ * H2 K₁ K₂ K₃ lam₁ τ with hHdef
  set L := lam K₁ K₂ K₃ lam₁ lam₂ τ with hLdef
  have hF : ∀ γ, rateEquationLHS K₁ K₂ K₃ lam₁ c₂ τ γ
      = 2 * τ * γ * Real.exp (2 * τ * γ) * H + γ * c₂ := fun γ => rfl
  have hmono : StrictMonoOn (fun γ => rateEquationLHS K₁ K₂ K₃ lam₁ c₂ τ γ) (Set.Ici 0) := by
    intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    simp only [hF]
    have h1 : 2 * τ * a * Real.exp (2 * τ * a) ≤ 2 * τ * b * Real.exp (2 * τ * b) := by
      have he : Real.exp (2 * τ * a) ≤ Real.exp (2 * τ * b) :=
        Real.exp_le_exp.2 (by nlinarith)
      have : 2 * (τ : ℝ) * a ≤ 2 * τ * b := by nlinarith
      exact mul_le_mul this he (Real.exp_pos _).le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hH
    have h3 : a * c₂ < b * c₂ := by nlinarith
    linarith
  have hcont : Continuous (fun γ => rateEquationLHS K₁ K₂ K₃ lam₁ c₂ τ γ) := by
    simp only [hF]; fun_prop
  refine ⟨?_, ?_⟩
  · have hb : 0 ≤ L / c₂ := by positivity
    have hFb : L ≤ rateEquationLHS K₁ K₂ K₃ lam₁ c₂ τ (L / c₂) := by
      rw [hF]
      have : 0 ≤ 2 * τ * (L / c₂) * Real.exp (2 * τ * (L / c₂)) * H := by positivity
      have e : L / c₂ * c₂ = L := by field_simp
      linarith
    have hF0 : rateEquationLHS K₁ K₂ K₃ lam₁ c₂ τ 0 = 0 := by rw [hF]; ring
    obtain ⟨γ, hγI, hγ⟩ := intermediate_value_Icc hb hcont.continuousOn ⟨by rw [hF0]; exact hlam.le, hFb⟩
    have hγ0 : 0 < γ := by
      rcases hγI.1.lt_or_eq with h | h
      · exact h
      · simp only at hγ; rw [← h, hF0] at hγ; linarith
    simp only at hγ
    refine ⟨γ, ⟨hγ0, hγ⟩, ?_⟩
    rintro γ' ⟨hγ'0, hγ'⟩
    exact hmono.injOn (Set.mem_Ici.2 hγ'0.le) (Set.mem_Ici.2 hγ0.le) (hγ'.trans hγ.symm)
  · intro γ hγ hroot
    obtain ⟨C, hC⟩ := weighted_moment_bound Γ hΓ f u g K₁ K₂ K₃ h21 h22 U Ut Ux Uxx hU lam₁ lam₂ h31
      c₁ c₂ h41 τ h35 x₀ r₀ P S x hx γ hγ hroot
    have hsq := hx.2.2.1
    refine ⟨?_, ?_⟩
    · intro γ' hγ'
      have hd : 0 < γ - γ' := by linarith
      have htend : Tendsto (fun t : ℝ≥0 => c₁ * Real.exp ((γ - γ') * t)) atTop atTop := by
        apply Tendsto.const_mul_atTop hc1
        apply Real.tendsto_exp_atTop.comp
        exact (NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop hd
      filter_upwards [htend.eventually_ge_atTop C, eventually_ge_atTop (2 * τ)] with t ht h2t
      have h := hC t h2t
      have hpos : 0 < c₁ * Real.exp (γ * t) := by positivity
      have hkey : ENNReal.ofReal C ≤ ENNReal.ofReal (c₁ * Real.exp (γ * t)) *
          ENNReal.ofReal (Real.exp (-(γ' * t))) := by
        rw [← ENNReal.ofReal_mul hpos.le]
        apply ENNReal.ofReal_le_ofReal
        calc C ≤ c₁ * Real.exp ((γ - γ') * t) := ht
          _ = c₁ * Real.exp (γ * t) * Real.exp (-(γ' * t)) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top).1
        (h.trans hkey)
    · apply mean_square_to_almost_sure Γ hΓ f u g K₁ K₂ K₃ h21 h22 τ h35.1 x₀ r₀ P S x hx γ hγ
      refine ⟨C / c₁, fun t ht => ?_⟩
      have h := hC t ht
      rw [ENNReal.ofReal_mul hc1.le, mul_assoc] at h
      rw [ENNReal.ofReal_div_of_pos hc1, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hc1).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h
