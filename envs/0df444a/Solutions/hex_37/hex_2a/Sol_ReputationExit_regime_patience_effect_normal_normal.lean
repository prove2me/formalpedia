-- Prove2me | solution 1 for ReputationExit.regime_patience_effect_normal_normal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:58:10.265997+00:00
-- url     : https://prove2.me/submissions/47091c79-8712-484e-83d2-5b08264540ce

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Theorems.hex_99.hex_23.Thm_ReputationExit_regime_patience_effect
import Theorems.hex_7e.hex_3f.Thm_ReputationExit_regime_patience_extremal_actions_exist
import Theorems.hex_f3.hex_a7.Thm_ReputationExit_gaussian_prior_regular
import Theorems.hex_28.hex_33.Thm_ReputationExit_assumption_3_normal_normal

set_option autoImplicit false



namespace ReputationExit.GVAux

open MeasureTheory ProbabilityTheory NNReal Real

lemma gauss_sq_integrable (mu : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Integrable (fun θ => (θ - mu) ^ 2 * gaussianPDFReal mu v θ) := by
  have hv' : (0 : ℝ) < v := by positivity
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (2 * v)) (by positivity)
    (s := 2) (by norm_num)).comp_sub_right mu
  have h2 := h.const_mul (√(2 * π * v))⁻¹
  refine h2.congr (Filter.Eventually.of_forall fun θ => ?_)
  simp only [gaussianPDFReal]
  rw [show ((θ - mu) ^ (2 : ℝ)) = (θ - mu) ^ 2 by norm_cast]
  have : -(1 / (2 * (v : ℝ))) * (θ - mu) ^ 2 = -(θ - mu) ^ 2 / (2 * v) := by field_simp
  rw [this]; ring

lemma gauss_var (mu : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    ∫ θ, (θ - mu) ^ 2 * gaussianPDFReal mu v θ = v := by
  have h1 := integral_gaussianReal_eq_integral_smul (μ := mu) hv (f := fun θ => (θ - mu) ^ 2)
  have h2 : Var[id; gaussianReal mu v] = ∫ θ, (θ - mu) ^ 2 ∂gaussianReal mu v := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp [integral_id_gaussianReal]
  rw [variance_id_gaussianReal] at h2
  rw [h2, h1]
  congr 1; funext θ; rw [smul_eq_mul, mul_comm]

end ReputationExit.GVAux



namespace ReputationExit.RPNAux

open ReputationExit MeasureTheory Set Filter Topology ProbabilityTheory NNReal

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), kappa c ≤ 1)
    (hκc : ContinuousOn kappa (Set.Icc clo chi)) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt,
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)) ∧
        IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ))) ∧
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
        StrongSetLE ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁)
          ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) ∧
        sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) ∧
        sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) := by
  intro G
  obtain ⟨hL, hD⟩ := gaussian_prior_regular mu v hv
  have hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ) :=
    ReputationExit.GVAux.gauss_sq_integrable mu v hv
  obtain ⟨ς1, h1, H1⟩ :=
    regime_patience_effect G hL (fun θ _ => hD θ) hvar clo chi hclo hchi hκ
  obtain ⟨ς2, h2, H2⟩ :=
    regime_patience_extremal_actions_exist G hL (fun θ _ => hD θ) hvar clo chi hclo hchi hκ hκc
  refine ⟨min ς1 ς2, lt_min h1 h2, fun ς hς => ?_⟩
  have hA : G.Assumption3 ς :=
    assumption_3_normal_normal cmax hcmax kappa mu hmu v w hv hw ς hς.1
  have hς1 : ς ∈ Set.Ioo (0 : ℝ) ς1 := ⟨hς.1, lt_of_lt_of_le hς.2 (min_le_left _ _)⟩
  have hς2 : ς ∈ Set.Ioo (0 : ℝ) ς2 := ⟨hς.1, lt_of_lt_of_le hς.2 (min_le_right _ _)⟩
  obtain ⟨Hex, Hmono⟩ := H2 ς hς2 hA
  refine ⟨Hex, fun δ₁ hδ₁ δ₂ hδ₂ hle => ⟨H1 ς hς1 hA δ₁ hδ₁ δ₂ hδ₂ hle, Hmono δ₁ hδ₁ δ₂ hδ₂ hle⟩⟩

end ReputationExit.RPNAux


open MeasureTheory Set Filter Topology ProbabilityTheory NNReal ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), kappa c ≤ 1)
    (hκc : ContinuousOn kappa (Set.Icc clo chi)) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt,
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)) ∧
        IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ))) ∧
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
        StrongSetLE ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁)
          ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) ∧
        sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) ∧
        sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) :=
  ReputationExit.RPNAux.main cmax hcmax kappa mu hmu v w hv hw clo chi hclo hchi hκ hκc
