-- Prove2me | solution 1 for ReputationExit.theorem_2_normal_normal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:29:54.492671+00:00
-- url     : https://prove2.me/submissions/6cf914c5-c125-4bfc-bb8d-70a5c6177b88

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Theorems.hex_a7.hex_20.Thm_ReputationExit_theorem_2_gaussian_prior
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



namespace ReputationExit.T2NNAux

open Filter MeasureTheory Set Topology ProbabilityTheory NNReal

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) := by
  intro η hη
  obtain ⟨τbar, hτbar, ςbar, hpos, hlim, H⟩ :=
    ReputationExit.theorem_2_gaussian_prior cmax hcmax kappa (gaussianPDFReal 0 w) mu cstar hκ
      hcstar (fun τ => gaussianPDFReal mu τ.toNNReal) (fun τ _ => rfl) η hη
  refine ⟨τbar, hτbar, ςbar, hpos, hlim, ?_⟩
  intro τ hτ ς G hς hςb hcz
  have hv : τ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hτ.1
  have hA3 := ReputationExit.assumption_3_normal_normal cmax hcmax kappa mu hmu τ.toNNReal w hv hw ς hς
  have hint := ReputationExit.GVAux.gauss_sq_integrable mu τ.toNNReal hv
  have hvar : G.variance = τ := by
    show ∫ θ, (θ - mu) ^ 2 * gaussianPDFReal mu τ.toNNReal θ = τ
    rw [ReputationExit.GVAux.gauss_var mu τ.toNNReal hv, Real.coe_toNNReal _ hτ.1.le]
  exact H τ hτ ς hA3 hint hvar hς hςb hcz

end ReputationExit.T2NNAux


open Filter MeasureTheory Set Topology ProbabilityTheory NNReal ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) :=
  ReputationExit.T2NNAux.main cmax hcmax kappa mu cstar hκ hcstar hmu w hw
