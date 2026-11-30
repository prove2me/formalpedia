-- Prove2me | solution 1 for SYK.GaussianConcentration.herbst_of_cov_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:05:06.122347+00:00
-- url     : https://prove2.me/submissions/1b3825fa-bb35-46d9-992e-1af933c9305c

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Theorems.hex_22.hex_b1.Thm_SYK_GaussianConcentration_integrable_exp_smul_lipschitz
section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
namespace SYK.GaussianConcentration
private lemma quadratic_bound_of_deriv_sub_le {Φ : ℝ → ℝ} {m c : ℝ}
    (hdiff : Differentiable ℝ Φ) (h0 : Φ 0 = 0)
    (hderiv : ∀ s, |deriv Φ s - m| ≤ c * |s|) (t : ℝ) :
    Φ t ≤ m * t + c * t ^ 2 / 2 := by
  let psi : ℝ → ℝ := fun s ↦ Φ s - (m * s + c * s ^ 2 / 2)
  have hpsi_deriv (s : ℝ) : deriv psi s = deriv Φ s - (m + c * s) := by
    have hquad := ((hasDerivAt_id s).const_mul m).add
      (((hasDerivAt_id s).pow 2).const_mul c |>.div_const 2)
    have hsub := (hdiff.differentiableAt.hasDerivAt.sub hquad).deriv
    change deriv (Φ - fun x : ℝ ↦ m * x + c * x ^ 2 / 2) s = _
    have hfun :
        (Φ - fun x : ℝ ↦ m * x + c * x ^ 2 / 2) =
          Φ - ((fun y : ℝ ↦ m * id y) + fun x ↦ c * (id ^ 2) x / 2) := by
      funext x
      change Φ x - (m * x + c * x ^ 2 / 2) =
        Φ x - (m * x + c * x ^ 2 / 2)
      rfl
    rw [hfun, hsub]
    simp only [id_eq, Nat.cast_ofNat, mul_one]
    ring
  by_cases ht : 0 ≤ t
  · have h_antitone : AntitoneOn psi (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      · exact hdiff.continuous.continuousOn.sub (by fun_prop)
      · exact hdiff.differentiableOn.sub (by fun_prop)
      · intro x hx
        rw [hpsi_deriv]
        have hb := (abs_le.mp (hderiv x)).2
        have hxIcc : x ∈ Set.Icc 0 t := interior_subset hx
        rw [abs_of_nonneg hxIcc.1] at hb
        linarith
    have hmono := h_antitone (show 0 ∈ Set.Icc 0 t by exact ⟨le_rfl, ht⟩)
      (show t ∈ Set.Icc 0 t by exact ⟨ht, le_rfl⟩) ht
    simp [psi, h0] at hmono
    linarith
  · have htneg : t < 0 := lt_of_not_ge ht
    have h_mvt := exists_deriv_eq_slope psi htneg
      (hdiff.continuous.continuousOn.sub (by fun_prop))
      (hdiff.differentiableOn.sub (by fun_prop))
    obtain ⟨ξ, hξ, hξeq⟩ := h_mvt
    have hb := (abs_le.mp (hderiv ξ)).1
    rw [abs_of_neg hξ.2] at hb
    have hnonneg : 0 ≤ deriv psi ξ := by
      rw [hpsi_deriv]
      linarith
    rw [hξeq, le_div_iff₀ (by linarith : 0 < 0 - t)] at hnonneg
    simp [psi, h0] at hnonneg
    linarith
private lemma integrableExpSet_lipschitz_eq_univ {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ)
    (hLip : LipschitzWith L.toNNReal F) :
    integrableExpSet F (standardGaussianMeasureOnEuclidean ι) = Set.univ := by
  ext s
  simp only [integrableExpSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact integrable_exp_smul_lipschitz F L hLip s
end SYK.GaussianConcentration
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ)
    (hLip : LipschitzWith L.toNNReal F)
    (hcov : ∀ s : ℝ,
      |(∫ x, F x * Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι)
          - (∫ x, F x ∂standardGaussianMeasureOnEuclidean ι)
            * (∫ x, Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι)|
        ≤ L ^ 2 * |s| * (∫ x, Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι))
    (t : ℝ) :
    mgf (fun x => F x - ∫ y, F y ∂standardGaussianMeasureOnEuclidean ι)
        (standardGaussianMeasureOnEuclidean ι) t ≤
      Real.exp (L ^ 2 * t ^ 2 / 2) := by
  -- Let $\Phi(s) = \log \mathbb{E}[e^{sF}]$.
  set Φ : ℝ → ℝ := fun s => Real.log (∫ x, Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean
    ι)
  -- We need to show that $\Phi(t) \leq mt + L^2 t^2 / 2$.
  have hΦ : Φ t ≤ (∫ x, F x ∂standardGaussianMeasureOnEuclidean ι) * t + L^2 * t^2 / 2 := by
    apply quadratic_bound_of_deriv_sub_le
    · have h_analytic : ∀ s : ℝ, AnalyticAt ℝ Φ s := by
        intro s
        apply ProbabilityTheory.analyticAt_cgf
        rw [integrableExpSet_lipschitz_eq_univ F L hLip]
        simp only [interior_univ, Set.mem_univ]
      exact fun s => (h_analytic s |> AnalyticAt.differentiableAt)
    · simp [Φ]
    · intro s
      have h_deriv : deriv Φ s = (∫ x, F x * Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean
        ι) / (∫ x, Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι) := by
        apply ProbabilityTheory.deriv_cgf
        rw [integrableExpSet_lipschitz_eq_univ F L hLip]
        simp only [interior_univ, Set.mem_univ]
      rw [h_deriv, div_sub']
      · rw [abs_div, abs_of_nonneg (show 0 ≤ ∫ x, Real.exp (s * F x)
          ∂standardGaussianMeasureOnEuclidean ι from MeasureTheory.integral_nonneg fun _ =>
          Real.exp_nonneg _)]
        exact div_le_of_le_mul₀ (MeasureTheory.integral_nonneg fun _ => Real.exp_nonneg _)
          (by positivity) (by simpa only [mul_comm] using hcov s)
      · refine ne_of_gt (?_)
        rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae]
        · simp [Function.support, Real.exp_ne_zero]
        · exact Filter.Eventually.of_forall fun x => Real.exp_nonneg _
        · exact integrable_exp_smul_lipschitz F L hLip s
  convert Real.exp_le_exp.mpr (show Φ t - (∫ x, F x ∂standardGaussianMeasureOnEuclidean ι) * t ≤
    L ^ 2 * t ^ 2 / 2 from by linarith) using 1
  rw [Real.exp_sub, Real.exp_log]
  · simp only [mgf, mul_sub, Real.exp_sub]
    rw [MeasureTheory.integral_div, mul_comm]
  · apply ProbabilityTheory.mgf_pos
    exact integrable_exp_smul_lipschitz F L hLip t
end SYK.GaussianConcentration
