-- Prove2me | solution 1 for ReputationExit.assumption_3_normal_normal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:20:42.726951+00:00
-- url     : https://prove2.me/submissions/62bc8c6f-3618-46a1-9216-76fada20c872

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real

set_option autoImplicit false



namespace ReputationExit.NNAux

open MeasureTheory Set Real

noncomputable section

/-- Unnormalized Gaussian kernel with variance `s` and mean `m`. -/
def E (s m t : ℝ) : ℝ := Real.exp (-(t - m) ^ 2 / (2 * s))

lemma E_pos (s m t : ℝ) : 0 < E s m t := Real.exp_pos _

lemma E_integrable {s : ℝ} (hs : 0 < s) (m : ℝ) : Integrable (E s m) := by
  have h := (integrable_exp_neg_mul_sq (b := 1 / (2 * s)) (by positivity)).comp_sub_right m
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [E]; congr 1; field_simp

lemma E_integral {s : ℝ} (hs : 0 < s) (m : ℝ) : ∫ t, E s m t = √(2 * π * s) := by
  have h1 : ∫ t, E s m t = ∫ t, Real.exp (-(1 / (2 * s)) * t ^ 2) := by
    rw [← integral_sub_right_eq_self (fun t => Real.exp (-(1 / (2 * s)) * t ^ 2)) m]
    congr 1; funext t; simp only [E]; congr 1; field_simp
  rw [h1, integral_gaussian]
  congr 1; field_simp

lemma E_shift (s m u : ℝ) :
    ∫ t in Iic u, E s m t = ∫ t in Iic (u - m), E s 0 t := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  rw [← integral_sub_right_eq_self ((Iic (u - m)).indicator (E s 0)) m]
  congr 1; funext t
  by_cases h : t ≤ u
  · have h' : t - m ≤ u - m := by linarith
    simp [indicator_of_mem (show t ∈ Iic u from h), indicator_of_mem (show t - m ∈ Iic (u - m) from h'), E]
  · have h' : ¬ t - m ≤ u - m := by intro h''; exact h (by linarith)
    rw [indicator_of_notMem (show t ∉ Iic u from h),
      indicator_of_notMem (show t - m ∉ Iic (u - m) from h')]

lemma E_cdf_antitone {s : ℝ} (hs : 0 < s) (u : ℝ) :
    Antitone (fun m => ∫ t in Iic u, E s m t) := by
  intro m1 m2 h12
  simp only
  rw [E_shift s m2 u, E_shift s m1 u]
  refine setIntegral_mono_set (E_integrable hs 0).integrableOn
    (Filter.Eventually.of_forall fun t => (E_pos s 0 t).le) ?_
  refine Filter.Eventually.of_forall (fun t ht => ?_)
  have ht' : t ≤ u - m2 := ht
  show t ≤ u - m1
  linarith

lemma E_differentiable (s m : ℝ) : Differentiable ℝ (E s m) := by
  unfold E; fun_prop

/-- Completing the square: the product of two Gaussian kernels. -/
lemma sq_id (μ x θ V W : ℝ) (hV : 0 < V) (hW : 0 < W) :
    (θ - μ) ^ 2 / V + (x - θ) ^ 2 / W =
      (θ - (W * μ + V * x) / (V + W)) ^ 2 / (V * W / (V + W)) + (x - μ) ^ 2 / (V + W) := by
  have h : 0 < V + W := by linarith
  field_simp
  ring

lemma E_mul (μ x θ V W : ℝ) (hV : 0 < V) (hW : 0 < W) :
    E V μ θ * E W x θ =
      E (V + W) μ x * E (V * W / (V + W)) ((W * μ + V * x) / (V + W)) θ := by
  simp only [E]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have := sq_id μ x θ V W hV hW
  have h : 0 < V + W := by linarith
  have e1 : (x - θ) ^ 2 = (θ - x) ^ 2 := by ring
  have e2 : (x - μ) ^ 2 = (μ - x) ^ 2 := by ring
  rw [e1, e2] at this
  have hs : 0 < V * W / (V + W) := by positivity
  field_simp at this ⊢
  linear_combination this

end

end ReputationExit.NNAux



namespace ReputationExit.NNAux

open MeasureTheory Set Real NNReal ProbabilityTheory

noncomputable section

lemma gpdf_eq (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    gaussianPDFReal μ v t = (√(2 * π * v))⁻¹ * E v μ t := rfl

lemma gpdf_bdd (μ : ℝ) (v : ℝ≥0) : BddAbove (Set.range (gaussianPDFReal μ v)) := by
  refine ⟨(√(2 * π * v))⁻¹, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [gpdf_eq]
  have h1 : E v μ t ≤ 1 := by
    unfold E; rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (t - μ)]) (by positivity)
  have h2 : 0 ≤ (√(2 * π * v))⁻¹ := by positivity
  nlinarith

lemma gpdf_cont (μ : ℝ) (v : ℝ≥0) : Continuous (gaussianPDFReal μ v) := by
  rw [gaussianPDFReal_def]; fun_prop

variable (G : RegimeGame) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0) (ς : ℝ) (hς : 0 < ς)
  (hp : G.p = gaussianPDFReal G.mu v) (hq : G.q = gaussianPDFReal 0 w)

include hv hw hς hp hq

lemma pw_eq (x θ : ℝ) :
    G.postWeight ς x θ =
      ((√(2 * π * v))⁻¹ * (√(2 * π * w))⁻¹ * E (v + w * ς ^ 2) G.mu x) *
        E (v * (w * ς ^ 2) / (v + w * ς ^ 2))
          ((w * ς ^ 2 * G.mu + v * x) / (v + w * ς ^ 2)) θ := by
  have hV : (0 : ℝ) < v := by positivity
  have hW : (0 : ℝ) < w * ς ^ 2 := by positivity
  have hq' : G.q ((x - θ) / ς) = (√(2 * π * w))⁻¹ * E (w * ς ^ 2) x θ := by
    rw [hq, gpdf_eq]; congr 1; unfold E; congr 1; field_simp; ring
  rw [RegimeGame.postWeight, hq', hp, gpdf_eq]
  have := E_mul G.mu x θ v (w * ς ^ 2) hV hW
  calc (√(2 * π * v))⁻¹ * E v G.mu θ * ((√(2 * π * w))⁻¹ * E (w * ς ^ 2) x θ)
      = (√(2 * π * v))⁻¹ * (√(2 * π * w))⁻¹ * (E v G.mu θ * E (w * ς ^ 2) x θ) := by ring
    _ = _ := by rw [this]; ring

lemma pd_eq (x θ : ℝ) :
    G.postDensity ς x θ =
      E (v * (w * ς ^ 2) / (v + w * ς ^ 2))
          ((w * ς ^ 2 * G.mu + v * x) / (v + w * ς ^ 2)) θ /
        √(2 * π * (v * (w * ς ^ 2) / (v + w * ς ^ 2))) := by
  have hV : (0 : ℝ) < v := by positivity
  have hW : (0 : ℝ) < w * ς ^ 2 := by positivity
  have hs : (0 : ℝ) < v * (w * ς ^ 2) / (v + w * ς ^ 2) := by positivity
  unfold RegimeGame.postDensity
  simp_rw [pw_eq G v w hv hw ς hς hp hq]
  rw [integral_const_mul, E_integral hs]
  have hK : 0 < (√(2 * π * v))⁻¹ * (√(2 * π * w))⁻¹ * E (v + w * ς ^ 2) G.mu x := by
    have := E_pos (v + w * ς ^ 2) G.mu x
    positivity
  have hS : 0 < √(2 * π * (v * (w * ς ^ 2) / (v + w * ς ^ 2))) := by positivity
  have hE := (E_pos (v + w * ς ^ 2) G.mu x).ne'
  field_simp

lemma sd_eq (x x' : ℝ) :
    G.secondDensity ς x x' =
      ((√(2 * π * w))⁻¹ / ς /
          √(2 * π * (v * (w * ς ^ 2) / (v + w * ς ^ 2))) *
        √(2 * π * ((v * (w * ς ^ 2) / (v + w * ς ^ 2)) * (w * ς ^ 2) /
          ((v * (w * ς ^ 2) / (v + w * ς ^ 2)) + w * ς ^ 2)))) *
      E ((v * (w * ς ^ 2) / (v + w * ς ^ 2)) + w * ς ^ 2)
        ((w * ς ^ 2 * G.mu + v * x) / (v + w * ς ^ 2)) x' := by
  have hV : (0 : ℝ) < v := by positivity
  have hW : (0 : ℝ) < w * ς ^ 2 := by positivity
  set s : ℝ := v * (w * ς ^ 2) / (v + w * ς ^ 2) with hsdef
  have hs : 0 < s := by positivity
  set m : ℝ := (w * ς ^ 2 * G.mu + v * x) / (v + w * ς ^ 2) with hm
  have hq' : ∀ θ, G.q ((x' - θ) / ς) = (√(2 * π * w))⁻¹ * E (w * ς ^ 2) x' θ := by
    intro θ
    rw [hq, gpdf_eq]; congr 1; unfold E; congr 1; field_simp; ring
  unfold RegimeGame.secondDensity
  simp_rw [hq', pd_eq G v w hv hw ς hς hp hq x]
  rw [← hsdef, ← hm]
  have key : ∀ θ, (√(2 * π * w))⁻¹ * E (w * ς ^ 2) x' θ / ς * (E s m θ / √(2 * π * s)) =
      ((√(2 * π * w))⁻¹ / ς / √(2 * π * s)) * E (s + w * ς ^ 2) m x' *
        E (s * (w * ς ^ 2) / (s + w * ς ^ 2)) ((w * ς ^ 2 * m + s * x') / (s + w * ς ^ 2)) θ := by
    intro θ
    have := E_mul m x' θ s (w * ς ^ 2) hs hW
    rw [mul_assoc _ (E (s + w * ς ^ 2) m x'), ← this]
    ring
  simp_rw [key]
  rw [integral_const_mul, E_integral (by positivity)]
  ring

omit hv hw hς hp hq in
lemma mean_mono {V W : ℝ} (hV : 0 < V) (hW : 0 < W) (μ : ℝ) :
    Monotone (fun x : ℝ => (W * μ + V * x) / (V + W)) := by
  intro x1 x2 h
  simp only
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith

theorem a3_main (hmu : G.mu ∈ Set.Ioo (0 : ℝ) 1) : G.Assumption3 ς := by
  have hV : (0 : ℝ) < v := by positivity
  have hW : (0 : ℝ) < w * ς ^ 2 := by positivity
  set s : ℝ := v * (w * ς ^ 2) / (v + w * ς ^ 2) with hsdef
  have hs : 0 < s := by positivity
  have hpd := pd_eq G v w hv hw ς hς hp hq
  have hsd := sd_eq G v w hv hw ς hς hp hq
  rw [← hsdef] at hpd hsd
  set C2 : ℝ := (√(2 * π * w))⁻¹ / ς / √(2 * π * s) *
    √(2 * π * (s * (w * ς ^ 2) / (s + w * ς ^ 2))) with hC2
  have hC2pos : 0 < C2 := by
    have : 0 < s * (w * ς ^ 2) / (s + w * ς ^ 2) := by positivity
    positivity
  have hmono := mean_mono hV hW G.mu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq]; exact gpdf_cont 0 w
  · rw [hp]; exact gpdf_cont G.mu v
  · intro x; rw [hq]; exact gaussianPDFReal_pos 0 w x hw
  · intro x; rw [hp]; exact gaussianPDFReal_pos G.mu v x hv
  · rw [hq]; exact gpdf_bdd 0 w
  · rw [hp]; exact gpdf_bdd G.mu v
  · rw [hq]; exact integrable_gaussianPDFReal 0 w
  · rw [hq]; exact integral_gaussianPDFReal_eq_one 0 hw
  · rw [hp]; exact integrable_gaussianPDFReal G.mu v
  · rw [hp]; exact integral_gaussianPDFReal_eq_one G.mu hv
  · intro x; rw [hq]; simp only [gaussianPDFReal]; congr 2; ring
  · intro x; rw [hp]; simp only [gaussianPDFReal]; congr 2; ring
  · intro x θ; rw [hpd]; exact div_pos (E_pos _ _ _) (by positivity)
  · intro x
    have : G.postDensity ς x = fun θ => E s ((w * ς ^ 2 * G.mu + v * x) / (v + w * ς ^ 2)) θ /
        √(2 * π * s) := funext (hpd x)
    rw [this]
    exact (E_differentiable _ _).div_const _
  · intro θ x1 x2 h12
    simp only [RegimeGame.condCdfTheta]
    simp_rw [hpd]
    rw [integral_div, integral_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact E_cdf_antitone hs θ (hmono h12)
  · intro x x'; rw [hsd]; exact mul_pos hC2pos (E_pos _ _ _)
  · intro x
    have : G.secondDensity ς x = fun x' => C2 *
        E (s + w * ς ^ 2) ((w * ς ^ 2 * G.mu + v * x) / (v + w * ς ^ 2)) x' := funext (hsd x)
    rw [this]
    exact (E_differentiable _ _).const_mul _
  · intro x' x1 x2 h12
    simp only [RegimeGame.condCdfSignal]
    simp_rw [hsd]
    rw [integral_const_mul, integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hC2pos.le
    exact E_cdf_antitone (by positivity) x' (hmono h12)

end

end ReputationExit.NNAux


open NNReal ProbabilityTheory ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0) (ς : ℝ) (hς : 0 < ς) :
    (⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩ : RegimeGame).Assumption3 ς :=
  ReputationExit.NNAux.a3_main _ v w hv hw ς hς rfl rfl hmu
