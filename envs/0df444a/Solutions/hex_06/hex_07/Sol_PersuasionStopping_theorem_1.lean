-- Prove2me | solution 1 for PersuasionStopping.theorem_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:26:34.941042+00:00
-- url     : https://prove2.me/submissions/2c88bad6-d42e-4be2-bbed-019c19ad79bc

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open PersuasionStopping

namespace T1Disproof

/-- The counterexample model: two states (`Bool`), time space `[0, 1]`, uniform prior,
`U(x, t) = -√(x true)` (bounded and convex on the simplex, but with infinite slope at the
boundary point `δ_L`), and `V ≡ 0`. -/
noncomputable def M : Model Bool where
  Tbar := 1
  μ0 := fun _ => 1 / 2
  U := fun x _ => -Real.sqrt (x true)
  V := fun _ _ => 0

lemma simplex_true_le {x : Bool → ℝ} (hx : x ∈ stdSimplex ℝ Bool) : 0 ≤ x true ∧ x true ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  rw [Fintype.sum_bool] at h1
  have := h0 false
  exact ⟨h0 true, by linarith⟩

lemma standing : M.Standing where
  Tbar_pos := by simp [M]
  prior_mem := by
    refine ⟨fun _ => by simp [M], ?_⟩
    simp [M, Fintype.sum_bool]
  U_bdd := by
    refine ⟨1, fun p hp => ?_⟩
    have h := simplex_true_le hp.1
    simp only [M, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_le_one]; exact h.2
  V_bdd := ⟨0, fun p _ => by simp [M]⟩
  U_meas := by
    show Measurable (fun p : (Bool → ℝ) × ℝ => -Real.sqrt (p.1 true))
    fun_prop
  V_meas := by
    show Measurable (fun _ : (Bool → ℝ) × ℝ => (0 : ℝ))
    exact measurable_const
  U_convex := by
    intro t _
    show ConvexOn ℝ (stdSimplex ℝ Bool) (fun μ : Bool → ℝ => -Real.sqrt (μ true))
    have hc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.sqrt := Real.strictConcaveOn_sqrt.concaveOn
    let g : (Bool → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj true
    have h2 := hc.comp_linearMap g
    have h3 : ConcaveOn ℝ (stdSimplex ℝ Bool) (Real.sqrt ∘ g) :=
      h2.subset (fun x hx => (simplex_true_le hx).1) (convex_stdSimplex ℝ Bool)
    exact h3.neg
  U_antitone := by
    intro μ _ a _ b _ _
    simp [M]

lemma assumption1 : M.Assumption1 := by
  intro t _
  simp only [M, Fintype.sum_bool, Pi.single_eq_same]
  have h1 : (Pi.single true (1 : ℝ) : Bool → ℝ) true = 1 := Pi.single_eq_same _ _
  have h2 : (Pi.single false (1 : ℝ) : Bool → ℝ) true = 0 := by simp
  rw [h2, Real.sqrt_zero, Real.sqrt_one]
  have : (1 / 2 : ℝ) < Real.sqrt (1 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

lemma assumption2 : M.Assumption2 := by
  refine ⟨?_, ?_, ?_⟩
  · show ContinuousOn (fun p : (Bool → ℝ) × ℝ => -Real.sqrt (p.1 true)) _
    apply Continuous.continuousOn; fun_prop
  · show UpperSemicontinuousOn (fun _ : (Bool → ℝ) × ℝ => (0 : ℝ)) _
    exact (upperSemicontinuous_const (z := (0 : ℝ))).upperSemicontinuousOn _
  · intro x0 _ U hU
    exact Filter.Eventually.of_forall (fun (x : ℝ) (i : stdSimplex ℝ Bool) => by
      simpa [M] using refl_mem_uniformity hU)

/-- The belief vector `δ_R`. -/
def dR : Bool → ℝ := fun b => if b then 1 else 0
/-- The belief vector `δ_L`. -/
def dL : Bool → ℝ := fun b => if b then 0 else 1

/-- Reveal `R` at time `0`, reveal `L` at time `1`. -/
noncomputable def f : Measure ((Bool → ℝ) × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (dR, 0) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (dL, 1)

lemma f_restrict (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    f.restrict {p : (Bool → ℝ) × ℝ | t < p.2} = (2⁻¹ : ℝ≥0∞) • Measure.dirac (dL, 1) := by
  have hS : MeasurableSet {p : (Bool → ℝ) × ℝ | t < p.2} := measurableSet_lt measurable_const measurable_snd
  simp only [f, Measure.restrict_add, Measure.restrict_smul]
  rw [restrict_dirac' hS, restrict_dirac' hS]
  have h1 : (dR, (0 : ℝ)) ∉ {p : (Bool → ℝ) × ℝ | t < p.2} := by simp; linarith
  have h2 : (dL, (1 : ℝ)) ∈ {p : (Bool → ℝ) × ℝ | t < p.2} := by simpa using ht1
  simp [h1, h2]

lemma contBelief_f (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    contBelief f t = fun b => if b then 0 else 1 / 2 := by
  funext b
  simp only [contBelief]
  rw [f_restrict t ht0 ht1, integral_smul_measure, integral_dirac]
  cases b <;> simp [dL] <;> norm_num

lemma contValue_f (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : M.contValue f t = 0 := by
  simp only [Model.contValue]
  rw [f_restrict t ht0 ht1, integral_smul_measure, integral_dirac]
  simp [M, dL]

lemma Uhom_x (t : ℝ) : M.Uhom (fun b => if b then 0 else 1 / 2) t = 0 := by
  simp [Model.Uhom, M, Fintype.sum_bool]

lemma f_prob : IsProbabilityMeasure f := by
  constructor
  simp only [f, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

lemma f_inDelta : M.InDeltaMu0 f := by
  refine ⟨f_prob, ?_, ?_⟩
  · have hR : (dR, (0 : ℝ)) ∈ M.D := by
      refine ⟨⟨fun b => by cases b <;> simp [dR], by simp [dR, Fintype.sum_bool]⟩, ?_⟩
      simp [Model.T, M]
    have hL : (dL, (1 : ℝ)) ∈ M.D := by
      refine ⟨⟨fun b => by cases b <;> simp [dL], by simp [dL, Fintype.sum_bool]⟩, ?_⟩
      simp [Model.T, M]
    simp only [f, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hR),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hL)]
  · intro θ
    have hi1 : Integrable (fun p : (Bool → ℝ) × ℝ => p.1 θ) ((2⁻¹ : ℝ≥0∞) • Measure.dirac (dR, 0)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hi2 : Integrable (fun p : (Bool → ℝ) × ℝ => p.1 θ) ((2⁻¹ : ℝ≥0∞) • Measure.dirac (dL, 1)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    simp only [f]
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    cases θ <;> simp [dR, dL, M] <;> norm_num

lemma f_solves : M.SolvesR f := by
  refine ⟨⟨f_inDelta, ?_⟩, ?_⟩
  · intro t ht
    have ht' : 0 ≤ t ∧ t < 1 := by simpa [Model.Tint, M] using ht
    simp only [Model.slack]
    rw [contValue_f t ht'.1 ht'.2, contBelief_f t ht'.1 ht'.2, Uhom_x]
    simp
  · intro f' _
    simp [M]

/-- No subgradient of the homogeneous extension exists at `(L ↦ 1/2, R ↦ 0)`. -/
lemma no_subgrad (t : ℝ) (g : Bool → ℝ) :
    ¬ M.IsHomSubgrad (fun b => if b then 0 else 1 / 2) t g := by
  intro h
  set ε : ℝ := 1 / (2 * (g true ^ 2 + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hy := h (fun b => if b then ε else 1 / 2) (fun b => by cases b <;> simp <;> linarith)
  rw [Uhom_x] at hy
  have hs : (∑ θ, (fun b : Bool => if b then ε else 1 / 2) θ) = ε + 1 / 2 := by
    simp [Fintype.sum_bool]
  have hsne : ε + 1 / 2 ≠ 0 := by linarith
  simp only [Model.Uhom, hs, hsne, if_false, M] at hy
  have hdot : g ⬝ᵥ ((fun b : Bool => if b then ε else 1 / 2) - fun b => if b then 0 else 1 / 2)
      = g true * ε := by
    simp [dotProduct, Fintype.sum_bool]
  rw [hdot] at hy
  have hsm : ((ε + 1 / 2)⁻¹ • (fun b : Bool => if b then ε else 1 / 2)) true = (ε + 1 / 2)⁻¹ * ε := by
    simp
  rw [hsm] at hy
  set A := Real.sqrt ((ε + 1 / 2)⁻¹ * ε) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = (ε + 1 / 2)⁻¹ * ε := Real.sq_sqrt (by positivity)
  -- hy : 0 + g true * ε ≤ (ε + 1/2) * -A
  have key : (ε + 1 / 2) ^ 2 * A ^ 2 ≤ (g true * ε) ^ 2 := by
    have h1 : 0 ≤ (ε + 1 / 2) * A := by positivity
    have h2 : (ε + 1 / 2) * A ≤ -(g true * ε) := by linarith
    nlinarith
  rw [hA2] at key
  have e1 : (ε + 1 / 2) ^ 2 * ((ε + 1 / 2)⁻¹ * ε) = (ε + 1 / 2) * ε := by
    field_simp
  rw [e1] at key
  -- (ε + 1/2) ε ≤ g² ε²  ⇒  ε + 1/2 ≤ g² ε
  have key2 : ε + 1 / 2 ≤ g true ^ 2 * ε := by
    have : (ε + 1 / 2) * ε ≤ (g true ^ 2 * ε) * ε := by nlinarith
    exact le_of_mul_le_mul_right this hεpos
  have hgε : g true ^ 2 * ε < 1 / 2 := by
    rw [hε]
    have hp : 0 < g true ^ 2 + 1 := by positivity
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end T1Disproof

theorem solution : ¬ (∀ {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing),
    (∀ (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (a : Θ → ℝ) (γ : ℝ → Θ → ℝ),
      M.InDeltaMu0 f → M.IsMultiplier Λ → M.IsSelection f Λ γ → M.FOC f Λ γ a → M.OCC f →
        M.ComplSlack f Λ → M.SolvesR f) ∧
    (M.Assumption1 → M.Assumption2 → ∀ f : Measure ((Θ → ℝ) × ℝ), M.SolvesR f →
      ∃ Λ : Measure ℝ, M.DualOptD Λ ∧
        ∃ (a : Θ → ℝ) (γ : ℝ → Θ → ℝ), M.IsSelection f Λ γ ∧ M.FOC f Λ γ a)) := by
  intro H
  obtain ⟨Λ, _, a, γ, hsel, _⟩ :=
    (H T1Disproof.M T1Disproof.standing).2 T1Disproof.assumption1 T1Disproof.assumption2
      T1Disproof.f T1Disproof.f_solves
  have h0 : (0 : ℝ) ∈ T1Disproof.M.Tint := by simp [Model.Tint, T1Disproof.M]
  have hs := hsel.2 0 h0
  rw [T1Disproof.contBelief_f 0 le_rfl (by norm_num)] at hs
  exact T1Disproof.no_subgrad 0 (γ 0) hs
