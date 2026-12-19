-- Prove2me | solution 1 for UniformKIV.zaitsev_prokhorov
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:20:39.694148+00:00
-- url     : https://prove2.me/submissions/b53b1e4a-eca6-46e4-b934-8a7eb844054b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Theorems.hex_4e.hex_1a.Thm_UniformKIV_zaitsev_prokhorov_poly

open scoped InnerProductSpace Pointwise
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.ZPR

section Outer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma outer_apply' (x y v : E) : outer x y v = ⟪y, v⟫_ℝ • x := by
  simp [outer]

lemma norm_outer_le (x y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : E × E => outer p.1 p.2) := by
  unfold outer; fun_prop

lemma quad [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → E)
    (hf : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P) (h : E) :
    ⟪h, (∫ ω, outer (f ω) (f ω) ∂P) h⟫_ℝ = ∫ ω, ⟪h, f ω⟫_ℝ ^ 2 ∂P := by
  have hint : Integrable (fun ω => outer (f ω) (f ω)) P := by
    have hm : AEStronglyMeasurable (fun ω => outer (f ω) (f ω)) P :=
      continuous_outer.comp_aestronglyMeasurable (hf.prodMk hf)
    refine hf2.mono' hm (Filter.Eventually.of_forall fun ω => ?_)
    exact (norm_outer_le _ _).trans (by rw [sq])
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun ω => outer (f ω) (f ω) h) P :=
    (ContinuousLinearMap.apply ℝ E h).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; funext ω
  rw [outer_apply', inner_smul_right, real_inner_comm h (f ω), sq]

end Outer

section Gauss
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F]

lemma gauss_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → H)
    (hf : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P)
    (ν : Measure H) (hν : IsGaussianWithCov ν (∫ ω, outer (f ω) (f ω) ∂P)) (T : H →L[ℝ] F) :
    IsGaussianWithCov (ν.map T) (∫ ω, outer (T (f ω)) (T (f ω)) ∂P) := by
  haveI := hν.1
  refine ⟨Measure.isProbabilityMeasure_map T.measurable.aemeasurable, fun h => ?_⟩
  have hm : Measurable (fun z : F => ⟪z, h⟫_ℝ) := (continuous_id.inner continuous_const).measurable
  rw [Measure.map_map hm T.measurable]
  have e : (fun z : F => ⟪z, h⟫_ℝ) ∘ T = fun x => ⟪x, (ContinuousLinearMap.adjoint T) h⟫_ℝ := by
    funext x; simp [ContinuousLinearMap.adjoint_inner_right]
  have hTf : AEStronglyMeasurable (fun ω => T (f ω)) P := T.continuous.comp_aestronglyMeasurable hf
  have hTf2 : Integrable (fun ω => ‖T (f ω)‖ ^ 2) P := by
    refine (hf2.const_mul (‖T‖ ^ 2)).mono' (hTf.norm.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_norm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  rw [e, hν.2, quad P f hf hf2, quad P _ hTf hTf2]
  congr 3; funext ω
  rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

lemma charFun_eq_map (ν : Measure F) (t : F) :
    charFun ν t = charFun (ν.map fun x => ⟪x, t⟫_ℝ) 1 := by
  have hm : Measurable (fun z : F => ⟪z, t⟫_ℝ) := (continuous_id.inner continuous_const).measurable
  rw [charFun_apply, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simp

lemma gauss_unique [SecondCountableTopology F] {μ ν : Measure F} {C : F →L[ℝ] F}
    (hμ : IsGaussianWithCov μ C) (hν : IsGaussianWithCov ν C) : μ = ν := by
  haveI := hμ.1; haveI := hν.1
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_eq_map μ, charFun_eq_map ν, hμ.2, hν.2]

end Gauss

section Maps
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
lemma bdd_int (ρ : Measure H) [IsProbabilityMeasure ρ] {a : ℝ} (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) :
    Integrable (fun x : H => x) ρ ∧ Integrable (fun x : H => ‖x‖ ^ 2) ρ := by
  refine ⟨(integrable_const a).mono' aestronglyMeasurable_id (ha.mono fun x hx => hx), ?_⟩
  refine (integrable_const (a ^ 2)).mono' (continuous_norm.pow 2).aestronglyMeasurable
    (ha.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

lemma map_bdd (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] (T : H → F) (hT : Continuous T) {a c : ℝ} (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (hc : ∀ x, ‖T x‖ ≤ c * ‖x‖) (hc0 : 0 ≤ c) : ∀ᵐ y ∂(ρ.map T), ‖y‖ ≤ c * a := by
  rw [ae_map_iff hT.measurable.aemeasurable (measurableSet_le measurable_norm measurable_const)]
  exact ha.mono fun x hx => (hc x).trans (mul_le_mul_of_nonneg_left hx hc0)

lemma map_mean (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] (T : H →L[ℝ] F)
    (hi : Integrable (fun x : H => x) ρ) (hmean : ∫ x, x ∂ρ = 0) : ∫ y, y ∂(ρ.map T) = 0 := by
  have e := integral_map (μ := ρ) T.measurable.aemeasurable (f := fun y : F => y)
    aestronglyMeasurable_id
  rw [e, T.integral_comp_comm hi, hmean, map_zero]

lemma map_cov (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] (T : H →L[ℝ] F) :
    ∫ y, outer y y ∂(ρ.map T) = ∫ x, outer (T x) (T x) ∂ρ := by
  have hc : Continuous (fun y : F => outer y y) :=
    continuous_outer.comp (continuous_id.prodMk continuous_id)
  exact integral_map T.measurable.aemeasurable hc.aestronglyMeasurable

lemma pi_map_eq (ρ : Measure H) [IsProbabilityMeasure ρ] {F : Type*} [MeasurableSpace F]
    (T : H → F) (hT : Measurable T) (n : ℕ) :
    (Measure.pi fun _ : Fin n => ρ).map (fun u i => T (u i)) =
      Measure.pi fun _ : Fin n => ρ.map T := by
  haveI : IsProbabilityMeasure (ρ.map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  exact Measure.pi_map_pi (fun _ => hT.aemeasurable)
end Maps

section Scale
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma preimage_cth {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (F : Set E) :
    (fun x : E => s • x) ⁻¹' Metric.cthickening ε (s • F) = Metric.cthickening (ε / s) F := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_cthickening_iff]
  rw [infEDist_smul₀ hs.ne' F x]
  have hsn : ((‖s‖₊ : ENNReal)) = ENNReal.ofReal s := by
    rw [ENNReal.ofReal_eq_coe_nnreal hs.le]; congr 1; ext; simp [abs_of_pos hs]
  have he : ENNReal.ofReal ε = ENNReal.ofReal s * ENNReal.ofReal (ε / s) := by
    rw [← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne']
  rw [ENNReal.smul_def, smul_eq_mul, hsn, he]
  exact ENNReal.mul_le_mul_iff_right (by simp [hs]) ENNReal.ofReal_ne_top

lemma preimage_smul_set {s : ℝ} (hs : s ≠ 0) (F : Set E) :
    (fun x : E => s • x) ⁻¹' (s • F) = F := by
  ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hs, inv_smul_smul₀ hs]

end Scale

lemma u_exp_le (u : ℝ) : u * Real.exp (1 - u) ≤ 2 * Real.exp (-(u / 2)) := by
  have h1 : u / 2 ≤ Real.exp (u / 2 - 1) := by
    have := Real.add_one_le_exp (u / 2 - 1); linarith
  have hp : 0 < Real.exp (u / 2 - 1) := Real.exp_pos _
  have hq : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
  have h2 : Real.exp (1 - u) = Real.exp (-(u / 2)) / Real.exp (u / 2 - 1) := by
    rw [eq_div_iff hp.ne', ← Real.exp_add]; ring_nf
  rw [h2]
  have : u / Real.exp (u / 2 - 1) ≤ 2 := by
    rw [div_le_iff₀ hp]; linarith
  calc u * (Real.exp (-(u / 2)) / Real.exp (u / 2 - 1))
      = (u / Real.exp (u / 2 - 1)) * Real.exp (-(u / 2)) := by ring
    _ ≤ 2 * Real.exp (-(u / 2)) := mul_le_mul_of_nonneg_right this hq.le

lemma meas_le_one {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → β) (hf : Measurable f) (S : Set β) :
    ((μ.map f) S).toReal ≤ 1 := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hf.aemeasurable
  exact (measureReal_def (μ.map f) S) ▸ measureReal_le_one

end UniformKIV.ZPR

set_option maxHeartbeats 1000000 in
open UniformKIV.ZPR in
theorem solution :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (m : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin m)))
      [IsProbabilityMeasure ρ] (a : ℝ), (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      ∀ ν : Measure (EuclideanSpace ℝ (Fin m)), IsGaussianWithCov ν (∫ x, outer x x ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → ∀ F : Set (EuclideanSpace ℝ (Fin m)), IsClosed F →
        (((Measure.pi (fun _ : Fin n => ρ)).map
            (fun x : Fin n → EuclideanSpace ℝ (Fin m) => (Real.sqrt n)⁻¹ • ∑ i, x i)) F).toReal ≤
          (ν (Metric.cthickening δ F)).toReal +
            C * (m : ℝ) ^ 2 * Real.exp (-(c * δ * Real.sqrt n / ((m : ℝ) ^ 2 * a))) := by
  obtain ⟨C1, hC1, hP⟩ := UniformKIV.zaitsev_prokhorov_poly
  refine ⟨2 * C1 + 3, 1 / (2 * C1), by linarith, by positivity, ?_⟩
  intro m ρ _ a ha hmean ν hν n hn δ hδ F hF
  set Sm : (Fin n → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) := fun x => (Real.sqrt n)⁻¹ • ∑ i, x i with hSm
  have hSmeas : Measurable Sm := by
    have : Continuous Sm := by fun_prop
    exact this.measurable
  have hν1 := hν.1
  have hnr : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  -- a ≥ 0 since ρ is a probability measure
  have ha0 : 0 ≤ a := by
    obtain ⟨x, hx⟩ := ha.exists
    exact (norm_nonneg x).trans hx
  have hexp_pos : 0 < Real.exp (-(1 / (2 * C1) * δ * Real.sqrt n / ((m : ℝ) ^ 2 * a))) :=
    Real.exp_pos _
  have hνnn : 0 ≤ (ν (Metric.cthickening δ F)).toReal := ENNReal.toReal_nonneg
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- dimension zero: the polynomial bound has zero error
    have hpos : 0 < a + 1 := by linarith
    have hb : ∀ᵐ x ∂ρ, ‖x‖ ≤ a + 1 := ha.mono fun x hx => by linarith
    have h := hP m ρ (a + 1) hpos hb hmean ν hν n hn F hF
    have hm0 : ((m : ℕ) : ℝ) = 0 := by exact_mod_cast hm
    simp only [hm0] at h ⊢
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      add_zero, Metric.cthickening_zero, hF.closure_eq] at h ⊢
    refine h.trans ?_
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Metric.self_subset_cthickening F |>.trans
        (Metric.cthickening_mono hδ.le F) |> fun h' => by
          simpa [Metric.cthickening_zero, hF.closure_eq] using h'))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hLHS : ((Measure.pi (fun _ : Fin n => ρ)).map Sm F).toReal ≤ 1 :=
    meas_le_one _ Sm hSmeas F
  rcases eq_or_lt_of_le ha0 with ha00 | hapos
  · -- a = 0: the right-hand side exceeds one
    rw [← ha00]
    simp only [mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one]
    nlinarith
  -- main case
  set τ := a / Real.sqrt n with hτ
  have hτpos : 0 < τ := div_pos hapos hnr
  set u := δ / (C1 * (m : ℝ) ^ 2 * τ) with hu
  have hm2pos : 0 < (m : ℝ) ^ 2 := by linarith
  have hupos : 0 < u := div_pos hδ (by positivity)
  have hexpo : 1 / (2 * C1) * δ * Real.sqrt n / ((m : ℝ) ^ 2 * a) = u / 2 := by
    rw [hu, hτ]; field_simp
  rw [hexpo]
  by_cases hu2 : u < 2
  · have : Real.exp (-1) ≤ Real.exp (-(u / 2)) := Real.exp_le_exp.2 (by linarith)
    have he3 : 1 / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
    have : 1 ≤ (2 * C1 + 3) * (m : ℝ) ^ 2 * Real.exp (-(u / 2)) := by
      have h3 : 1 ≤ (2 * C1 + 3) * Real.exp (-(u / 2)) := by nlinarith
      nlinarith
    linarith
  push Not at hu2
  -- scaling parameter
  set t := Real.exp (1 - u) with ht
  have htpos : 0 < t := Real.exp_pos _
  have htlt : t < 1 := by rw [ht, Real.exp_lt_one_iff]; linarith
  set s := t / τ with hs
  have hspos : 0 < s := div_pos htpos hτpos
  set T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) with hT
  have hTx : ∀ x, T x = s • x := fun x => by simp [hT]
  set ρ' := ρ.map T
  haveI : IsProbabilityMeasure ρ' := Measure.isProbabilityMeasure_map T.measurable.aemeasurable
  have hb' : ∀ᵐ y ∂ρ', ‖y‖ ≤ s * a :=
    map_bdd ρ T T.continuous ha (fun x => by rw [hTx, norm_smul, Real.norm_eq_abs, abs_of_pos hspos])
      hspos.le
  have hint := bdd_int ρ ha
  have hmean' : ∫ y, y ∂ρ' = 0 := map_mean ρ T hint.1 hmean
  have hν' : IsGaussianWithCov (ν.map T) (∫ y, outer y y ∂ρ') := by
    rw [map_cov]
    exact gauss_map ρ (fun x => x) aestronglyMeasurable_id hint.2 ν hν T
  have h := hP m ρ' (s * a) (mul_pos hspos hapos) hb' hmean' (ν.map T) hν' n hn (s • F)
    (hF.smul_of_ne_zero hspos.ne')
  -- identify the pieces
  have hτ' : s * a / Real.sqrt n = t := by
    rw [mul_div_assoc, ← hτ, hs]; field_simp
  have hlog : |Real.log t| + 1 = u := by
    rw [ht, Real.log_exp, abs_of_neg (by linarith)]; ring
  rw [hτ', hlog] at h
  have hε : C1 * (m : ℝ) ^ 2 * t * u / s = δ := by
    rw [hs, hu]; field_simp
  have hεnn : 0 ≤ C1 * (m : ℝ) ^ 2 * t * u := by positivity
  have hlaw : (Measure.pi fun _ : Fin n => ρ').map Sm =
      ((Measure.pi fun _ : Fin n => ρ).map Sm).map T := by
    rw [← pi_map_eq ρ T T.measurable n, Measure.map_map hSmeas (by fun_prop),
      Measure.map_map T.measurable hSmeas]
    congr 1; funext x
    simp only [Function.comp, hTx, hSm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  have hF' : MeasurableSet (s • F) := (hF.smul_of_ne_zero hspos.ne').measurableSet
  rw [hlaw, Measure.map_apply T.measurable hF'] at h
  have hpre : (T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) ⁻¹' (s • F) = F := by
    have : (T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) = fun x => s • x := funext hTx
    rw [this]; exact preimage_smul_set hspos.ne' F
  rw [hpre] at h
  have hcm : Metric.cthickening (C1 * (m : ℝ) ^ 2 * t * u) (s • F) =
      Metric.cthickening (C1 * (m : ℝ) ^ 2 * t * u) (s • F) := rfl
  rw [Measure.map_apply T.measurable Metric.isClosed_cthickening.measurableSet] at h
  have hpre2 : (T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) ⁻¹' Metric.cthickening (C1 * (m : ℝ) ^ 2 * t * u) (s • F) =
      Metric.cthickening δ F := by
    have : (T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) = fun x => s • x := funext hTx
    rw [this, preimage_cth hspos hεnn F, hε]
  rw [hpre2] at h
  refine h.trans ?_
  have hbound : C1 * (m : ℝ) ^ 2 * t * u ≤ (2 * C1 + 3) * (m : ℝ) ^ 2 * Real.exp (-(u / 2)) := by
    have hk := u_exp_le u
    have hq : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
    have : C1 * (m : ℝ) ^ 2 * t * u = C1 * (m : ℝ) ^ 2 * (u * Real.exp (1 - u)) := by
      rw [ht]; ring
    rw [this]
    have h2 : C1 * (m : ℝ) ^ 2 * (u * Real.exp (1 - u)) ≤
        C1 * (m : ℝ) ^ 2 * (2 * Real.exp (-(u / 2))) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    have h3 : C1 * (m : ℝ) ^ 2 * (2 * Real.exp (-(u / 2))) ≤
        (2 * C1 + 3) * (m : ℝ) ^ 2 * Real.exp (-(u / 2)) := by
      have : 0 ≤ (m : ℝ) ^ 2 * Real.exp (-(u / 2)) := by positivity
      nlinarith
    linarith
  linarith
