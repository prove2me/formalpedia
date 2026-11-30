-- Prove2me | solution 1 for IncoherentPurity.Adaptive.transcript_score
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:28:27.03972+00:00
-- url     : https://prove2.me/submissions/d14c4c72-5f74-47cd-98ab-dc9f15ca48ad

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

lemma aux_ts_pi (D : ℕ) (w : NNReal) (hw : w ≠ 0) :
    Measure.pi (fun _ : Fin D => gaussianReal 0 w) =
      volume.withDensity (fun θ : Fin D → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 w (θ i))) := by
  refine Measure.pi_eq (fun S hS => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS)]
  have h1 : ∀ i, gaussianReal 0 w (S i) =
      ENNReal.ofReal (∫ x, (S i).indicator (gaussianPDFReal 0 w) x) := by
    intro i
    rw [gaussianReal_of_var_ne_zero _ hw, withDensity_apply _ (hS i), integral_indicator (hS i),
      ofReal_integral_eq_lintegral_ofReal]
    · rfl
    · exact (integrable_gaussianPDFReal 0 w).integrableOn
    · exact ae_of_all _ (fun x => gaussianPDFReal_nonneg _ _ _)
  simp_rw [h1]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg
    (fun x => Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg _ _ _) _))]
  rw [← integral_fintype_prod_volume_eq_prod, ofReal_integral_eq_lintegral_ofReal,
    ← lintegral_indicator (MeasurableSet.univ_pi hS)]
  · congr 1
    ext θ
    by_cases hθ : θ ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hθ]
      congr 1
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Set.indicator_of_mem (hθ i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hθ]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hθ
      obtain ⟨i, hi⟩ := hθ
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]
      simp
  · exact Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal 0 w).indicator (hS i))
  · exact ae_of_all _ (fun x => Finset.prod_nonneg (fun i _ =>
      Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg _ _ _) _))

/-- closed form of the prior density -/
def aux_ts_q (D : ℕ) (t : ℝ) (θ : Fin D → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ D * Real.exp (-(D:ℝ) * Real.log t - normSq θ / (2 * t^2))

lemma aux_ts_q_eq (D : ℕ) (t : ℝ) (ht : 0 < t) (θ : Fin D → ℝ) :
    ∏ i, gaussianPDFReal 0 (t^2).toNNReal (θ i) = aux_ts_q D t θ := by
  have hfac : ∀ x : ℝ, gaussianPDFReal 0 (t^2).toNNReal x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-Real.log t - x * x / (2 * t^2)) := by
    intro x
    rw [gaussianPDFReal, Real.coe_toNNReal _ (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq ht.le, Real.exp_sub, Real.exp_neg, Real.exp_log ht]
    rw [show -(x - 0) ^ 2 / (2 * t ^ 2) = -(x * x / (2 * t ^ 2)) by ring, Real.exp_neg]
    rw [mul_inv]
    ring
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, aux_ts_q]
  congr 2
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_div]
  simp [normSq, dot]

lemma aux_ts_q_cont (D : ℕ) (t : ℝ) : Continuous (aux_ts_q D t) := by
  unfold aux_ts_q normSq dot
  fun_prop

lemma aux_ts_q_pos (D : ℕ) (t : ℝ) (θ : Fin D → ℝ) : 0 < aux_ts_q D t θ := by
  unfold aux_ts_q
  have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma aux_ts_prior (D : ℕ) (t : ℝ) (ht : 0 < t) :
    gaussianPrior D (t^2) = volume.withDensity (fun θ => ENNReal.ofReal (aux_ts_q D t θ)) := by
  unfold gaussianPrior
  rw [aux_ts_pi D _ (by simp; positivity)]
  simp_rw [aux_ts_q_eq D t ht]

lemma aux_ts_integral (D : ℕ) (t : ℝ) (ht : 0 < t) (g : (Fin D → ℝ) → ℝ) :
    ∫ θ, g θ ∂gaussianPrior D (t^2) = ∫ θ, aux_ts_q D t θ * g θ := by
  rw [aux_ts_prior D t ht, integral_withDensity_eq_integral_toReal_smul
    (aux_ts_q_cont D t).measurable.ennreal_ofReal (ae_of_all _ (fun _ => by simp))]
  congr 1; ext θ
  rw [ENNReal.toReal_ofReal (aux_ts_q_pos D t θ).le, smul_eq_mul]

lemma aux_ts_integrable (D : ℕ) (t : ℝ) (ht : 0 < t) (g : (Fin D → ℝ) → ℝ) :
    Integrable g (gaussianPrior D (t^2)) ↔ Integrable (fun θ => aux_ts_q D t θ * g θ) := by
  rw [aux_ts_prior D t ht, integrable_withDensity_iff_integrable_smul'
    (aux_ts_q_cont D t).measurable.ennreal_ofReal (ae_of_all _ (fun _ => by simp))]
  refine integrable_congr (ae_of_all _ (fun θ => ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (aux_ts_q_pos D t θ).le, smul_eq_mul]

lemma aux_ts_q_deriv (D : ℕ) (t : ℝ) (ht : 0 < t) (θ : Fin D → ℝ) :
    HasDerivAt (fun t => aux_ts_q D t θ)
      (aux_ts_q D t θ * (normSq θ / t^3 - (D:ℝ) / t)) t := by
  unfold aux_ts_q
  have h1 : HasDerivAt (fun t : ℝ => -(D:ℝ) * Real.log t - normSq θ / (2 * t^2))
      (normSq θ / t^3 - (D:ℝ) / t) t := by
    have hl := (Real.hasDerivAt_log ht.ne').const_mul (-(D:ℝ))
    have hp : HasDerivAt (fun t : ℝ => 2 * t^2) (2 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul 2)
    have hq := (hp.inv (by positivity)).const_mul (normSq θ)
    have e : (fun t : ℝ => -(D:ℝ) * Real.log t - normSq θ / (2 * t^2)) =
        (fun y => -↑D * Real.log y) - fun y => normSq θ * (fun t : ℝ => 2 * t ^ 2)⁻¹ y := by
      ext u; simp [div_eq_mul_inv]
    rw [e]
    have := ht.ne'
    refine (hl.sub hq).congr_deriv ?_
    field_simp
    ring
  exact (h1.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ ^ D)).congr_deriv (by ring)

lemma aux_ts_pdf_le_one (m x : ℝ) : gaussianPDFReal m 1 x ≤ 1 := by
  rw [gaussianPDFReal]
  have h1 : 1 ≤ Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) := by
    rw [Real.one_le_sqrt]; simp; nlinarith [Real.pi_gt_three]
  apply mul_le_one₀ (inv_le_one_of_one_le₀ h1) (by positivity)
  rw [Real.exp_le_one_iff]
  apply div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - m)]) (by positivity)

section aux_ts_sec
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma aux_ts_K_cont (P : QueryPolicy D Ω) (j : ℕ) (h : P.Seed × (Fin j → ℝ)) :
    Continuous (fun θ => conditionalDensity P j θ h) := by
  unfold conditionalDensity gaussianPDFReal dot
  fun_prop

lemma aux_ts_K_pos (P : QueryPolicy D Ω) (j : ℕ) (h : P.Seed × (Fin j → ℝ)) (θ : Fin D → ℝ) :
    0 < conditionalDensity P j θ h :=
  Finset.prod_pos (fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero)

lemma aux_ts_K_le (P : QueryPolicy D Ω) (j : ℕ) (h : P.Seed × (Fin j → ℝ)) (θ : Fin D → ℝ) :
    conditionalDensity P j θ h ≤ 1 :=
  Finset.prod_le_one (fun _ _ => gaussianPDFReal_nonneg _ _ _) (fun _ _ => aux_ts_pdf_le_one _ _)

lemma aux_ts_int_coord (v : ℝ) (i : Fin D) : Integrable (fun θ : Fin D → ℝ => θ i) (gaussianPrior D v) :=
  by
    have hI : Integrable (fun x : ℝ => x) (gaussianReal 0 (Real.toNNReal v)) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    exact integrable_comp_eval (μ := fun _ : Fin D => gaussianReal 0 (Real.toNNReal v)) hI

lemma aux_ts_int_coord_sq (v : ℝ) (i : Fin D) :
    Integrable (fun θ : Fin D → ℝ => θ i ^ 2) (gaussianPrior D v) :=
  by
    have hI : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (Real.toNNReal v)) :=
      (memLp_id_gaussianReal 2).integrable_sq
    exact integrable_comp_eval (μ := fun _ : Fin D => gaussianReal 0 (Real.toNNReal v)) hI

lemma aux_ts_int_normSq (v : ℝ) : Integrable (fun θ : Fin D → ℝ => normSq θ) (gaussianPrior D v) := by
  have : (fun θ : Fin D → ℝ => normSq θ) = fun θ => ∑ i, θ i ^ 2 := by
    ext θ; simp [normSq, dot, sq]
  rw [this]
  exact integrable_finsetSum _ (fun i _ => aux_ts_int_coord_sq v i)

lemma aux_ts_normSq_cont : Continuous (fun θ : Fin D → ℝ => normSq θ) := by
  unfold normSq dot; fun_prop

lemma aux_ts_normSq_nonneg (θ : Fin D → ℝ) : 0 ≤ normSq θ := by
  unfold normSq dot; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

instance aux_ts_prob (v : ℝ) : IsProbabilityMeasure (gaussianPrior D v) := by
  unfold gaussianPrior; infer_instance

end aux_ts_sec

theorem solution {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : QueryPolicy D Ω) (n j : ℕ)
    (hj : j ≤ n) (s : ℝ) (hs : 0 < s) :
  ∀ᵐ h ∂queryLaw P j (s^2),
    DifferentiableAt ℝ (fun t => Real.log (queryDensity P j (t^2) h)) s ∧
    queryScore P j s h =
      (normSq (posteriorMean P j s h) + (posteriorCov P j s h).trace) / s^3 - (D : ℝ)/s := by
  refine Filter.Eventually.of_forall (fun h => ?_)
  set K : (Fin D → ℝ) → ℝ := fun θ => conditionalDensity P j θ h with hK
  have Kc : Continuous K := aux_ts_K_cont P j h
  have Kpos : ∀ θ, 0 < K θ := aux_ts_K_pos P j h
  have Kle : ∀ θ, K θ ≤ 1 := aux_ts_K_le P j h
  have hmulK : ∀ v (g : (Fin D → ℝ) → ℝ), Integrable g (gaussianPrior D v) →
      Integrable (fun θ => g θ * K θ) (gaussianPrior D v) := by
    intro v g hg
    refine hg.mul_bdd (c := 1) Kc.aestronglyMeasurable (ae_of_all _ (fun θ => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Kpos θ)]; exact Kle θ
  have hKint : ∀ v, Integrable K (gaussianPrior D v) := by
    intro v; simpa using hmulK v _ (integrable_const (1:ℝ))
  set γ := gaussianPrior D (s^2) with hγ
  set Z := queryDensity P j (s^2) h with hZ
  have hZK : Z = ∫ θ, K θ ∂γ := rfl
  have Zpos : 0 < Z := by
    rw [hZK, integral_pos_iff_support_of_nonneg (fun θ => (Kpos θ).le) (hKint _)]
    have : Function.support K = Set.univ := Set.eq_univ_of_forall (fun θ => (Kpos θ).ne')
    rw [this, measure_univ]; exact one_pos
  -- differentiation under the integral sign
  set σ : ℝ := 3 * s / 2 with hσ
  have σpos : 0 < σ := by positivity
  set A : ℝ := Real.exp (-(D:ℝ) * Real.log (s/2) + D * Real.log σ) with hA
  set B : (Fin D → ℝ) → ℝ := fun θ => 8 * normSq θ / s^3 + 2 * D / s with hB
  set bound : (Fin D → ℝ) → ℝ := fun θ => A * (aux_ts_q D σ θ * B θ) with hbound
  have hball : ∀ t ∈ Metric.ball s (s/2), s/2 < t ∧ t < σ := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    constructor <;> linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t θ => aux_ts_q D t θ * K θ)
    (F' := fun t θ => aux_ts_q D t θ * (normSq θ / t^3 - D/t) * K θ) (x₀ := s) (bound := bound)
    (Metric.ball_mem_nhds s (half_pos hs))
    (Filter.Eventually.of_forall (fun t => ((aux_ts_q_cont D t).mul Kc).aestronglyMeasurable))
    ((aux_ts_integrable D s hs K).1 (hKint _))
    (((aux_ts_q_cont D s).mul ((aux_ts_normSq_cont.div_const _).sub continuous_const)).mul
      Kc).aestronglyMeasurable
    ?hbd ?hbi
    (ae_of_all _ (fun θ t ht => (aux_ts_q_deriv D t (by linarith [(hball t ht).1]) θ).mul_const (K θ)))
  case hbi =>
    refine Integrable.const_mul ((aux_ts_integrable D σ σpos B).1 ?_) A
    exact (((aux_ts_int_normSq _).const_mul 8).div_const (s^3)).add (integrable_const _)
  case hbd =>
    refine ae_of_all _ (fun θ t ht => ?_)
    obtain ⟨h1, h2⟩ := hball t ht
    have tpos : 0 < t := by linarith
    have hN := aux_ts_normSq_nonneg θ
    have hq : aux_ts_q D t θ ≤ A * aux_ts_q D σ θ := by
      unfold aux_ts_q
      rw [hA, mul_left_comm, ← Real.exp_add]
      gcongr ?_ * Real.exp ?_
      have l1 : Real.log (s/2) ≤ Real.log t := Real.log_le_log (by positivity) h1.le
      have l2 : normSq θ / (2 * σ^2) ≤ normSq θ / (2 * t^2) := by
        gcongr
      have hD : (0:ℝ) ≤ D := Nat.cast_nonneg D
      nlinarith
    have hderiv : |normSq θ / t^3 - D/t| ≤ B θ := by
      have e1 : normSq θ / t^3 ≤ 8 * normSq θ / s^3 := by
        rw [show 8 * normSq θ / s^3 = normSq θ / (s/2)^3 by field_simp; ring]
        gcongr
      have e2 : (D:ℝ) / t ≤ 2 * D / s := by
        rw [show 2 * (D:ℝ) / s = D / (s/2) by field_simp]
        gcongr
      have e3 : 0 ≤ normSq θ / t^3 := by positivity
      have e4 : (0:ℝ) ≤ D / t := by positivity
      rw [abs_le]; simp only [hB]; constructor <;> linarith
    have hqpos := aux_ts_q_pos D t θ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hqpos, abs_of_pos (Kpos θ)]
    calc aux_ts_q D t θ * |normSq θ / t^3 - D/t| * K θ
        ≤ (A * aux_ts_q D σ θ) * B θ * 1 := by
          have hBn : 0 ≤ B θ := (abs_nonneg _).trans hderiv
          have hAq : 0 ≤ A * aux_ts_q D σ θ :=
            mul_nonneg (Real.exp_pos _).le (aux_ts_q_pos D σ θ).le
          exact mul_le_mul (mul_le_mul hq hderiv (abs_nonneg _) hAq) (Kle θ) (Kpos θ).le
            (mul_nonneg hAq hBn)
      _ = bound θ := by simp only [hbound]; ring
  obtain ⟨_, hG⟩ := key
  set V := ∫ θ, aux_ts_q D s θ * (normSq θ / s^3 - D/s) * K θ with hV
  have hQ : HasDerivAt (fun t => queryDensity P j (t^2) h) V s := by
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with t ht using aux_ts_integral D t ht K
  have hL := hQ.log Zpos.ne'
  refine ⟨hL.differentiableAt, ?_⟩
  rw [queryScore, hL.deriv]
  have i1 : ∀ i, Integrable (fun θ : Fin D → ℝ => θ i * K θ) γ :=
    fun i => hmulK _ _ (aux_ts_int_coord _ i)
  have i2 : ∀ i, Integrable (fun θ : Fin D → ℝ => θ i ^ 2 * K θ) γ :=
    fun i => hmulK _ _ (aux_ts_int_coord_sq _ i)
  have hVeq : V = (∑ i, ∫ θ, θ i ^ 2 * K θ ∂γ) / s^3 - D/s * Z := by
    have e1 : V = ∫ θ, (normSq θ / s^3 - D/s) * K θ ∂γ := by
      rw [hV, hγ, aux_ts_integral D s hs]
      congr 1; ext θ; ring
    have e2 : (fun θ : Fin D → ℝ => (normSq θ / s^3 - D/s) * K θ) =
        fun θ => (1/s^3) * (∑ i, θ i ^ 2 * K θ) - (D/s) * K θ := by
      ext θ; simp only [normSq, dot]; rw [← Finset.sum_mul]; ring_nf
    rw [e1, e2, integral_sub ((integrable_finsetSum _ (fun i _ => i2 i)).const_mul _)
      ((hKint _).const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun i _ => i2 i), hZK]
    ring
  have hm : ∀ i, posteriorMean P j s h i = (∫ θ, θ i * K θ ∂γ) / Z := fun i => rfl
  have hC : ∀ i, posteriorCov P j s h i i =
      ((∫ θ, θ i ^ 2 * K θ ∂γ) - 2 * posteriorMean P j s h i * (∫ θ, θ i * K θ ∂γ)
        + posteriorMean P j s h i ^ 2 * Z) / Z := by
    intro i
    show (∫ θ, (θ i - posteriorMean P j s h i) * (θ i - posteriorMean P j s h i) * K θ ∂γ) / Z = _
    congr 1
    set m := posteriorMean P j s h i
    have e : (fun θ : Fin D → ℝ => (θ i - m) * (θ i - m) * K θ) =
        fun θ => θ i ^ 2 * K θ - (2 * m) * (θ i * K θ) + m ^ 2 * K θ := by
      ext θ; ring
    have hsub : Integrable (fun θ : Fin D → ℝ => θ i ^ 2 * K θ - 2 * m * (θ i * K θ)) γ :=
      (i2 i).sub ((i1 i).const_mul _)
    have hsub2 : Integrable (fun θ : Fin D → ℝ => 2 * m * (θ i * K θ)) γ := (i1 i).const_mul _
    have hk2 : Integrable (fun θ : Fin D → ℝ => m ^ 2 * K θ) γ := (hKint _).const_mul _
    rw [e, integral_add hsub hk2, integral_sub (i2 i) hsub2, integral_const_mul,
      integral_const_mul, hZK]
  have per : ∀ i, posteriorMean P j s h i * posteriorMean P j s h i + posteriorCov P j s h i i =
      (∫ θ, θ i ^ 2 * K θ ∂γ) / Z := by
    intro i
    rw [hC i, hm i]
    field_simp
    ring
  have hsum : normSq (posteriorMean P j s h) + (posteriorCov P j s h).trace =
      (∑ i, ∫ θ, θ i ^ 2 * K θ ∂γ) / Z := by
    rw [Finset.sum_div, ← Finset.sum_congr rfl (fun i _ => per i), Finset.sum_add_distrib]
    rfl
  rw [hsum, hVeq, ← hZ]
  field_simp
