-- Prove2me | solution 1 for IncoherentPurity.Adaptive.uniform_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:24:36.121919+00:00
-- url     : https://prove2.me/submissions/81e087f3-4f17-4fb1-ba76-30a1de876802

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_5e.hex_81.Thm_IncoherentPurity_Adaptive_collision_statistics
import Theorems.hex_f3.hex_26.Thm_IncoherentPurity_Adaptive_haar_averages
import Theorems.hex_b2.hex_e5.Thm_IncoherentPurity_Adaptive_haar_fluctuations

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

theorem aux_uv_q_nonneg {d : ℕ} (ρ : State d) (U : Unitary d) (i : Fin d) :
    0 ≤ basisProb ρ.val U i := by
  have h : (star U.val * ρ.val * U.val).PosSemidef := by
    have := ρ.2.1.conjTranspose_mul_mul_same U.val
    simpa [Matrix.star_eq_conjTranspose] using this
  have := h.diag_nonneg (i := i)
  unfold basisProb
  exact (Complex.nonneg_iff.mp this).1

theorem aux_uv_q_sum {d : ℕ} (ρ : State d) (U : Unitary d) :
    ∑ i, basisProb ρ.val U i = 1 := by
  unfold basisProb
  have h1 : (star U.val * ρ.val * U.val).trace = 1 := by
    have : U.val * star U.val = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, this, Matrix.one_mul]
    exact ρ.2.2
  have := congrArg Complex.re h1
  simpa [Matrix.trace, Complex.re_sum] using this


theorem aux_uv_basisLaw_singleton {d : ℕ} (ρ : State d) (U : Unitary d) (i : Fin d) :
    basisLaw ρ.val U {i} = ENNReal.ofReal (basisProb ρ.val U i) := by
  classical
  simp [basisLaw, Finset.sum_apply, Measure.dirac_apply', Set.indicator]

theorem aux_uv_basisLaw_prob {d : ℕ} (ρ : State d) (U : Unitary d) :
    IsProbabilityMeasure (basisLaw ρ.val U) := by
  constructor
  rw [← Set.iUnion_of_singleton (α := Fin d) , measure_iUnion]
  · simp only [aux_uv_basisLaw_singleton, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => aux_uv_q_nonneg ρ U i), aux_uv_q_sum]
    simp
  · intro i j hij; simpa using hij
  · intro i; exact MeasurableSet.singleton i

theorem aux_uv_fixed_prob {d s : ℕ} (ρ : State d) (U : Unitary d) :
    IsProbabilityMeasure (fixedLaw ρ.val U s) := by
  have := aux_uv_basisLaw_prob ρ U
  unfold fixedLaw; infer_instance

theorem aux_uv_integral {d s : ℕ} (ρ : State d) (U : Unitary d) (f : (Fin s → Fin d) → ℝ) :
    ∫ a, f a ∂fixedLaw ρ.val U s = ∑ a, (∏ t, basisProb ρ.val U (a t)) * f a := by
  have := aux_uv_fixed_prob (s := s) ρ U
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul]
  congr 1
  have := aux_uv_basisLaw_prob ρ U
  rw [measureReal_def, fixedLaw, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [aux_uv_basisLaw_singleton, ENNReal.toReal_ofReal (aux_uv_q_nonneg ρ U _)]

theorem aux_uv_q_le_one {d : ℕ} (ρ : State d) (U : Unitary d) (i : Fin d) :
    basisProb ρ.val U i ≤ 1 := by
  rw [← aux_uv_q_sum ρ U]
  exact Finset.single_le_sum (fun j _ => aux_uv_q_nonneg ρ U j) (Finset.mem_univ i)

theorem aux_uv_w_meas {d s : ℕ} (ρ : Op d) (a : Fin s → Fin d) :
    Measurable (fun U : Unitary d => ∏ t, basisProb ρ U (a t)) := by
  have : Continuous (fun U : Unitary d => ∏ t, basisProb ρ U (a t)) := by
    unfold basisProb; fun_prop
  exact this.measurable

theorem aux_uv_w_nonneg {d s : ℕ} (ρ : State d) (U : Unitary d) (a : Fin s → Fin d) :
    0 ≤ ∏ t, basisProb ρ.val U (a t) :=
  Finset.prod_nonneg fun _ _ => aux_uv_q_nonneg ρ U _

theorem aux_uv_w_le {d s : ℕ} (ρ : State d) (U : Unitary d) (a : Fin s → Fin d) :
    ∏ t, basisProb ρ.val U (a t) ≤ 1 :=
  Finset.prod_le_one (fun _ _ => aux_uv_q_nonneg ρ U _) (fun _ _ => aux_uv_q_le_one ρ U _)

theorem aux_uv_fixed_singleton {d s : ℕ} (ρ : State d) (U : Unitary d) (a : Fin s → Fin d) :
    fixedLaw ρ.val U s {a} = ENNReal.ofReal (∏ t, basisProb ρ.val U (a t)) := by
  have := aux_uv_basisLaw_prob ρ U
  rw [fixedLaw, ← Set.univ_pi_singleton, Measure.pi_pi,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => aux_uv_q_nonneg ρ U _)]
  exact Finset.prod_congr rfl fun t _ => aux_uv_basisLaw_singleton ρ U _

theorem aux_uv_kernel_apply {d s : ℕ} (ρ : State d) (U : Unitary d)
    (S : Set (Unitary d × (Fin s → Fin d))) (hS : MeasurableSet S) :
    (fixedLaw ρ.val U s).map (fun a => (U,a)) S =
      ∑ a, ENNReal.ofReal (∏ t, basisProb ρ.val U (a t)) * S.indicator 1 (U,a) := by
  rw [Measure.map_apply measurable_prodMk_left hS]
  conv_lhs => rw [← Measure.sum_smul_dirac (fixedLaw ρ.val U s)]
  rw [Measure.sum_apply _ (measurable_prodMk_left hS), tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, aux_uv_fixed_singleton,
    Measure.dirac_apply' _ (measurable_prodMk_left hS)]
  congr 1

theorem aux_uv_kernel_meas {d s : ℕ} (ρ : State d) :
    Measurable (fun U : Unitary d => (fixedLaw ρ.val U s).map (fun a => (U,a))) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp_rw [aux_uv_kernel_apply ρ _ S hS]
  refine Finset.measurable_sum _ fun a _ => ?_
  refine (ENNReal.measurable_ofReal.comp (aux_uv_w_meas ρ.val a)).mul ?_
  exact (measurable_const.indicator hS).comp measurable_prodMk_right

theorem aux_uv_block_prob {d s : ℕ} (H : HaarBasis d) (ρ : State d) :
    IsProbabilityMeasure (blockLaw H ρ.val s) := by
  have := H.probability
  constructor
  rw [blockLaw, Measure.bind_apply MeasurableSet.univ (aux_uv_kernel_meas ρ).aemeasurable]
  have : ∀ U : Unitary d, (fixedLaw ρ.val U s).map (fun a => (U,a)) Set.univ = 1 := by
    intro U
    have := aux_uv_fixed_prob (s := s) ρ U
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]
    simp
  simp [this]

theorem aux_uv_block_snd {d s : ℕ} (H : HaarBasis d) (ρ : State d) (a : Fin s → Fin d) :
    (blockLaw H ρ.val s).real (Prod.snd ⁻¹' {a}) =
      ∫ U, ∏ t, basisProb ρ.val U (a t) ∂H.law := by
  have := H.probability
  have hS : MeasurableSet (Prod.snd ⁻¹' {a} : Set (Unitary d × (Fin s → Fin d))) :=
    measurable_snd (measurableSet_singleton a)
  rw [measureReal_def, blockLaw, Measure.bind_apply hS (aux_uv_kernel_meas ρ).aemeasurable]
  have : ∀ U : Unitary d, (fixedLaw ρ.val U s).map (fun a => (U,a)) (Prod.snd ⁻¹' {a}) =
      ENNReal.ofReal (∏ t, basisProb ρ.val U (a t)) := by
    intro U
    rw [Measure.map_apply measurable_prodMk_left hS, ← aux_uv_fixed_singleton]
    rfl
  simp_rw [this]
  have hint : Integrable (fun U => ∏ t, basisProb ρ.val U (a t)) H.law := by
    refine Integrable.of_bound (aux_uv_w_meas ρ.val a).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (aux_uv_w_nonneg ρ U a)]
    exact aux_uv_w_le ρ U a
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun U => aux_uv_w_nonneg ρ U a),
    ENNReal.toReal_ofReal (integral_nonneg fun U => aux_uv_w_nonneg ρ U a)]

theorem aux_uv_block_integral {d s : ℕ} (H : HaarBasis d) (ρ : State d)
    (F : (Fin s → Fin d) → ℝ) :
    ∫ p, F p.2 ∂blockLaw H ρ.val s = ∫ U, (∫ a, F a ∂fixedLaw ρ.val U s) ∂H.law := by
  have := H.probability
  have := aux_uv_block_prob (s := s) H ρ
  rw [← integral_map measurable_snd.aemeasurable (measurable_of_countable F).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp_rw [aux_uv_integral]
  have hint : ∀ a : Fin s → Fin d,
      Integrable (fun U => (∏ t, basisProb ρ.val U (a t)) * F a) H.law := by
    intro a
    refine Integrable.of_bound ((aux_uv_w_meas ρ.val a).mul measurable_const).aestronglyMeasurable
      |F a| (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (aux_uv_w_nonneg ρ U a)]
    exact mul_le_of_le_one_left (abs_nonneg _) (aux_uv_w_le ρ U a)
  rw [integral_finsetSum _ (fun a _ => hint a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_mul_const, smul_eq_mul, map_measureReal_apply measurable_snd
    (measurableSet_singleton a), aux_uv_block_snd]
theorem aux_uv_powerSum_conj {d : ℕ} (V : Op d) (hV : V * star V = 1) (f : Fin d → ℝ) (k : ℕ) :
    powerSum (V * diagonal (fun i => (f i : ℂ)) * star V) k = ∑ i, f i ^ k := by
  have hV' : star V * V = 1 := by
    exact mul_eq_one_comm.mp hV
  have hpow : ∀ n : ℕ, (V * diagonal (fun i => (f i : ℂ)) * star V) ^ n =
      V * diagonal (fun i => ((f i ^ n : ℝ) : ℂ)) * star V := by
    intro n
    induction n with
    | zero => simp [hV]
    | succ n ih =>
      rw [pow_succ, ih]
      calc V * diagonal (fun i => ((f i ^ n : ℝ) : ℂ)) * star V * (V * diagonal (fun i => (f i : ℂ)) * star V)
          = V * (diagonal (fun i => ((f i ^ n : ℝ) : ℂ)) * (star V * V) * diagonal (fun i => (f i : ℂ))) * star V := by
            simp only [Matrix.mul_assoc]
        _ = V * diagonal (fun i => ((f i ^ (n+1) : ℝ) : ℂ)) * star V := by
            rw [hV', Matrix.mul_one, diagonal_mul_diagonal]
            congr 3; funext i; push_cast; ring
  unfold powerSum
  rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV', Matrix.one_mul, trace_diagonal]
  simp only [Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => ?_; exact Complex.ofReal_re _

theorem aux_uv_spectral {d : ℕ} (_hd : 0 < d) (ρ : State d) :
    ∃ V : Op d, V * star V = 1 ∧ ∃ l : Fin d → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
      ρ.val = V * diagonal (fun i => (l i : ℂ)) * star V ∧
      centered ρ.val = V * diagonal (fun i => ((l i - 1 / (d:ℝ) : ℝ) : ℂ)) * star V := by
  have hH : ρ.val.IsHermitian := ρ.2.1.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Op d), ?_, hH.eigenvalues, ρ.2.1.eigenvalues_nonneg, ?_, ?_, ?_⟩
  · exact Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  · have h1 := hH.trace_eq_sum_eigenvalues
    rw [ρ.2.2] at h1
    have := congrArg Complex.re h1
    simpa [Complex.re_sum] using this.symm
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  · have hsp := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    have hV : (hH.eigenvectorUnitary : Op d) * star (hH.eigenvectorUnitary : Op d) = 1 :=
      Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    have hD : diagonal (fun i => ((hH.eigenvalues i - 1/(d:ℝ) : ℝ) : ℂ)) =
        diagonal (fun i => (hH.eigenvalues i : ℂ)) - (1/(d:ℝ)) • (1 : Op d) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal, hij]
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV,
      centered]
    congr 1

theorem aux_uv_matrix_facts {d : ℕ} (hd : 0 < d) (ρ : State d) :
    powerSum ρ.val 2 ≤ 1 ∧ 0 ≤ excess ρ.val ∧ powerSum (centered ρ.val) 3 ≤ excess ρ.val ∧
      0 ≤ powerSum (centered ρ.val) 4 ∧ powerSum (centered ρ.val) 4 ≤ (excess ρ.val)^2 := by
  obtain ⟨V, hV, l, hl0, hl1, hρ, hc⟩ := aux_uv_spectral hd ρ
  have hle : ∀ i, l i ≤ 1 := fun i => by
    rw [← hl1]; exact Finset.single_le_sum (fun j _ => hl0 j) (Finset.mem_univ i)
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hδ : ∀ i, l i - 1/(d:ℝ) ≤ 1 := fun i => by
    have : 0 < 1/(d:ℝ) := by positivity
    linarith [hle i]
  unfold excess
  rw [hc]; nth_rewrite 1 [hρ]; rw [aux_uv_powerSum_conj V hV, aux_uv_powerSum_conj V hV, aux_uv_powerSum_conj V hV,
    aux_uv_powerSum_conj V hV]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hl1]; refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [hl0 i, hle i]
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [hδ i, sq_nonneg (l i - 1/(d:ℝ))]
  · exact Finset.sum_nonneg fun i _ => by positivity
  · have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i => (l i - 1/(d:ℝ))^2) (fun i _ => sq_nonneg _)
    simpa [← pow_mul] using this

theorem aux_uv_alg (D sR x t3 t4 P2 m2 m22 m3 : ℝ) (hD : 2 ≤ D) (hs : 2 ≤ sR) (hP2 : P2 ≤ 1)
    (hx : 0 ≤ x) (ht3 : t3 ≤ x) (ht40 : 0 ≤ t4) (ht4 : t4 ≤ x^2) (hm22 : 0 ≤ m22)
    (hm2 : m2 = (1 + P2) / (D + 1))
    (hf1 : m22 - m2^2 = 2 * (D*(D+1)*t4 + (D^2+3*D+3)*x^2) / (D*(D+1)^2*(D+2)*(D+3)))
    (hf2 : m3 - m22 = (2*D*(D+3)*t3 - 2*D*t4 - (D^2+6*D+6)*x^2 + (D^2+5*D+6)*x) /
      (D*(D+1)*(D+2)*(D+3))) :
    (D+1)^2 * (2*(m2-m22)/(sR*(sR-1)) + 4*(sR-2)*(m3-m22)/(sR*(sR-1)) + m22 - m2^2) ≤
      12*D/sR^2 + 12*x/sR + 4*x^2/D := by
  have hDp : 0 < D := by linarith
  have hsp : 0 < sR := by linarith
  have hS : 0 < sR*(sR-1) := by nlinarith
  -- bound 1
  have h1 : (D+1)^2*(m2-m22) ≤ 2*(D+1) := by
    have : (D+1)^2*m2 = (D+1)*(1+P2) := by rw [hm2]; field_simp
    nlinarith
  have h2 : (D+1)^2*(m3-m22) ≤ 3*x := by
    have hN : 2*D*(D+3)*t3 - 2*D*t4 - (D^2+6*D+6)*x^2 + (D^2+5*D+6)*x ≤ (3*D+2)*(D+3)*x := by
      nlinarith [mul_le_mul_of_nonneg_left ht3 (by positivity : (0:ℝ) ≤ 2*D*(D+3)),
        mul_nonneg hDp.le ht40, mul_nonneg (by positivity : (0:ℝ) ≤ D^2+6*D+6) (sq_nonneg x)]
    rw [hf2, mul_div_assoc', div_le_iff₀ (by positivity)]
    have : (D+1)^2 * ((3*D+2)*(D+3)*x) ≤ 3*x*(D*(D+1)*(D+2)*(D+3)) := by
      have : (D+1)*(3*D+2) ≤ 3*D*(D+2) := by nlinarith
      have := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ (D+1)*(D+3)*x)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0:ℝ) ≤ (D+1)^2)]
  have h3 : (D+1)^2*(m22-m2^2) ≤ 4*x^2/D := by
    rw [hf1, mul_div_assoc', div_le_div_iff₀ (by positivity) hDp]
    have ht : D*(D+1)*t4 ≤ D*(D+1)*x^2 := mul_le_mul_of_nonneg_left ht4 (by positivity)
    have key : 2*(D*(D+1)*t4 + (D^2+3*D+3)*x^2) ≤ 4*x^2*((D+2)*(D+3)) := by nlinarith [sq_nonneg x]
    have := mul_le_mul_of_nonneg_left key (by positivity : (0:ℝ) ≤ (D+1)^2 * D)
    nlinarith
  have e1 : (D+1)^2 * (2*(m2-m22)/(sR*(sR-1))) ≤ 12*D/sR^2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hS (by positivity)]
    have : (D+1)^2 * (2*(m2-m22)) ≤ 4*(D+1) := by nlinarith
    have h4 : 4*(D+1)*sR^2 ≤ 12*D*(sR*(sR-1)) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ D-2) (by linarith : (0:ℝ) ≤ sR-2)]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg sR)]
  have e2 : (D+1)^2 * (4*(sR-2)*(m3-m22)/(sR*(sR-1))) ≤ 12*x/sR := by
    rw [mul_div_assoc', div_le_div_iff₀ hS hsp]
    have : (D+1)^2 * (4*(sR-2)*(m3-m22)) ≤ 12*(sR-2)*x := by
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 4*(sR-2))
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hsp.le, mul_nonneg hx hsp.le]
  have : (D+1)^2 * (2*(m2-m22)/(sR*(sR-1)) + 4*(sR-2)*(m3-m22)/(sR*(sR-1)) + m22 - m2^2) =
      (D+1)^2 * (2*(m2-m22)/(sR*(sR-1))) + (D+1)^2 * (4*(sR-2)*(m3-m22)/(sR*(sR-1))) +
        (D+1)^2*(m22-m2^2) := by ring
  rw [this]
  linarith

theorem aux_uv_E1 {d s : ℕ} (hd : 0 < d) (hs : 2 ≤ s) (H : HaarBasis d) (ρ : State d) :
    ∫ p, collision p.2 ∂blockLaw H ρ.val s = mu H ρ.val 2 := by
  rw [aux_uv_block_integral H ρ (fun a => collision a), mu]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => (collision_statistics hd hs ρ U).2.1)

theorem aux_uv_E2 {d s : ℕ} (hd : 0 < d) (hs : 2 ≤ s) (H : HaarBasis d) (ρ : State d) :
    ∫ p, collision p.2 ^ 2 ∂blockLaw H ρ.val s =
      2 * (mu H ρ.val 2 - mu22 H ρ.val) / ((s:ℝ) * ((s:ℝ)-1)) +
      4 * ((s:ℝ)-2) * (mu H ρ.val 3 - mu22 H ρ.val) / ((s:ℝ) * ((s:ℝ)-1)) + mu22 H ρ.val := by
  have hHF := haar_fluctuations hd H ρ
  have := H.probability
  have hQ2 : Integrable (fun U => Q ρ.val U 2) H.law := hHF.1.integrable one_le_two
  have hQ22 : Integrable (fun U => (Q ρ.val U 2)^2) H.law := hHF.1.integrable_sq
  have hQ3 : Integrable (fun U => Q ρ.val U 3) H.law := hHF.2.1
  set S : ℝ := (s:ℝ) * ((s:ℝ)-1) with hS
  rw [aux_uv_block_integral H ρ (fun a => collision a ^ 2)]
  have inner : ∀ U : Unitary d, ∫ a, collision a ^ 2 ∂fixedLaw ρ.val U s =
      (2/S) * Q ρ.val U 2 + (4*((s:ℝ)-2)/S) * Q ρ.val U 3 +
        (1 - 2/S - 4*((s:ℝ)-2)/S) * (Q ρ.val U 2)^2 := by
    intro U
    have cs := collision_statistics hd hs ρ U
    have := aux_uv_fixed_prob (s := s) ρ U
    have hv := variance_eq_sub cs.1
    rw [cs.2.2, cs.2.1] at hv
    simp only [Pi.pow_apply] at hv
    have h : ∫ a, collision a ^ 2 ∂fixedLaw ρ.val U s =
        2 * (Q ρ.val U 2 - (Q ρ.val U 2)^2) / S +
        4 * ((s:ℝ)-2) * (Q ρ.val U 3 - (Q ρ.val U 2)^2) / S + (Q ρ.val U 2)^2 := by
      linarith
    rw [h]; ring
  simp_rw [inner]
  have i1 : Integrable (fun U => 2/S * Q ρ.val U 2 + 4*((s:ℝ)-2)/S * Q ρ.val U 3) H.law :=
    (hQ2.const_mul _).add (hQ3.const_mul _)
  rw [integral_add i1 (hQ22.const_mul _),
    integral_add (hQ2.const_mul _) (hQ3.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul]
  simp only [mu, mu22]
  ring

theorem solution {d B s : ℕ} (hd : 2 ≤ d) (hB : 1 ≤ B) (hs : 2 ≤ s) (H : HaarBasis d) (ρ : State d) :
  MemLp (batchEstimate (d:=d) (B:=B) (s:=s)) 2 (batchesLaw H ρ.val B s) ∧
  variance (batchEstimate (d:=d) (B:=B) (s:=s)) (batchesLaw H ρ.val B s) ≤
    (1 / (B : ℝ)) * (12*(d : ℝ)/(s : ℝ)^2 + 12*excess ρ.val/(s : ℝ) +
      4*(excess ρ.val)^2/(d : ℝ)) := by
  have hd0 : 0 < d := by omega
  have hHA := haar_averages (B := B) (s := s) hd0 hB hs H ρ
  have hHF := haar_fluctuations hd0 H ρ
  refine ⟨hHA.2.2.1, ?_⟩
  have := H.probability
  have hbp := aux_uv_block_prob (s := s) H ρ
  set Y : Unitary d × (Fin s → Fin d) → ℝ := fun p => ((d:ℝ)+1) * collision p.2 - 1 with hYdef
  have hcm : Measurable (fun p : Unitary d × (Fin s → Fin d) => collision p.2) :=
    (measurable_of_countable (collision (d:=d) (s:=s))).comp measurable_snd
  have hcL : MemLp (fun p : Unitary d × (Fin s → Fin d) => collision p.2) 2 (blockLaw H ρ.val s) := by
    refine MemLp.of_bound hcm.aestronglyMeasurable (∑ a, |collision (d:=d) (s:=s) a|)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun a => |collision (d:=d) (s:=s) a|)
      (fun a _ => abs_nonneg _) (Finset.mem_univ p.2)
  have hYL : MemLp Y 2 (blockLaw H ρ.val s) := (hcL.const_mul _).sub (memLp_const 1)
  have hVarY : variance Y (blockLaw H ρ.val s) = ((d:ℝ)+1)^2 *
      (∫ p, collision p.2 ^ 2 ∂blockLaw H ρ.val s - (∫ p, collision p.2 ∂blockLaw H ρ.val s)^2) := by
    rw [hYdef, variance_sub_const (hcm.const_mul _).aestronglyMeasurable,
      variance_const_mul, variance_eq_sub hcL]
    simp only [Pi.pow_apply]
  have hbatch : batchEstimate (d:=d) (B:=B) (s:=s) = fun a => (1/(B:ℝ)) *
      (∑ b : Fin B, fun ω : Fin B → Unitary d × (Fin s → Fin d) => Y (ω b)) a := by
    funext a; simp only [batchEstimate, Finset.sum_apply, hYdef]; ring
  rw [hbatch, variance_const_mul, batchesLaw, variance_sum_pi (fun _ => hYL), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hVarY, aux_uv_E1 hd0 hs, aux_uv_E2 hd0 hs]
  obtain ⟨hP2, hx, ht3, ht40, ht4⟩ := aux_uv_matrix_facts hd0 ρ
  have hm22 : 0 ≤ mu22 H ρ.val := integral_nonneg fun U => sq_nonneg _
  have key := aux_uv_alg (d:ℝ) (s:ℝ) (excess ρ.val) (powerSum (centered ρ.val) 3)
    (powerSum (centered ρ.val) 4) (powerSum ρ.val 2) (mu H ρ.val 2) (mu22 H ρ.val) (mu H ρ.val 3)
    (by exact_mod_cast hd) (by exact_mod_cast hs) hP2 hx ht3 ht40 ht4 hm22 hHA.1 hHF.2.2.1 hHF.2.2.2
  have hBpos : (0:ℝ) < B := by exact_mod_cast hB
  have : (1 / (B:ℝ))^2 * ((B:ℝ) * (((d:ℝ)+1)^2 *
      (2 * (mu H ρ.val 2 - mu22 H ρ.val) / ((s:ℝ) * ((s:ℝ)-1)) +
      4 * ((s:ℝ)-2) * (mu H ρ.val 3 - mu22 H ρ.val) / ((s:ℝ) * ((s:ℝ)-1)) + mu22 H ρ.val -
      (mu H ρ.val 2)^2))) = (1 / (B:ℝ)) * (((d:ℝ)+1)^2 *
      (2 * (mu H ρ.val 2 - mu22 H ρ.val) / ((s:ℝ) * ((s:ℝ)-1)) +
      4 * ((s:ℝ)-2) * (mu H ρ.val 3 - mu22 H ρ.val) / ((s:ℝ) * ((s:ℝ)-1)) + mu22 H ρ.val -
      (mu H ρ.val 2)^2)) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left key (by positivity)
