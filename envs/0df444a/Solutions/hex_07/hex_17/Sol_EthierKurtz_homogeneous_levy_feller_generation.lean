-- Prove2me | solution 1 for EthierKurtz.homogeneous_levy_feller_generation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:50:51.940224+00:00
-- url     : https://prove2.me/submissions/d2de92ca-6698-4bdc-8bce-21f3f79a026d

import Definitions.hex_1d.hex_cf.Def_EthierKurtz_IsStronglyContinuousContractionSemigroup
import Definitions.hex_c7.hex_0c.Def_EthierKurtz_boundedPointwiseClosure
import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_bf.hex_6e.Def_EthierKurtz_homogeneousLevyGraph
import Mathlib

section ModLaw
set_option linter.unusedSectionVars false

open MeasureTheory Filter Complex ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace Nat Matrix

namespace LevyFeller

section CP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- convolution powers -/
noncomputable def cpow (m : Measure E) : ℕ → Measure E
  | 0 => Measure.dirac 0
  | n + 1 => m ∗ cpow m n

instance cpow_finite (m : Measure E) [IsFiniteMeasure m] (n : ℕ) : IsFiniteMeasure (cpow m n) := by
  induction n with
  | zero => simp only [cpow]; infer_instance
  | succ n ih => simp only [cpow]; infer_instance

lemma charFun_cpow (m : Measure E) [IsFiniteMeasure m] (n : ℕ) (t : E) :
    charFun (cpow m n) t = (charFun m t) ^ n := by
  induction n with
  | zero => simp [cpow, charFun_dirac]
  | succ n ih => simp only [cpow]; rw [charFun_conv, ih, pow_succ, mul_comm]

lemma real_cpow (m : Measure E) [IsFiniteMeasure m] (n : ℕ) :
    (cpow m n).real Set.univ = (m.real Set.univ) ^ n := by
  have h := charFun_cpow m n 0
  rw [charFun_zero, charFun_zero] at h
  exact_mod_cast h


/-- the unnormalized exponential series measure -/
noncomputable def expSum (m : Measure E) : Measure E :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal (1 / (n ! : ℝ)) • cpow m n)

lemma expSum_univ (m : Measure E) [IsFiniteMeasure m] :
    expSum m Set.univ = ENNReal.ofReal (Real.exp (m.real Set.univ)) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (m.real Set.univ)
  rw [← Real.exp_eq_exp_ℝ] at hs
  rw [expSum, Measure.sum_apply _ MeasurableSet.univ, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  congr 1; ext n
  rw [Measure.smul_apply, smul_eq_mul, ← ofReal_measureReal (measure_ne_top _ _), real_cpow,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

instance expSum_finite (m : Measure E) [IsFiniteMeasure m] : IsFiniteMeasure (expSum m) :=
  ⟨by rw [expSum_univ]; exact ENNReal.ofReal_lt_top⟩

lemma charFun_expSum (m : Measure E) [IsFiniteMeasure m] (t : E) :
    charFun (expSum m) t = Complex.exp (charFun m t) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (charFun m t)
  rw [← Complex.exp_eq_exp_ℂ] at hs
  rw [charFun_apply, expSum, integral_sum_measure, ← hs.tsum_eq]
  · congr 1; ext n
    rw [integral_smul_measure, ← charFun_apply, charFun_cpow, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul]
    push_cast; ring
  · have : Integrable (fun x : E => Complex.exp (⟪x, t⟫ * I)) (expSum m) := by
      refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    exact this

/-- compound Poisson law with Lévy measure `m` -/
noncomputable def cp (m : Measure E) : Measure E :=
  ENNReal.ofReal (Real.exp (-(m.real Set.univ))) • expSum m

instance cp_prob (m : Measure E) [IsFiniteMeasure m] : IsProbabilityMeasure (cp m) := by
  constructor
  rw [cp, Measure.smul_apply, expSum_univ, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_add]
  simp

lemma charFun_cp (m : Measure E) [IsFiniteMeasure m] (t : E) :
    charFun (cp m) t = Complex.exp (charFun m t - m.real Set.univ) := by
  rw [cp, charFun_apply, integral_smul_measure, ← charFun_apply, charFun_expSum,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul, sub_eq_add_neg, Complex.exp_add,
    mul_comm]
  congr 1
  rw [Complex.ofReal_exp]; push_cast; rfl


end CP

section JB

lemma norm_exp_sub_one_sub_le_sq (x : ℝ) :
    ‖Complex.exp (x * I) - 1 - x * I‖ ≤ 3 * x ^ 2 := by
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 : ‖(x * I : ℂ)‖ ≤ 1 := by simpa using hx
    have := Complex.norm_exp_sub_one_sub_id_le h1
    have h2 : ‖(x * I : ℂ)‖ ^ 2 = x ^ 2 := by simp [sq_abs]
    nlinarith [sq_nonneg x]
  · calc ‖Complex.exp (x * I) - 1 - x * I‖ ≤ ‖Complex.exp (x * I)‖ + ‖(1 : ℂ)‖ + ‖(x * I : ℂ)‖ :=
          norm_sub_le_of_le (norm_sub_le _ _) le_rfl
      _ = 2 + |x| := by rw [Complex.norm_exp_ofReal_mul_I]; simp; ring
      _ ≤ 3 * x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- the compensated Lévy integrand -/
noncomputable def jumpIntegrand (ξ y : E) : ℂ :=
  Complex.exp (⟪y, ξ⟫ * I) - 1 - ((⟪y, ξ⟫ / (1 + ‖y‖ ^ 2) : ℝ) : ℂ) * I

lemma norm_jumpIntegrand_le (ξ y : E) :
    ‖jumpIntegrand ξ y‖ ≤ (6 * ‖ξ‖ ^ 2 + 2 * ‖ξ‖ + 4) * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
  set s := ⟪y, ξ⟫ with hs
  set r := ‖y‖ with hr
  have hsr : |s| ≤ r * ‖ξ‖ := abs_real_inner_le_norm y ξ
  have hr0 : 0 ≤ r := norm_nonneg _
  have hd : 0 < 1 + r ^ 2 := by positivity
  have hξ : 0 ≤ ‖ξ‖ := norm_nonneg _
  rcases le_or_gt r 1 with h1 | h1
  · have e : jumpIntegrand ξ y = (Complex.exp (s * I) - 1 - s * I) +
        ((s * r ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) * I := by
      simp only [jumpIntegrand, ← hs, ← hr]
      have : (s : ℂ) * I = ((s / (1 + r ^ 2) : ℝ) : ℂ) * I + ((s * r ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) * I := by
        have hd' : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd.ne'
        rw [← add_mul]; congr 1; push_cast; field_simp
      rw [this]; ring
    rw [e]
    have a1 := norm_exp_sub_one_sub_le_sq s
    have a2 : ‖((s * r ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) * I‖ ≤ ‖ξ‖ * r ^ 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_mul, abs_of_pos hd, abs_of_nonneg (sq_nonneg r), div_le_iff₀ hd]
      have : |s| ≤ ‖ξ‖ := by nlinarith
      nlinarith [sq_nonneg r, mul_nonneg hξ (sq_nonneg r)]
    have hs2 : s ^ 2 ≤ ‖ξ‖ ^ 2 * r ^ 2 := by
      rw [← sq_abs]; calc |s| ^ 2 ≤ (r * ‖ξ‖) ^ 2 := by gcongr
        _ = _ := by ring
    have hw : r ^ 2 ≤ 2 * (r ^ 2 / (1 + r ^ 2)) := by
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      rw [mul_div_assoc', le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg r)]
    calc _ ≤ ‖Complex.exp (s * I) - 1 - s * I‖ + ‖((s * r ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) * I‖ :=
          norm_add_le _ _
      _ ≤ 3 * (‖ξ‖ ^ 2 * r ^ 2) + ‖ξ‖ * r ^ 2 := by nlinarith
      _ = (3 * ‖ξ‖ ^ 2 + ‖ξ‖) * r ^ 2 := by ring
      _ ≤ (3 * ‖ξ‖ ^ 2 + ‖ξ‖) * (2 * (r ^ 2 / (1 + r ^ 2))) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ r ^ 2 / (1 + r ^ 2) := by positivity
        nlinarith
  · have hw : (1 : ℝ) / 2 ≤ r ^ 2 / (1 + r ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) hd]; nlinarith
    have b1 : ‖((s / (1 + r ^ 2) : ℝ) : ℂ) * I‖ ≤ ‖ξ‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos hd, div_le_iff₀ hd]
      nlinarith [sq_nonneg (r - 1)]
    calc ‖jumpIntegrand ξ y‖ ≤ ‖Complex.exp (s * I)‖ + ‖(1 : ℂ)‖ +
          ‖((s / (1 + r ^ 2) : ℝ) : ℂ) * I‖ := norm_sub_le_of_le (norm_sub_le _ _) le_rfl
      _ ≤ 2 + ‖ξ‖ := by rw [Complex.norm_exp_ofReal_mul_I]; simp only [norm_one]; linarith
      _ ≤ (6 * ‖ξ‖ ^ 2 + 2 * ‖ξ‖ + 4) * (1 / 2) := by nlinarith [sq_nonneg ‖ξ‖]
      _ ≤ _ := by gcongr

end JB

section Exist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- the Lévy weight -/
noncomputable def wt (y : E) : ℝ := ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)

lemma wt_nonneg (y : E) : 0 ≤ wt y := by unfold wt; positivity

lemma wt_mono {y z : E} (h : ‖y‖ ≤ ‖z‖) : wt y ≤ wt z := by
  unfold wt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
  nlinarith

/-- the jump exponent -/
noncomputable def psiJ (μ : Measure E) (ξ : E) : ℂ := ∫ y, jumpIntegrand ξ y ∂μ

lemma jumpIntegrand_continuous (y : E) : Continuous (fun ξ : E => jumpIntegrand ξ y) := by
  unfold jumpIntegrand; fun_prop

lemma jumpIntegrand_meas (ξ : E) : Measurable (fun y : E => jumpIntegrand ξ y) := by
  unfold jumpIntegrand; fun_prop

lemma jumpIntegrand_zero (ξ : E) : jumpIntegrand ξ (0 : E) = 0 := by
  simp [jumpIntegrand]

lemma integrable_jumpIntegrand (μ : Measure E) (hμ : Integrable wt μ) (ξ : E) :
    Integrable (fun y => jumpIntegrand ξ y) μ :=
  Integrable.mono' (hμ.const_mul (6 * ‖ξ‖ ^ 2 + 2 * ‖ξ‖ + 4))
    (jumpIntegrand_meas ξ).aestronglyMeasurable
    (ae_of_all _ fun y => norm_jumpIntegrand_le ξ y)

lemma psiJ_continuous (μ : Measure E) (hμ : Integrable wt μ) : Continuous (psiJ μ) := by
  rw [continuous_iff_continuousAt]
  intro ξ0
  refine continuousAt_of_dominated (bound := fun y => (6 * (‖ξ0‖ + 1) ^ 2 + 2 * (‖ξ0‖ + 1) + 4) * wt y)
    (Eventually.of_forall fun ξ => (jumpIntegrand_meas ξ).aestronglyMeasurable) ?_
    (hμ.const_mul _) (ae_of_all _ fun y => (jumpIntegrand_continuous y).continuousAt)
  filter_upwards [Metric.ball_mem_nhds ξ0 zero_lt_one] with ξ hξ
  refine ae_of_all _ fun y => (norm_jumpIntegrand_le ξ y).trans ?_
  have h1 : ‖ξ‖ ≤ ‖ξ0‖ + 1 := by
    have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hξ); linarith
  gcongr
  exact le_rfl


lemma wt_ge_of_le {r : ℝ} (hr : 0 ≤ r) {y : E} (h : r ≤ ‖y‖) : r ^ 2 / (1 + r ^ 2) ≤ wt y := by
  unfold wt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : r ^ 2 ≤ ‖y‖ ^ 2 := by gcongr
  nlinarith

/-- the truncation set -/
def tset (n : ℕ) : Set E := {y | 1 / ((n : ℝ) + 1) < ‖y‖}

lemma tset_meas (n : ℕ) : MeasurableSet (tset (E := E) n) :=
  measurableSet_lt measurable_const measurable_norm

lemma trunc_finite (μ : Measure E) (hμ : Integrable wt μ) (n : ℕ) :
    IsFiniteMeasure (μ.restrict (tset n)) := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  set r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by positivity
  have hε : 0 < r ^ 2 / (1 + r ^ 2) := by positivity
  refine lt_of_le_of_lt (measure_mono ?_) (hμ.measure_norm_ge_lt_top hε)
  intro y hy
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (wt_nonneg y)]
  exact wt_ge_of_le hr.le (le_of_lt hy)

lemma sigmaFinite_restrict_ne (μ : Measure E) (hμ : Integrable wt μ) :
    SigmaFinite (μ.restrict ({0}ᶜ : Set E)) := by
  refine Measure.sigmaFinite_of_countable (S := insert {0} (Set.range (tset (E := E))))
    ((Set.countable_range _).insert _) ?_ ?_
  · intro s hs
    rcases hs with rfl | ⟨n, rfl⟩
    · rw [Measure.restrict_apply (measurableSet_singleton 0)]
      simp
    · haveI := trunc_finite μ hμ n
      rw [Measure.restrict_apply (tset_meas n)]
      calc μ (tset n ∩ {0}ᶜ) ≤ μ (tset n) := measure_mono Set.inter_subset_left
        _ = (μ.restrict (tset n)) Set.univ := by rw [Measure.restrict_apply_univ]
        _ < ⊤ := measure_lt_top _ _
  · ext y
    simp only [Set.sUnion_insert, Set.mem_union, Set.mem_singleton_iff, Set.mem_sUnion,
      Set.mem_range, Set.mem_univ, iff_true]
    rcases eq_or_ne y 0 with h | h
    · left; exact h
    · right
      have hpos : 0 < ‖y‖ := norm_pos_iff.2 h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨tset n, ⟨n, rfl⟩, hn⟩

/-- compensating drift -/
noncomputable def cvec (ν : Measure E) : E := ∫ y, (1 / (1 + ‖y‖ ^ 2)) • y ∂ν

lemma integrable_cfun (ν : Measure E) [IsFiniteMeasure ν] :
    Integrable (fun y : E => (1 / (1 + ‖y‖ ^ 2)) • y) ν := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y]

lemma psiJ_finite (ν : Measure E) [IsFiniteMeasure ν] (ξ : E) :
    psiJ ν ξ = charFun ν ξ - ν.real Set.univ + ((⟪-cvec ν, ξ⟫ : ℝ) : ℂ) * I := by
  have h1 : Integrable (fun y : E => Complex.exp (⟪y, ξ⟫ * I)) ν :=
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun y => by
      rw [Complex.norm_exp_ofReal_mul_I])
  have h3 : Integrable (fun y : E => (⟪y, ξ⟫ / (1 + ‖y‖ ^ 2) : ℝ)) ν := by
    have := (integrable_cfun ν).inner_const (𝕜 := ℝ) ξ
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [real_inner_smul_left]; ring
  have h3c : Integrable (fun y : E => ((⟪y, ξ⟫ / (1 + ‖y‖ ^ 2) : ℝ) : ℂ) * I) ν :=
    (h3.ofReal (𝕜 := ℂ)).mul_const _
  have key : ∫ y, (⟪y, ξ⟫ / (1 + ‖y‖ ^ 2) : ℝ) ∂ν = ⟪cvec ν, ξ⟫ := by
    rw [cvec, real_inner_comm, ← integral_inner (integrable_cfun ν)]
    congr 1; ext y
    rw [real_inner_smul_right, real_inner_comm]; ring
  have hA : Integrable (fun y : E => Complex.exp (⟪y, ξ⟫ * I) - 1) ν := h1.sub (integrable_const _)
  unfold psiJ jumpIntegrand
  rw [integral_sub hA h3c, integral_sub h1 (integrable_const _),
    integral_mul_const, integral_complex_ofReal, key, ← charFun_apply, integral_const]
  simp [inner_neg_left, Measure.real]
  ring


/-- truncated approximating laws -/
noncomputable def approxLaw (μ : Measure E) (hμ : Integrable wt μ) (n : ℕ) : ProbabilityMeasure E :=
  haveI := trunc_finite μ hμ n
  ⟨(cp (μ.restrict (tset n))).map (· + (-cvec (μ.restrict (tset n)))),
    Measure.isProbabilityMeasure_map (by fun_prop)⟩

lemma charFun_approxLaw (μ : Measure E) (hμ : Integrable wt μ) (n : ℕ) (ξ : E) :
    charFun (approxLaw μ hμ n : Measure E) ξ = Complex.exp (psiJ (μ.restrict (tset n)) ξ) := by
  haveI := trunc_finite μ hμ n
  simp only [approxLaw, ProbabilityMeasure.coe_mk]
  rw [charFun_map_add_const, charFun_cp, psiJ_finite, ← Complex.exp_add]

lemma tendsto_psiJ_trunc (μ : Measure E) (hμ : Integrable wt μ) (ξ : E) :
    Tendsto (fun n : ℕ => psiJ (μ.restrict (tset n)) ξ) atTop (𝓝 (psiJ μ ξ)) := by
  have heq : ∀ n : ℕ, psiJ (μ.restrict (tset n)) ξ =
      ∫ y, (tset n).indicator (fun y => jumpIntegrand ξ y) y ∂μ := fun n => by
    rw [psiJ, integral_indicator (tset_meas n)]
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence
    (fun y => (6 * ‖ξ‖ ^ 2 + 2 * ‖ξ‖ + 4) * wt y)
    (fun n => ((jumpIntegrand_meas ξ).indicator (tset_meas n)).aestronglyMeasurable)
    (hμ.const_mul _) (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · rw [norm_indicator_eq_indicator_norm]
    refine (Set.indicator_le_self' (fun _ _ => norm_nonneg _) y).trans ?_
    exact norm_jumpIntegrand_le ξ y
  · rcases eq_or_ne y 0 with rfl | hy
    · have : ∀ n : ℕ, (tset n).indicator (fun y => jumpIntegrand ξ y) (0 : E) = 0 := fun n => by
        by_cases h : (0 : E) ∈ tset n
        · rw [Set.indicator_of_mem h, jumpIntegrand_zero]
        · rw [Set.indicator_of_notMem h]
      simp only [this, jumpIntegrand_zero]; exact tendsto_const_nhds
    · have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
      refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ‖y‖ := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos)
        exact this
      filter_upwards [this] with n hn
      rw [Set.indicator_of_mem (show y ∈ tset n from hn)]

/-- Existence of the infinitely divisible law with jump exponent `psiJ μ`. -/
theorem exists_jump_law (μ : Measure E) (hμ : Integrable wt μ) :
    ∃ P : ProbabilityMeasure E, ∀ ξ, charFun (P : Measure E) ξ = Complex.exp (psiJ μ ξ) := by
  set Q := approxLaw μ hμ
  have hlim : ∀ ξ, Tendsto (fun n => charFun (Q n : Measure E) ξ) atTop
      (𝓝 (Complex.exp (psiJ μ ξ))) := fun ξ => by
    simp_rw [Q, charFun_approxLaw]
    exact (Complex.continuous_exp.tendsto _).comp (tendsto_psiJ_trunc μ hμ ξ)
  have htight : IsTightMeasureSet (Set.range fun n => (Q n : Measure E)) :=
    isTightMeasureSet_of_tendsto_charFun
      ((Complex.continuous_exp.comp (psiJ_continuous μ hμ)).continuousAt) hlim
  have hcomp : IsCompact (closure (Set.range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext m; simp
  obtain ⟨P, -, hP⟩ := hcomp.exists_clusterPt (f := map Q atTop)
    (by rw [le_principal_iff, mem_map]; exact Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨P, fun ξ => ?_⟩
  have hcont : Continuous (fun R : ProbabilityMeasure E => charFun (R : Measure E) ξ) := by
    rw [continuous_iff_continuousAt]
    intro R
    have := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ
      (μs := fun R : ProbabilityMeasure E => R) (F := 𝓝 R) (μ := R)).1 tendsto_id (BoundedContinuousFunction.innerProbChar ξ)
    simpa [ContinuousAt, ← charFun_eq_integral_innerProbChar] using this
  have h1 : MapClusterPt (charFun (P : Measure E) ξ) atTop (fun n => charFun (Q n : Measure E) ξ) :=
    (hP.map hcont.continuousAt (tendsto_map)).mono (by rw [map_map]; rfl)
  have h2 : ClusterPt (charFun (P : Measure E) ξ) (𝓝 (Complex.exp (psiJ μ ξ))) :=
    ClusterPt.mono h1 (hlim ξ)
  exact (t2_iff_nhds.mp inferInstance) h2

end Exist

section Euclid

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- matrix of a linear map in the standard basis -/
noncomputable def matOf (a : E →L[ℝ] E) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (a (EuclideanSpace.single j 1)) i

lemma mulVec_matOf (a : E →L[ℝ] E) (x : E) : matOf a *ᵥ (x : Fin d → ℝ) = (a x : Fin d → ℝ) := by
  ext i
  have hx : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hx]
  simp [matOf, Matrix.mulVec, dotProduct, map_sum, map_smul, mul_comm]

lemma dot_matOf (a : E →L[ℝ] E) (x : E) :
    (x : Fin d → ℝ) ⬝ᵥ (matOf a *ᵥ (x : Fin d → ℝ)) = ⟪x, a x⟫ := by
  rw [mulVec_matOf]
  simp [dotProduct, PiLp.inner_apply, mul_comm]

lemma posSemidef_matOf (a : E →L[ℝ] E) (hsym : ∀ u v, ⟪a u, v⟫ = ⟪u, a v⟫)
    (hnonneg : ∀ u, 0 ≤ ⟪u, a u⟫) : (matOf a).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, matOf, Matrix.of_apply, star_trivial]
    have := hsym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at this
    linarith
  · have := dot_matOf a (WithLp.toLp 2 x)
    simp only [star_trivial] at *
    rw [this]; exact hnonneg _

theorem exists_gauss_law (a : E →L[ℝ] E) (hsym : ∀ u v, ⟪a u, v⟫ = ⟪u, a v⟫)
    (hnonneg : ∀ u, 0 ≤ ⟪u, a u⟫) (b : E) :
    ∃ G : ProbabilityMeasure E, ∀ ξ, charFun (G : Measure E) ξ =
      Complex.exp (((⟪b, ξ⟫ : ℝ) : ℂ) * I - ((⟪ξ, a ξ⟫ / 2 : ℝ) : ℂ)) := by
  refine ⟨⟨multivariateGaussian b (matOf a), inferInstance⟩, fun ξ => ?_⟩
  simp only [ProbabilityMeasure.coe_mk]
  rw [charFun_multivariateGaussian (posSemidef_matOf a hsym hnonneg), dot_matOf, real_inner_comm]
  push_cast; ring_nf


/-- the full Lévy exponent -/
noncomputable def psi (a : E →L[ℝ] E) (b : E) (μ : Measure E) (ξ : E) : ℂ :=
  ((⟪b, ξ⟫ : ℝ) : ℂ) * I - ((⟪ξ, a ξ⟫ / 2 : ℝ) : ℂ) + psiJ μ ξ

lemma psiJ_smul (μ : Measure E) (t : ℝ) (ht : 0 ≤ t) (ξ : E) :
    psiJ ((ENNReal.ofReal t) • μ) ξ = t * psiJ μ ξ := by
  rw [psiJ, psiJ, integral_smul_measure, ENNReal.toReal_ofReal ht, Complex.real_smul]

theorem exists_levy_law (a : E →L[ℝ] E) (hsym : ∀ u v, ⟪a u, v⟫ = ⟪u, a v⟫)
    (hnonneg : ∀ u, 0 ≤ ⟪u, a u⟫) (b : E) (μ : Measure E) (hμ : Integrable wt μ)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ P : ProbabilityMeasure E, ∀ ξ, charFun (P : Measure E) ξ = Complex.exp (t * psi a b μ ξ) := by
  obtain ⟨G, hG⟩ := exists_gauss_law (t • a) (fun u v => by
      simp [inner_smul_left, inner_smul_right, hsym])
    (fun u => by simpa [inner_smul_right] using mul_nonneg ht (hnonneg u)) (t • b)
  obtain ⟨J, hJ⟩ := exists_jump_law ((ENNReal.ofReal t) • μ)
    (hμ.smul_measure ENNReal.ofReal_ne_top)
  refine ⟨⟨(G : Measure E) ∗ (J : Measure E), inferInstance⟩, fun ξ => ?_⟩
  simp only [ProbabilityMeasure.coe_mk]
  rw [charFun_conv, hG, hJ, psiJ_smul μ t ht, ← Complex.exp_add, psi]
  congr 1
  simp only [ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  push_cast; ring

end Euclid

end LevyFeller

end ModLaw


section ModSemi

set_option linter.unusedSectionVars false
open MeasureTheory Filter Complex ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace Nat ZeroAtInfty

namespace LevyFeller

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

lemma c0_bound (f : C₀(E, ℝ)) (x : E) : ‖f x‖ ≤ ‖f‖ := by
  have := f.toBCF.norm_coe_le_norm x
  rwa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at this

/-- convolution operator by a probability measure, as a function -/
noncomputable def convFun (P : Measure E) (f : E → ℝ) (x : E) : ℝ := ∫ y, f (x + y) ∂P

lemma convFun_continuous (P : Measure E) [IsProbabilityMeasure P] (f : C₀(E, ℝ)) :
    Continuous (convFun P f) := by
  refine continuous_of_dominated (bound := fun _ => ‖f‖) (fun x => ?_) (fun x => ae_of_all _ fun y => ?_)
    (integrable_const _) (ae_of_all _ fun y => ?_)
  · exact (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · exact c0_bound f _
  · exact f.continuous.comp (continuous_id.add continuous_const)

lemma convFun_tendsto (P : Measure E) [IsProbabilityMeasure P] (f : C₀(E, ℝ)) :
    Tendsto (convFun P f) (cocompact E) (𝓝 0) := by
  have : IsCountablyGenerated (cocompact E) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]; infer_instance
  have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂P := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖) ?_ ?_
    (integrable_const _) (ae_of_all _ fun y => ?_)
  · exact Eventually.of_forall fun x =>
      (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => ae_of_all _ fun y =>
      c0_bound f _
  · have h1 : Tendsto (fun x : E => x + y) (cocompact E) (cocompact E) :=
      (Homeomorph.addRight y).isClosedEmbedding.tendsto_cocompact
    exact (ZeroAtInftyContinuousMapClass.zero_at_infty f).comp h1

/-- the convolution operator as an element of `C₀` -/
noncomputable def convC0 (P : Measure E) [IsProbabilityMeasure P] (f : C₀(E, ℝ)) : C₀(E, ℝ) :=
  ⟨⟨convFun P f, convFun_continuous P f⟩, convFun_tendsto P f⟩

lemma convC0_apply (P : Measure E) [IsProbabilityMeasure P] (f : C₀(E, ℝ)) (x : E) :
    convC0 P f x = ∫ y, f (x + y) ∂P := rfl

lemma integrable_shift (P : Measure E) [IsProbabilityMeasure P] (f : C₀(E, ℝ)) (x : E) :
    Integrable (fun y => f (x + y)) P :=
  Integrable.of_bound (C := ‖f‖)
    (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun y => c0_bound f _)

/-- the convolution operator as a continuous linear map -/
noncomputable def convCLM (P : Measure E) [IsProbabilityMeasure P] : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ) :=
  LinearMap.mkContinuous
    { toFun := convC0 P
      map_add' := fun f g => by
        ext x
        simp only [convC0_apply, ZeroAtInftyContinuousMap.add_apply]
        exact integral_add (integrable_shift P f x) (integrable_shift P g x)
      map_smul' := fun c f => by
        ext x
        simp only [convC0_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
    1 (fun f => by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_
      change ‖∫ y, f (x + y) ∂P‖ ≤ ‖f‖
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (integrable_shift P f x).norm (integrable_const ‖f‖) fun y => ?_).trans
        (by simp)
      exact c0_bound f _)

lemma convCLM_apply (P : Measure E) [IsProbabilityMeasure P] (f : C₀(E, ℝ)) (x : E) :
    convCLM P f x = ∫ y, f (x + y) ∂P := rfl

lemma norm_convCLM_le (P : Measure E) [IsProbabilityMeasure P] : ‖convCLM P‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _


/-- bundled Lévy data -/
structure LevyData (d : ℕ) where
  a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  b : EuclideanSpace ℝ (Fin d)
  μ : Measure (EuclideanSpace ℝ (Fin d))
  hsym : ∀ u v, ⟪a u, v⟫ = ⟪u, a v⟫
  hnonneg : ∀ u, 0 ≤ ⟪u, a u⟫
  hμ : Integrable wt μ
  hsf : SFinite μ

attribute [instance] LevyData.hsf

namespace LevyData

variable (D : LevyData d)

/-- the law at time `t` -/
noncomputable def lawAt (t : ℝ) : ProbabilityMeasure E :=
  Classical.choose (exists_levy_law D.a D.hsym D.hnonneg D.b D.μ D.hμ (max t 0) (le_max_right _ _))

lemma charFun_lawAt (t : ℝ) (ξ : E) :
    charFun (D.lawAt t : Measure E) ξ = Complex.exp (max t 0 * psi D.a D.b D.μ ξ) :=
  Classical.choose_spec (exists_levy_law D.a D.hsym D.hnonneg D.b D.μ D.hμ (max t 0)
    (le_max_right _ _)) ξ

lemma lawAt_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (D.lawAt (s + t) : Measure E) = (D.lawAt s : Measure E) ∗ (D.lawAt t : Measure E) := by
  apply Measure.ext_of_charFun
  ext ξ
  rw [charFun_conv, charFun_lawAt, charFun_lawAt, charFun_lawAt, ← Complex.exp_add,
    max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
  push_cast; ring_nf

lemma lawAt_zero : (D.lawAt 0 : Measure E) = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  ext ξ
  rw [charFun_lawAt, charFun_dirac]
  simp

/-- the Lévy semigroup on `C₀` -/
noncomputable def T (t : ℝ) : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ) := convCLM (D.lawAt t : Measure E)

lemma T_apply (t : ℝ) (f : C₀(E, ℝ)) (x : E) : D.T t f x = ∫ y, f (x + y) ∂(D.lawAt t : Measure E) :=
  rfl

lemma T_zero : D.T 0 = ContinuousLinearMap.id ℝ _ := by
  ext f x
  rw [T_apply, lawAt_zero, integral_dirac]
  simp

lemma T_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : D.T (s + t) = (D.T s).comp (D.T t) := by
  ext f x
  rw [ContinuousLinearMap.comp_apply, T_apply, T_apply, lawAt_add D hs ht, integral_conv]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [T_apply, add_assoc]
  · exact integrable_shift _ f x

lemma tendsto_lawAt :
    Tendsto D.lawAt (𝓝[>] (0 : ℝ)) (𝓝 ⟨Measure.dirac 0, inferInstance⟩) := by
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro ξ
  simp only [Function.comp_apply, ProbabilityMeasure.coe_mk, charFun_dirac, inner_zero_left]
  rw [show cexp (((0 : ℝ) : ℂ) * I) = Complex.exp (0 * psi D.a D.b D.μ ξ) by simp]
  simp_rw [charFun_lawAt]
  refine (Complex.continuous_exp.tendsto _).comp (Tendsto.mul_const _ ?_)
  have h1 : Tendsto u atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hu
  have h2 : Tendsto (fun n => max (u n) 0) atTop (𝓝 (max 0 0)) :=
    h1.max tendsto_const_nhds
  have h3 := (Complex.continuous_ofReal.tendsto _).comp h2
  simp only [max_self, Complex.ofReal_zero] at h3
  exact h3

lemma c0_norm_le (h : C₀(E, ℝ)) {C : ℝ} (hC : 0 ≤ C) (hx : ∀ x, ‖h x‖ ≤ C) : ‖h‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 hx

lemma T_strongCont (f : C₀(E, ℝ)) : Tendsto (fun t => D.T t f) (𝓝[>] (0 : ℝ)) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.1 (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 4) (by positivity)
  let g : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y => min 1 (‖y‖ / δ), by fun_prop⟩ 1 (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 : 0 ≤ min 1 (‖x‖ / δ) := le_min zero_le_one (by positivity)
      have h2 : 0 ≤ min 1 (‖y‖ / δ) := le_min zero_le_one (by positivity)
      rw [abs_le]; constructor <;> linarith [min_le_left 1 (‖x‖ / δ), min_le_left 1 (‖y‖ / δ)])
  have hg : ∀ y, g y = min 1 (‖y‖ / δ) := fun y => rfl
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 D.tendsto_lawAt) g
  simp only [ProbabilityMeasure.coe_mk, integral_dirac, hg, norm_zero, zero_div,
    min_eq_right zero_le_one] at hlim
  have hη : 0 < ε / (4 * (‖f‖ + 1)) := by positivity
  filter_upwards [(hlim.eventually (gt_mem_nhds hη))] with t ht
  rw [dist_eq_norm]
  have hfn := norm_nonneg f
  refine lt_of_le_of_lt (c0_norm_le _ (by positivity : (0:ℝ) ≤ 3 * ε / 4) fun x => ?_) (by linarith)
  have hpt : ∀ y, ‖f (x + y) - f x‖ ≤ ε / 4 + 2 * ‖f‖ * g y := by
    intro y
    rw [hg]
    by_cases hy : ‖y‖ < δ
    · have := hδf (show dist (x + y) x < δ by simpa [dist_eq_norm] using hy)
      rw [dist_eq_norm] at this
      have : 0 ≤ 2 * ‖f‖ * min 1 (‖y‖ / δ) := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
      linarith
    · have h1 : min 1 (‖y‖ / δ) = 1 := min_eq_left (by rw [le_div_iff₀ hδ]; linarith)
      rw [h1]
      calc ‖f (x + y) - f x‖ ≤ ‖f (x + y)‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (c0_bound f _) (c0_bound f _)
        _ ≤ _ := by linarith
  have hint : Integrable (fun y => ε / 4 + 2 * ‖f‖ * g y) (D.lawAt t : Measure E) :=
    (integrable_const _).add ((g.integrable _).const_mul _)
  have e1 : (D.T t f - f) x = ∫ y, (f (x + y) - f x) ∂(D.lawAt t : Measure E) := by
    rw [ZeroAtInftyContinuousMap.sub_apply, T_apply, integral_sub (integrable_shift _ f x)
      (integrable_const _)]
    simp
  rw [e1]
  calc ‖∫ y, (f (x + y) - f x) ∂(D.lawAt t : Measure E)‖
      ≤ ∫ y, (ε / 4 + 2 * ‖f‖ * g y) ∂(D.lawAt t : Measure E) :=
        norm_integral_le_of_norm_le hint (ae_of_all _ hpt)
    _ = ε / 4 + 2 * ‖f‖ * ∫ y, g y ∂(D.lawAt t : Measure E) := by
        rw [integral_add (integrable_const _) ((g.integrable _).const_mul _), integral_const_mul]
        simp
    _ ≤ ε / 4 + 2 * ‖f‖ * (ε / (4 * (‖f‖ + 1))) := by
        simp only [hg] at ht ⊢; gcongr
    _ ≤ 3 * ε / 4 := by
        have : 2 * ‖f‖ * (ε / (4 * (‖f‖ + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

theorem isSemigroup : EthierKurtz.IsStronglyContinuousContractionSemigroup D.T :=
  ⟨D.T_zero, fun s t hs ht => D.T_add hs ht, fun t _ => norm_convCLM_le _, D.T_strongCont⟩

lemma T_pos (t : ℝ) (f : C₀(E, ℝ)) (hf : ∀ x, 0 ≤ f x) (x : E) : 0 ≤ D.T t f x :=
  integral_nonneg fun y => hf _

end LevyData

end LevyFeller

end ModSemi


section ModGen

set_option linter.unusedSectionVars false
open MeasureTheory Filter Complex ProbabilityTheory SchwartzMap
open scoped NNReal ENNReal Topology RealInnerProductSpace Nat ZeroAtInfty FourierTransform ContDiff

namespace LevyFeller

lemma norm_cexp_sub_one_le_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) : ‖Complex.exp z - 1‖ ≤ ‖z‖ := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => Complex.exp (s * z))
      (z * Complex.exp (t * z)) (Set.Icc 0 1) t := by
    intro t _
    have := ((hasDerivAt_id (t : ℂ)).mul_const z).cexp
    have h2 := this.comp_ofReal
    simp only [id, one_mul] at h2
    rw [mul_comm]; exact h2.hasDerivWithinAt
  have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖z * Complex.exp (t * z)‖ ≤ ‖z‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have : ((t : ℂ) * z).re = t * z.re := by simp
    rw [this]
    have : Real.exp (t * z.re) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ht.1 hz)
    nlinarith [norm_nonneg z, Real.exp_pos (t * z.re)]
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (by simp)
  simpa using this

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

lemma inv_rep (G : 𝓢(E, ℂ)) (w : E) :
    G w = ∫ v, Complex.exp (((2 * Real.pi * ⟪v, w⟫ : ℝ) : ℂ) * I) * (𝓕 G) v := by
  have h := congrArg (fun H : 𝓢(E, ℂ) => H w) (@FourierPair.fourierInv_fourier_eq 𝓢(E, ℂ) 𝓢(E, ℂ) _ _ _ G)
  rw [← h, fourierInv_coe, Real.fourierInv_eq']
  rfl

lemma deriv_rep (G : 𝓢(E, ℂ)) (m w : E) :
    fderiv ℝ G w m = ∫ v, Complex.exp (((2 * Real.pi * ⟪v, w⟫ : ℝ) : ℂ) * I) *
      ((2 * Real.pi * I) * ((⟪v, m⟫ : ℝ) : ℂ) * (𝓕 G) v) := by
  rw [← lineDerivOp_apply_eq_fderiv, inv_rep, fourier_lineDerivOp_eq]
  congr 1; ext v
  have : (fun x : E => ⟪x, m⟫).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  simp [smulLeftCLM_apply_apply this]
  ring


/-- Fourier character -/
noncomputable def ech (v x : E) : ℂ := Complex.exp (((2 * Real.pi * ⟪v, x⟫ : ℝ) : ℂ) * I)

lemma norm_ech (v x : E) : ‖ech v x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ech_add (v x y : E) :
    ech v (x + y) = ech v x * Complex.exp (((⟪y, (2 * Real.pi) • v⟫ : ℝ) : ℂ) * I) := by
  rw [ech, ech, ← Complex.exp_add]
  congr 1
  rw [inner_add_right, real_inner_smul_right, real_inner_comm y v]
  push_cast; ring

lemma ech_continuous (v : E) : Continuous (fun x => ech v x) := by unfold ech; fun_prop

lemma ech_continuous' (x : E) : Continuous (fun v => ech v x) := by unfold ech; fun_prop

/-- complexified Schwartz function of a smooth compactly supported real function -/
noncomputable def toS (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : 𝓢(E, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => (f x : ℂ))
    (hc.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hf)

lemma toS_apply (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : E) :
    toS f hf hc x = (f x : ℂ) := rfl

lemma rep_T (D : LevyData d) {h : ℝ} (hh : 0 ≤ h) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (fC : C₀(E, ℝ)) (hfC : ∀ x, fC x = f x) (x : E) :
    ((D.T h fC x : ℝ) : ℂ) = ∫ v, ech v x * (Complex.exp (h * psi D.a D.b D.μ ((2 * Real.pi) • v)) *
      𝓕 (toS f hf hc) v) := by
  set ph := 𝓕 (toS f hf hc)
  set m := (D.lawAt h : Measure E)
  rw [LevyData.T_apply, ← integral_complex_ofReal]
  have h1 : ∀ y, ((fC (x + y) : ℝ) : ℂ) = ∫ v, ech v (x + y) * ph v := fun y => by
    rw [hfC, ← toS_apply f hf hc, inv_rep]; rfl
  simp_rw [h1]
  have hint : Integrable (Function.uncurry fun (y v : E) => ech v (x + y) * ph v) (m.prod volume) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod ph.integrable.norm) ?_
      (ae_of_all _ fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      unfold ech; exact Continuous.mul (by fun_prop) (ph.continuous.comp continuous_snd)
    · simp [Function.uncurry, norm_mul, norm_ech]
  rw [integral_integral_swap hint]
  congr 1; ext v
  simp_rw [ech_add, mul_assoc]
  rw [integral_const_mul]
  congr 1
  rw [integral_mul_const]
  congr 1
  rw [← charFun_apply, LevyData.charFun_lawAt, max_eq_left hh]


lemma psi_re_nonpos (D : LevyData d) (ξ : E) : (psi D.a D.b D.μ ξ).re ≤ 0 := by
  have hJ : (psiJ D.μ ξ).re ≤ 0 := by
    rw [psiJ]
    change RCLike.re (∫ y, jumpIntegrand ξ y ∂D.μ) ≤ 0
    rw [← integral_re (integrable_jumpIntegrand D.μ D.hμ ξ)]
    refine integral_nonpos fun y => ?_
    simp only [Pi.zero_apply, RCLike.re_to_complex, jumpIntegrand, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero]
    rw [Complex.exp_ofReal_mul_I_re]
    linarith [Real.cos_le_one ⟪y, ξ⟫]
  have ha := D.hnonneg ξ
  simp only [psi, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero]
  linarith

/-- integral of the weight -/
noncomputable def Wt (D : LevyData d) : ℝ := ∫ y, wt y ∂D.μ

lemma Wt_nonneg (D : LevyData d) : 0 ≤ Wt D := integral_nonneg fun y => wt_nonneg y

lemma norm_psiJ_le (D : LevyData d) (ξ : E) :
    ‖psiJ D.μ ξ‖ ≤ (6 * ‖ξ‖ ^ 2 + 2 * ‖ξ‖ + 4) * Wt D := by
  rw [psiJ, Wt, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (D.hμ.const_mul _) (ae_of_all _ fun y => norm_jumpIntegrand_le ξ y)

/-- the growth constant of the exponent -/
noncomputable def Kc (D : LevyData d) : ℝ := ‖D.b‖ + ‖D.a‖ + 8 * Wt D

lemma norm_psi_le (D : LevyData d) (ξ : E) :
    ‖psi D.a D.b D.μ ξ‖ ≤ Kc D * (1 + ‖ξ‖ ^ 2) := by
  have hξ : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
  have h1 : ‖((⟪D.b, ξ⟫ : ℝ) : ℂ) * I‖ ≤ ‖D.b‖ * (1 + ‖ξ‖ ^ 2) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hξ (norm_nonneg _))
  have h2 : ‖((⟪ξ, D.a ξ⟫ / 2 : ℝ) : ℂ)‖ ≤ ‖D.a‖ * (1 + ‖ξ‖ ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    have := (abs_real_inner_le_norm ξ (D.a ξ)).trans
      (mul_le_mul_of_nonneg_left (D.a.le_opNorm ξ) (norm_nonneg _))
    have h0 := norm_nonneg D.a
    nlinarith [sq_nonneg ‖ξ‖]
  have h3 := norm_psiJ_le D ξ
  have hW := Wt_nonneg D
  have h4 : (6 * ‖ξ‖ ^ 2 + 2 * ‖ξ‖ + 4) * Wt D ≤ 8 * Wt D * (1 + ‖ξ‖ ^ 2) := by nlinarith
  calc ‖psi D.a D.b D.μ ξ‖ ≤ ‖((⟪D.b, ξ⟫ : ℝ) : ℂ) * I‖ + ‖((⟪ξ, D.a ξ⟫ / 2 : ℝ) : ℂ)‖ +
        ‖psiJ D.μ ξ‖ := by
        unfold psi; exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ _ := by unfold Kc; nlinarith

lemma psi_continuous (D : LevyData d) : Continuous (psi D.a D.b D.μ) := by
  unfold psi
  exact ((by fun_prop : Continuous fun ξ : E => ((⟪D.b, ξ⟫ : ℝ) : ℂ) * I).sub
    (by fun_prop : Continuous fun ξ : E => ((⟪ξ, D.a ξ⟫ / 2 : ℝ) : ℂ))).add
    (psiJ_continuous D.μ D.hμ)


lemma tendsto_slope_exp (z : ℂ) :
    Tendsto (fun h : ℝ => (h : ℂ)⁻¹ * (Complex.exp (h * z) - 1)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  have hd : HasDerivAt (fun h : ℝ => Complex.exp (h * z)) z 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).mul_const z).cexp.comp_ofReal
    simpa using this
  have := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono _ (fun x (hx : x ∈ Set.Ioi (0:ℝ)) => ne_of_gt hx))
  refine this.congr' (Eventually.of_forall fun h => ?_)
  simp [slope_def_module, Complex.real_smul]

lemma norm_psi2_le (D : LevyData d) (v : E) :
    ‖psi D.a D.b D.μ ((2 * Real.pi) • v)‖ ≤ 40 * Kc D * (1 + ‖v‖ ^ 2) := by
  have hK : 0 ≤ Kc D := by unfold Kc; have := Wt_nonneg D; positivity
  refine (norm_psi_le D _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
  have hpi : (2 * Real.pi) ^ 2 ≤ 40 := by
    have h1 := Real.pi_lt_d2; have h2 := Real.pi_pos; nlinarith
  have := sq_nonneg ‖v‖
  nlinarith [mul_le_mul_of_nonneg_right hpi this]

/-- the uniform error -/
noncomputable def errF (D : LevyData d) (ph : 𝓢(E, ℂ)) (h : ℝ) : ℝ :=
  ∫ v, ‖ph v‖ * ‖(h : ℂ)⁻¹ * (Complex.exp (h * psi D.a D.b D.μ ((2 * Real.pi) • v)) - 1) -
    psi D.a D.b D.μ ((2 * Real.pi) • v)‖

lemma tendsto_errF (D : LevyData d) (ph : 𝓢(E, ℂ)) :
    Tendsto (errF D ph) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hK : 0 ≤ Kc D := by unfold Kc; have := Wt_nonneg D; positivity
  set ψ := fun v : E => psi D.a D.b D.μ ((2 * Real.pi) • v)
  have hψc : Continuous ψ := (psi_continuous D).comp (continuous_const_smul _)
  have hB : Integrable (fun v : E => 2 * (40 * Kc D * (‖ph v‖ + ‖v‖ ^ 2 * ‖ph v‖))) :=
    ((ph.integrable.norm.add (ph.integrable_pow_mul volume 2)).const_mul _).const_mul _
  unfold errF
  suffices H : Tendsto (fun h : ℝ => ∫ v, ‖ph v‖ * ‖(h : ℂ)⁻¹ * (Complex.exp (h * ψ v) - 1) - ψ v‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ v : E, (0 : ℝ))) by simpa using H
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hB ?_
  · exact Eventually.of_forall fun h => (Continuous.mul ph.continuous.norm
      (by fun_prop : Continuous fun v => ‖(h : ℂ)⁻¹ * (Complex.exp (h * ψ v) - 1) - ψ v‖)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine ae_of_all _ fun v => ?_
    have hre : ((h : ℂ) * ψ v).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hh.le (psi_re_nonpos D _)
    have e1 : ‖(h : ℂ)⁻¹ * (Complex.exp (h * ψ v) - 1)‖ ≤ ‖ψ v‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
      have := norm_cexp_sub_one_le_of_re_nonpos hre
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] at this
      rw [inv_mul_le_iff₀ hh]; exact this
    have e2 := norm_psi2_le D v
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖ph v‖ * ‖(h : ℂ)⁻¹ * (Complex.exp (h * ψ v) - 1) - ψ v‖ ≤ ‖ph v‖ * (2 * ‖ψ v‖) := by
          gcongr; exact (norm_sub_le _ _).trans (by linarith)
      _ ≤ ‖ph v‖ * (2 * (40 * Kc D * (1 + ‖v‖ ^ 2))) := by gcongr
      _ = _ := by ring
  · refine ae_of_all _ fun v => ?_
    have := ((tendsto_slope_exp (ψ v)).sub_const (ψ v)).norm.const_mul ‖ph v‖
    simpa using this


lemma norm_exp_hpsi_le (D : LevyData d) {h : ℝ} (hh : 0 ≤ h) (ξ : E) :
    ‖Complex.exp (h * psi D.a D.b D.μ ξ)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hh (psi_re_nonpos D ξ)

lemma gen_unif_aux (D : LevyData d) {h : ℝ} (hh : 0 < h) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (fC : C₀(E, ℝ)) (hfC : ∀ x, fC x = f x) (x : E) :
    ‖((h⁻¹ * (D.T h fC x - fC x) : ℝ) : ℂ) -
      ∫ v, ech v x * (psi D.a D.b D.μ ((2 * Real.pi) • v) * 𝓕 (toS f hf hc) v)‖ ≤
      errF D (𝓕 (toS f hf hc)) h := by
  set ph := 𝓕 (toS f hf hc)
  set ψ := fun v : E => psi D.a D.b D.μ ((2 * Real.pi) • v) with hψ
  have hK : 0 ≤ Kc D := by unfold Kc; have := Wt_nonneg D; positivity
  have hψc : Continuous ψ := (psi_continuous D).comp (continuous_const_smul _)
  have iA : Integrable (fun v => ech v x * (Complex.exp (h * ψ v) * ph v)) := by
    refine Integrable.mono' ph.integrable.norm ?_ (ae_of_all _ fun v => ?_)
    · exact (Continuous.mul (ech_continuous' x) (Continuous.mul (by fun_prop) ph.continuous)).aestronglyMeasurable
    · rw [norm_mul, norm_ech, one_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_hpsi_le D hh.le _)
  have iB : Integrable (fun v => ech v x * ph v) := by
    refine Integrable.mono' ph.integrable.norm ?_ (ae_of_all _ fun v => ?_)
    · exact (Continuous.mul (ech_continuous' x) ph.continuous).aestronglyMeasurable
    · rw [norm_mul, norm_ech, one_mul]
  have iC : Integrable (fun v => ech v x * (ψ v * ph v)) := by
    refine Integrable.mono' ((ph.integrable.norm.add (ph.integrable_pow_mul volume 2)).const_mul
      (40 * Kc D)) ?_ (ae_of_all _ fun v => ?_)
    · exact (Continuous.mul (ech_continuous' x) (Continuous.mul hψc ph.continuous)).aestronglyMeasurable
    · rw [norm_mul, norm_ech, one_mul, norm_mul]
      have := norm_psi2_le D v
      calc ‖ψ v‖ * ‖ph v‖ ≤ 40 * Kc D * (1 + ‖v‖ ^ 2) * ‖ph v‖ := by gcongr
        _ = _ := by simp only [Pi.add_apply]; ring
  have rT := rep_T D hh.le f hf hc fC hfC x
  have rf : ((fC x : ℝ) : ℂ) = ∫ v, ech v x * ph v := by
    rw [hfC, ← toS_apply f hf hc, inv_rep]; rfl
  have e : ((h⁻¹ * (D.T h fC x - fC x) : ℝ) : ℂ) - ∫ v, ech v x * (ψ v * ph v) =
      ∫ v, ech v x * ph v * ((h : ℂ)⁻¹ * (Complex.exp (h * ψ v) - 1) - ψ v) := by
    push_cast
    rw [rT, rf, ← integral_sub iA iB, ← integral_const_mul, ← integral_sub _ iC]
    · congr 1; ext v; ring
    · exact (iA.sub iB).const_mul _
  rw [e]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  unfold errF
  congr 1; ext v
  rw [norm_mul, norm_mul, norm_ech, one_mul]


lemma fderiv_ofReal_comp {g : E → ℝ} {w : E} (hg : DifferentiableAt ℝ g w) (m : E) :
    fderiv ℝ (fun y => (g y : ℂ)) w m = ((fderiv ℝ g w m : ℝ) : ℂ) := by
  have := (Complex.ofRealCLM.hasFDerivAt (x := g w)).comp w hg.hasFDerivAt
  rw [show (fun y => (g y : ℂ)) = Complex.ofRealCLM ∘ g from rfl, this.fderiv]
  rfl

lemma deriv2_rep (G : 𝓢(E, ℂ)) (m1 m2 w : E) :
    fderiv ℝ (fun y => fderiv ℝ G y m2) w m1 = ∫ v, ech v w *
      ((2 * Real.pi * I) * ((⟪v, m1⟫ : ℝ) : ℂ) * ((2 * Real.pi * I) * ((⟪v, m2⟫ : ℝ) : ℂ) * (𝓕 G) v)) := by
  have hfun : (fun y => fderiv ℝ G y m2) = ⇑(LineDeriv.lineDerivOp m2 G) := by
    ext y; rw [lineDerivOp_apply_eq_fderiv]
  rw [hfun, deriv_rep]
  congr 1; ext v
  rw [fourier_lineDerivOp_eq]
  have : (fun x : E => ⟪x, m2⟫).HasTemperateGrowth := ((innerSL ℝ).flip m2).hasTemperateGrowth
  simp [smulLeftCLM_apply_apply this, ech]
  left; ring

/-- the Lévy generator applied to a real function -/
noncomputable def levyGen (D : LevyData d) (f : E → ℝ) (x : E) : ℝ :=
  EthierKurtz.diffusionOperator (fun _ => D.a) (fun _ => D.b) f x +
    ∫ y, (f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2)) ∂D.μ


lemma integrable_ech_poly (ph : 𝓢(E, ℂ)) (x : E) (P : E → ℂ) (hP : Continuous P) (C : ℝ)
    (hPb : ∀ v, ‖P v‖ ≤ C * (1 + ‖v‖ ^ 2)) :
    Integrable (fun v => ech v x * (P v * ph v)) := by
  refine Integrable.mono' ((ph.integrable.norm.add (ph.integrable_pow_mul volume 2)).const_mul C) ?_
    (ae_of_all _ fun v => ?_)
  · exact (Continuous.mul (ech_continuous' x) (Continuous.mul hP ph.continuous)).aestronglyMeasurable
  · rw [norm_mul, norm_ech, one_mul, norm_mul]
    calc ‖P v‖ * ‖ph v‖ ≤ C * (1 + ‖v‖ ^ 2) * ‖ph v‖ := by gcongr; exact hPb v
      _ = _ := by simp only [Pi.add_apply]; ring

lemma inner_eq_sum_matOf (a : E →L[ℝ] E) (v : E) :
    ⟪v, a v⟫ = ∑ i, ∑ j, (a (EuclideanSpace.single j 1)) i * (v i * v j) := by
  have h := mulVec_matOf a v
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := congrFun h i
  simp only [Matrix.mulVec, dotProduct, matOf, Matrix.of_apply] at hi
  rw [← hi, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma step_drift (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (b x : E) :
    ∫ v, ech v x * ((((⟪b, (2 * Real.pi) • v⟫ : ℝ) : ℂ) * I) * 𝓕 (toS f hf hc) v) =
      ((fderiv ℝ f x b : ℝ) : ℂ) := by
  have h1 := deriv_rep (toS f hf hc) b x
  have h2 : fderiv ℝ (toS f hf hc) x b = ((fderiv ℝ f x b : ℝ) : ℂ) :=
    fderiv_ofReal_comp ((hf.differentiable (by simp)) x) b
  rw [← h2, h1]
  congr 1; ext v
  rw [real_inner_smul_right, real_inner_comm, ech]
  push_cast; ring

lemma step_diff2 (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i j : Fin d) (x : E) :
    ∫ v, ech v x * ((2 * Real.pi * I) * ((v i : ℝ) : ℂ) * ((2 * Real.pi * I) * ((v j : ℝ) : ℂ) *
      𝓕 (toS f hf hc) v)) =
      ((fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hfun : (fun y => fderiv ℝ (toS f hf hc) y (EuclideanSpace.single j 1)) =
      fun y => ((fderiv ℝ f y (EuclideanSpace.single j 1) : ℝ) : ℂ) := by
    ext y; exact fderiv_ofReal_comp (hd y) _
  have hd2 : Differentiable ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) := by
    have : ContDiff ℝ ∞ (fun y => fderiv ℝ f y) := hf.fderiv_right (by simp)
    exact fun y => ((this.differentiable (by simp)) y).clm_apply (differentiableAt_const _)
  have h2 := deriv2_rep (toS f hf hc) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x
  rw [hfun, fderiv_ofReal_comp (hd2 x)] at h2
  rw [h2]
  congr 1; ext v
  simp [EuclideanSpace.inner_single_right]


lemma step_jump (D : LevyData d) (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : E) :
    ∫ v, ech v x * (psiJ D.μ ((2 * Real.pi) • v) * 𝓕 (toS f hf hc) v) =
      ((∫ y, (f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2)) ∂D.μ : ℝ) : ℂ) := by
  set F := toS f hf hc
  set ph := 𝓕 F
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  -- move everything inside the double integral
  have e1 : ∀ v, ech v x * (psiJ D.μ ((2 * Real.pi) • v) * ph v) =
      ∫ y, ech v x * (jumpIntegrand ((2 * Real.pi) • v) y * ph v) ∂D.μ := fun v => by
    rw [psiJ, ← integral_mul_const, ← integral_const_mul]
  simp_rw [e1]
  have hint : Integrable (Function.uncurry fun (v y : E) =>
      ech v x * (jumpIntegrand ((2 * Real.pi) • v) y * ph v)) (volume.prod D.μ) := by
    have hB : Integrable (fun v : E => 320 * (‖ph v‖ + ‖v‖ ^ 2 * ‖ph v‖)) :=
      (ph.integrable.norm.add (ph.integrable_pow_mul volume 2)).const_mul _
    refine Integrable.mono' (hB.mul_prod D.hμ) ?_ (ae_of_all _ fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hj : Continuous (fun z : E × E => jumpIntegrand ((2 * Real.pi) • z.1) z.2) := by
        unfold jumpIntegrand
        refine ((by fun_prop : Continuous fun z : E × E =>
          Complex.exp (((⟪z.2, (2 * Real.pi) • z.1⟫ : ℝ) : ℂ) * I)).sub continuous_const).sub ?_
        refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
        exact Continuous.div (by fun_prop) (by fun_prop) (fun z => by positivity)
      exact ((ech_continuous' x).comp continuous_fst).mul (hj.mul (ph.continuous.comp continuous_fst))
    · obtain ⟨v, y⟩ := z
      simp only [Function.uncurry_apply_pair, norm_mul, norm_ech, one_mul]
      have hj : ‖jumpIntegrand ((2 * Real.pi) • v) y‖ ≤
          (6 * ‖(2 * Real.pi) • v‖ ^ 2 + 2 * ‖(2 * Real.pi) • v‖ + 4) * wt y :=
        norm_jumpIntegrand_le ((2 * Real.pi) • v) y
      have hpi : 2 * Real.pi ≤ 7 := by have := Real.pi_lt_d2; linarith
      have hp0 : 0 ≤ 2 * Real.pi := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp0] at hj
      have hw := wt_nonneg y
      have hv := norm_nonneg v
      have hphn := norm_nonneg (ph v)
      have hpoly : 6 * (2 * Real.pi * ‖v‖) ^ 2 + 2 * (2 * Real.pi * ‖v‖) + 4 ≤ 320 * (1 + ‖v‖ ^ 2) := by
        have h1 : 2 * Real.pi * ‖v‖ ≤ 7 * ‖v‖ := mul_le_mul_of_nonneg_right hpi hv
        have h2 : (2 * Real.pi * ‖v‖) ^ 2 ≤ (7 * ‖v‖) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        nlinarith [sq_nonneg (‖v‖ - 1)]
      calc ‖jumpIntegrand ((2 * Real.pi) • v) y‖ * ‖ph v‖ ≤
            (6 * (2 * Real.pi * ‖v‖) ^ 2 + 2 * (2 * Real.pi * ‖v‖) + 4) * wt y * ‖ph v‖ := by
            gcongr
        _ ≤ 320 * (1 + ‖v‖ ^ 2) * wt y * ‖ph v‖ := by gcongr
        _ = _ := by ring
  rw [integral_integral_swap hint, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  -- inner integral
  have iA : Integrable (fun v => ech v (x + y) * ph v) :=
    integrable_ech_poly ph (x + y) (fun _ => 1) continuous_const 1 (fun v => by
      simp) |>.congr (ae_of_all _ fun v => by simp)
  have iB : Integrable (fun v => ech v x * ph v) :=
    integrable_ech_poly ph x (fun _ => 1) continuous_const 1 (fun v => by
      simp) |>.congr (ae_of_all _ fun v => by simp)
  have iC : Integrable (fun v => ech v x * ((2 * Real.pi * I) * ((⟪v, y⟫ : ℝ) : ℂ) * ph v)) := by
    refine integrable_ech_poly ph x (fun v => (2 * Real.pi * I) * ((⟪v, y⟫ : ℝ) : ℂ)) (by fun_prop)
      (2 * Real.pi * ‖y‖) (fun v => ?_)
    have hn : ‖(2 * Real.pi * I) * ((⟪v, y⟫ : ℝ) : ℂ)‖ = 2 * Real.pi * |⟪v, y⟫| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      norm_num
    rw [hn]
    have := abs_real_inner_le_norm v y
    have hv : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
    have : |⟪v, y⟫| ≤ ‖y‖ * (1 + ‖v‖ ^ 2) := by
      calc |⟪v, y⟫| ≤ ‖v‖ * ‖y‖ := this
        _ ≤ (1 + ‖v‖ ^ 2) * ‖y‖ := by gcongr
        _ = _ := by ring
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    calc 2 * Real.pi * |⟪v, y⟫| ≤ 2 * Real.pi * (‖y‖ * (1 + ‖v‖ ^ 2)) := by gcongr
      _ = _ := by ring
  have hpt : ∀ v, ech v x * (jumpIntegrand ((2 * Real.pi) • v) y * ph v) =
      ech v (x + y) * ph v - ech v x * ph v -
        ((1 / (1 + ‖y‖ ^ 2) : ℝ) : ℂ) * (ech v x * ((2 * Real.pi * I) * ((⟪v, y⟫ : ℝ) : ℂ) * ph v)) := by
    intro v
    rw [ech_add, jumpIntegrand]
    simp only [real_inner_smul_right]
    rw [real_inner_comm y v]
    have : (1 + (‖y‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < 1 + ‖y‖ ^ 2).ne'
    push_cast
    field_simp
  simp_rw [hpt]
  have iAB : Integrable (fun v => ech v (x + y) * ph v - ech v x * ph v) := iA.sub iB
  rw [integral_sub iAB (iC.const_mul _), integral_sub iA iB, integral_const_mul]
  have rf : ∀ w, ∫ v, ech v w * ph v = ((f w : ℝ) : ℂ) := fun w => by
    rw [← toS_apply f hf hc, inv_rep]; rfl
  have rd := step_drift f hf hc y x
  have rd' : ∫ v, ech v x * ((2 * Real.pi * I) * ((⟪v, y⟫ : ℝ) : ℂ) * ph v) =
      ((fderiv ℝ f x y : ℝ) : ℂ) := by
    rw [← rd]; congr 1; ext v
    rw [real_inner_smul_right, real_inner_comm]; push_cast; ring
  rw [rf, rf, rd']
  push_cast; ring


lemma step_diff (D : LevyData d) (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : E) :
    ∫ v, ech v x * (((⟪(2 * Real.pi) • v, D.a ((2 * Real.pi) • v)⟫ / 2 : ℝ) : ℂ) *
      𝓕 (toS f hf hc) v) =
      -(((1 / 2 : ℝ) * ∑ i, ∑ j, (D.a (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
  set ph := 𝓕 (toS f hf hc)
  have hpt : ∀ v : E, ech v x * (((⟪(2 * Real.pi) • v, D.a ((2 * Real.pi) • v)⟫ / 2 : ℝ) : ℂ) * ph v) =
      ∑ i, ∑ j, (-(1 / 2 : ℂ) * ((D.a (EuclideanSpace.single j 1)) i : ℂ)) *
        (ech v x * ((2 * Real.pi * I) * ((v i : ℝ) : ℂ) * ((2 * Real.pi * I) * ((v j : ℝ) : ℂ) * ph v))) := by
    intro v
    have h1 : ⟪(2 * Real.pi) • v, D.a ((2 * Real.pi) • v)⟫ = (2 * Real.pi) ^ 2 * ⟪v, D.a v⟫ := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [h1, inner_eq_sum_matOf]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hI : I ^ 2 = -1 := Complex.I_sq
    linear_combination (ech v x * ((2 * Real.pi) ^ 2 * ((D.a (EuclideanSpace.single j 1)) i : ℂ) *
      ((v i : ℝ) : ℂ) * ((v j : ℝ) : ℂ) * ph v / 2)) * hI
  have hint : ∀ i j, Integrable (fun v : E => ech v x * ((2 * Real.pi * I) * ((v i : ℝ) : ℂ) *
      ((2 * Real.pi * I) * ((v j : ℝ) : ℂ) * ph v))) := by
    intro i j
    have := integrable_ech_poly ph x (fun v : E => (2 * Real.pi * I) * ((v i : ℝ) : ℂ) *
      ((2 * Real.pi * I) * ((v j : ℝ) : ℂ))) (by fun_prop) (40) (fun v => ?_)
    · exact this.congr (ae_of_all _ fun v => by ring)
    · have hvi : |v i| ≤ ‖v‖ := by
        have := PiLp.norm_apply_le v i; rwa [Real.norm_eq_abs] at this
      have hvj : |v j| ≤ ‖v‖ := by
        have := PiLp.norm_apply_le v j; rwa [Real.norm_eq_abs] at this
      have hn : ‖(2 * Real.pi * I) * ((v i : ℝ) : ℂ) * ((2 * Real.pi * I) * ((v j : ℝ) : ℂ))‖ =
          (2 * Real.pi) ^ 2 * (|v i| * |v j|) := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        norm_num; ring
      rw [hn]
      have hpi : (2 * Real.pi) ^ 2 ≤ 40 := by
        have h1 := Real.pi_lt_d2; have h2 := Real.pi_pos; nlinarith
      have : |v i| * |v j| ≤ ‖v‖ ^ 2 := by
        rw [sq]; exact mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg _)
      have h0 : 0 ≤ |v i| * |v j| := by positivity
      nlinarith
  simp_rw [hpt]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => (hint i j).const_mul _)]
  have hin : ∀ i, ∫ v, ∑ j, (-(1 / 2 : ℂ) * ((D.a (EuclideanSpace.single j 1)) i : ℂ)) *
        (ech v x * ((2 * Real.pi * I) * ((v i : ℝ) : ℂ) * ((2 * Real.pi * I) * ((v j : ℝ) : ℂ) * ph v))) =
      ∑ j, (-(1 / 2 : ℂ) * ((D.a (EuclideanSpace.single j 1)) i : ℂ)) *
        ((fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) : ℝ) : ℂ) := fun i => by
    rw [integral_finset_sum _ (fun j _ => (hint i j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, step_diff2]
  simp_rw [hin]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring


theorem Lambda_eq (D : LevyData d) (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : E) :
    ∫ v, ech v x * (psi D.a D.b D.μ ((2 * Real.pi) • v) * 𝓕 (toS f hf hc) v) =
      ((levyGen D f x : ℝ) : ℂ) := by
  set ph := 𝓕 (toS f hf hc)
  have hK : 0 ≤ Kc D := by unfold Kc; have := Wt_nonneg D; positivity
  have hpi7 : 2 * Real.pi ≤ 7 := by have := Real.pi_lt_d2; linarith
  have hp0 : 0 ≤ 2 * Real.pi := by positivity
  have hvb : ∀ v : E, ‖v‖ ≤ 1 + ‖v‖ ^ 2 := fun v => by nlinarith [sq_nonneg (‖v‖ - 1)]
  have i1 : Integrable (fun v => ech v x * ((((⟪D.b, (2 * Real.pi) • v⟫ : ℝ) : ℂ) * I) * ph v)) := by
    refine integrable_ech_poly ph x _ (by fun_prop) (7 * ‖D.b‖) (fun v => ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp0]
    have := hvb v
    have hb := norm_nonneg D.b
    have : 2 * Real.pi * ‖v‖ ≤ 7 * (1 + ‖v‖ ^ 2) := by nlinarith [norm_nonneg v]
    nlinarith
  have i2 : Integrable (fun v => ech v x *
      (((⟪(2 * Real.pi) • v, D.a ((2 * Real.pi) • v)⟫ / 2 : ℝ) : ℂ) * ph v)) := by
    refine integrable_ech_poly ph x _ (by fun_prop) (25 * ‖D.a‖) (fun v => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    have h1 := (abs_real_inner_le_norm ((2 * Real.pi) • v) (D.a ((2 * Real.pi) • v))).trans
      (mul_le_mul_of_nonneg_left (D.a.le_opNorm _) (norm_nonneg _))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp0] at h1
    have h2 : (2 * Real.pi) ^ 2 ≤ 40 := by have := Real.pi_pos; have := Real.pi_lt_d2; nlinarith
    have ha := norm_nonneg D.a
    have hv2 := sq_nonneg ‖v‖
    have : 2 * Real.pi * ‖v‖ * (‖D.a‖ * (2 * Real.pi * ‖v‖)) ≤ 40 * ‖D.a‖ * ‖v‖ ^ 2 := by
      have : 2 * Real.pi * ‖v‖ * (‖D.a‖ * (2 * Real.pi * ‖v‖)) = (2 * Real.pi) ^ 2 * (‖D.a‖ * ‖v‖ ^ 2) := by ring
      rw [this]; nlinarith [mul_nonneg ha hv2]
    nlinarith [mul_nonneg ha hv2]
  have i0 : Integrable (fun v => ech v x * (psi D.a D.b D.μ ((2 * Real.pi) • v) * ph v)) :=
    integrable_ech_poly ph x _ ((psi_continuous D).comp (continuous_const_smul _)) (40 * Kc D)
      (fun v => norm_psi2_le D v)
  have i3 : Integrable (fun v => ech v x * (psiJ D.μ ((2 * Real.pi) • v) * ph v)) := by
    have := (i0.sub i1).add i2
    refine this.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, psi]; ring
  have hsplit : ∀ v, ech v x * (psi D.a D.b D.μ ((2 * Real.pi) • v) * ph v) =
      ech v x * ((((⟪D.b, (2 * Real.pi) • v⟫ : ℝ) : ℂ) * I) * ph v) -
      ech v x * (((⟪(2 * Real.pi) • v, D.a ((2 * Real.pi) • v)⟫ / 2 : ℝ) : ℂ) * ph v) +
      ech v x * (psiJ D.μ ((2 * Real.pi) • v) * ph v) := fun v => by
    simp only [psi]; ring
  simp_rw [hsplit]
  have i12 : Integrable (fun v => ech v x * ((((⟪D.b, (2 * Real.pi) • v⟫ : ℝ) : ℂ) * I) * ph v) -
      ech v x * (((⟪(2 * Real.pi) • v, D.a ((2 * Real.pi) • v)⟫ / 2 : ℝ) : ℂ) * ph v)) := i1.sub i2
  rw [integral_add i12 i3, integral_sub i1 i2, step_drift, step_diff, step_jump]
  unfold levyGen EthierKurtz.diffusionOperator
  push_cast; ring


/-- The generator formula on smooth compactly supported functions, uniformly in space. -/
theorem gen_cc (D : LevyData d) (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (fC : C₀(E, ℝ)) (hfC : ∀ x, fC x = f x) :
    ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x, |h⁻¹ * (D.T h fC x - fC x) - levyGen D f x| ≤ ε := by
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (tendsto_errF D (𝓕 (toS f hf hc))).eventually
    (ge_mem_nhds hε)] with h (hh : 0 < h) he x
  have := gen_unif_aux D hh f hf hc fC hfC x
  rw [Lambda_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
  exact this.trans he

end LevyFeller

end ModGen


section ModBound

set_option linter.unusedSectionVars false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ZeroAtInfty ContDiff

namespace LevyFeller

variable {d : ℕ}

/-- standard basis vector -/
noncomputable abbrev eb (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)

/-- second directional derivative `∂_v ∂_w u (x)` -/
noncomputable def p2 (u : EuclideanSpace ℝ (Fin d) → ℝ) (x v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ u y w) x v

/-- uniform C² bounds with coordinate second partials -/
structure C2Bnd (u : EuclideanSpace ℝ (Fin d) → ℝ) (A0 A1 A2 : ℝ) : Prop where
  cd : ContDiff ℝ 2 u
  b0 : ∀ x, |u x| ≤ A0
  b1 : ∀ x, ‖fderiv ℝ u x‖ ≤ A1
  b2 : ∀ x i j, |p2 u x (eb i) (eb j)| ≤ A2
  a2 : 0 ≤ A2

lemma diff_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) : Differentiable ℝ u :=
  hu.differentiable (by norm_num)

lemma diff1_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (fderiv ℝ u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

lemma diffw_of_c2 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (w : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun y => fderiv ℝ u y w) :=
  fun y => ((diff1_of_c2 hu) y).clm_apply (differentiableAt_const w)

lemma vec_expand (v : EuclideanSpace ℝ (Fin d)) : v = ∑ i, v i • eb i := by
  ext k; simp [eb, Pi.single_apply]

lemma d2_expand {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (x v w : EuclideanSpace ℝ (Fin d)) :
    p2 u x v w = ∑ i, ∑ j, v i * w j * p2 u x (eb i) (eb j) := by
  have hw : (fun y => fderiv ℝ u y w) = fun y => ∑ j, w j * fderiv ℝ u y (eb j) := by
    ext y
    conv_lhs => rw [vec_expand w]
    simp [map_sum, map_smul]
  have h1 : fderiv ℝ (fun y => ∑ j, w j * fderiv ℝ u y (eb j)) x =
      ∑ j, w j • fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x := by
    rw [fderiv_fun_sum (fun j _ => ((diffw_of_c2 hu (eb j)) x).const_mul (w j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_mul ((diffw_of_c2 hu (eb j)) x)]
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x v =
      ∑ i, v i * fderiv ℝ (fun y => fderiv ℝ u y (eb j)) x (eb i) := by
    intro j
    conv_lhs => rw [vec_expand v]
    simp [map_sum, map_smul]
  unfold p2
  rw [hw, h1]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sum_abs_le (v : EuclideanSpace ℝ (Fin d)) : ∑ i, |v i| ≤ d * ‖v‖ := by
  calc ∑ i, |v i| ≤ ∑ _i : Fin d, ‖v‖ := Finset.sum_le_sum fun i _ => by
        have := PiLp.norm_apply_le v i; rwa [Real.norm_eq_abs] at this
    _ = _ := by simp

namespace C2Bnd

variable {u : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ}

lemma diff (h : C2Bnd u A0 A1 A2) : Differentiable ℝ u := diff_of_c2 h.cd
lemma A0_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ A0 := (abs_nonneg _).trans (h.b0 0)
lemma A1_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ A1 := (norm_nonneg _).trans (h.b1 0)

lemma p2_bound (h : C2Bnd u A0 A1 A2) (x v w : EuclideanSpace ℝ (Fin d)) :
    |p2 u x v w| ≤ (d : ℝ) ^ 2 * A2 * ‖v‖ * ‖w‖ := by
  rw [d2_expand h.cd]
  have hA2 : ∀ i j, 0 ≤ A2 := fun i j => (abs_nonneg _).trans (h.b2 0 i j)
  calc |∑ i, ∑ j, v i * w j * p2 u x (eb i) (eb j)| ≤ ∑ i, ∑ j, |v i| * |w j| * A2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (h.b2 x i j) (by positivity)
    _ = (∑ i, |v i|) * (∑ j, |w j|) * A2 := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (d * ‖v‖) * (d * ‖w‖) * A2 := by
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd; simp
        · have := hA2 ⟨0, hd⟩ ⟨0, hd⟩
          refine mul_le_mul_of_nonneg_right (mul_le_mul (sum_abs_le v) (sum_abs_le w)
            (Finset.sum_nonneg fun i _ => abs_nonneg _) (by positivity)) this
    _ = _ := by ring

lemma A2'_nonneg (h : C2Bnd u A0 A1 A2) : 0 ≤ (d : ℝ) ^ 2 * A2 := by
  have := h.a2; positivity

lemma taylor (h : C2Bnd u A0 A1 A2) (x y : EuclideanSpace ℝ (Fin d)) :
    |u (x + y) - u x - fderiv ℝ u x y| ≤ (d : ℝ) ^ 2 * A2 * ‖y‖ ^ 2 := by
  set K := (d : ℝ) ^ 2 * A2 * ‖y‖ ^ 2
  have hK : 0 ≤ K := mul_nonneg h.A2'_nonneg (sq_nonneg _)
  have du := h.diff
  have dq := diffw_of_c2 h.cd y
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • y) y s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const y).const_add x
  -- first derivative of the restriction
  have hψ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + s • y)) (fderiv ℝ u (x + s • y) y) s :=
    fun s => (du (x + s • y)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hψ1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • y) y) (p2 u (x + s • y) y y) s :=
    fun s => by
      have := (dq (x + s • y)).hasFDerivAt.comp_hasDerivAt s (hline s)
      unfold p2; exact this
  have hb : ∀ s : ℝ, ‖p2 u (x + s • y) y y‖ ≤ K := fun s => by
    rw [Real.norm_eq_abs]; have := h.p2_bound (x + s • y) y y
    calc _ ≤ (d : ℝ) ^ 2 * A2 * ‖y‖ * ‖y‖ := this
      _ = K := by ring
  -- step 1: the derivative moves by at most K
  have step1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (x + s • y) y - fderiv ℝ u (x + (0 : ℝ) • y) y‖ ≤ K * (s - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hψ1 s).hasDerivWithinAt)
      (fun s _ => hb s)
  -- step 2
  have hF : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (x + s • y) - s * fderiv ℝ u x y)
      (fderiv ℝ u (x + s • y) y - fderiv ℝ u x y) s := fun s => by
    have := (hψ s).fun_sub ((hasDerivAt_id s).mul_const (fderiv ℝ u x y))
    simpa using this
  have step2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => u (x + s • y) - s * fderiv ℝ u x y) (C := K)
    (fun s _ => (hF s).hasDerivWithinAt) (fun s hs => by
      have := step1 s (Set.Ico_subset_Icc_self hs)
      simp only [zero_smul, add_zero, sub_zero] at this
      calc _ ≤ K * s := this
        _ ≤ K * 1 := mul_le_mul_of_nonneg_left hs.2.le hK
        _ = K := mul_one K) 1 (by simp)
  simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero, mul_one] at step2
  rw [Real.norm_eq_abs] at step2
  calc _ = |u (x + y) - fderiv ℝ u x y - u x| := by ring_nf
    _ ≤ K := step2

/-- the jump integrand bound -/
lemma jump_bound (h : C2Bnd u A0 A1 A2) (x y : EuclideanSpace ℝ (Fin d)) :
    |u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| ≤
      (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * wt y := by
  have hA0 := h.A0_nonneg; have hA1 := h.A1_nonneg; have hA2 := h.A2'_nonneg
  have hd : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hDy : |fderiv ℝ u x y| ≤ A1 * ‖y‖ := by
    rw [← Real.norm_eq_abs]; exact ((fderiv ℝ u x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (h.b1 x) (norm_nonneg _))
  have hr := norm_nonneg y
  unfold wt
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · have e : u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2) =
        (u (x + y) - u x - fderiv ℝ u x y) + fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      field_simp; ring
    rw [e]
    have t1 := h.taylor x y
    have hw : ‖y‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      have hr2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith
      rw [mul_div_assoc', le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg ‖y‖)]
    have hw0 : 0 ≤ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by positivity
    have t2 : |fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))| ≤ A1 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_right (hDy.trans (by nlinarith)) hw0
    calc _ ≤ |u (x + y) - u x - fderiv ℝ u x y| + |fderiv ℝ u x y * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))| :=
          abs_add_le _ _
      _ ≤ (d : ℝ) ^ 2 * A2 * (2 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))) + A1 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
          gcongr
          exact t1.trans (mul_le_mul_of_nonneg_left hw hA2)
      _ ≤ _ := by nlinarith
  · have hw : (1 : ℝ) / 2 ≤ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) hd]; nlinarith
    have t3 : |fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| ≤ A1 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      nlinarith [sq_nonneg (‖y‖ - 1)]
    calc _ ≤ |u (x + y)| + |u x| + |fderiv ℝ u x y / (1 + ‖y‖ ^ 2)| := by
          have := abs_sub (u (x + y) - u x) (fderiv ℝ u x y / (1 + ‖y‖ ^ 2))
          have := abs_sub (u (x + y)) (u x)
          linarith
      _ ≤ A0 + A0 + A1 := by gcongr <;> [exact h.b0 _; exact h.b0 _]
      _ ≤ _ := by nlinarith

lemma integrable_jump (h : C2Bnd u A0 A1 A2) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : Integrable wt μ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)) μ := by
  refine Integrable.mono' (hμ.const_mul (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2))) ?_
    (ae_of_all _ fun y => ?_)
  · have hc : Continuous u := h.diff.continuous
    exact (Continuous.sub (Continuous.sub (hc.comp (continuous_const.add continuous_id))
      continuous_const) (Continuous.div ((fderiv ℝ u x).continuous) (by fun_prop)
        (fun y => by positivity))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact h.jump_bound x y

end C2Bnd


/-- the generator bound constant -/
noncomputable def KL (D : LevyData d) : ℝ := (d : ℝ) ^ 2 * ‖D.a‖ + ‖D.b‖ + (4 + 2 * (d : ℝ) ^ 2) * Wt D

lemma KL_nonneg (D : LevyData d) : 0 ≤ KL D := by
  unfold KL; have := Wt_nonneg D; positivity

lemma levyGen_bound (D : LevyData d) {u : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ}
    (h : C2Bnd u A0 A1 A2) (x : EuclideanSpace ℝ (Fin d)) :
    |levyGen D u x| ≤ KL D * (A0 + A1 + A2) := by
  have hA0 := h.A0_nonneg; have hA1 := h.A1_nonneg; have hA2 := h.a2
  have hW := Wt_nonneg D
  have ha := norm_nonneg D.a
  have hsum : |∑ i, ∑ j, (D.a (EuclideanSpace.single j 1)) i *
      fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)| ≤
      (d : ℝ) ^ 2 * (‖D.a‖ * A2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i j : Fin d, |(D.a (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)| ≤
        ‖D.a‖ * A2 := by
      intro i j
      rw [abs_mul]
      have e1 : |(D.a (EuclideanSpace.single j (1:ℝ))) i| ≤ ‖D.a‖ := by
        have := PiLp.norm_apply_le (D.a (EuclideanSpace.single j (1:ℝ))) i
        rw [Real.norm_eq_abs] at this
        refine this.trans ((D.a.le_opNorm _).trans ?_)
        simp
      exact mul_le_mul e1 (h.b2 x i j) (abs_nonneg _) ha
    calc ∑ i, |∑ j, _| ≤ ∑ i : Fin d, ∑ j : Fin d, ‖D.a‖ * A2 := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun j _ => this i j
      _ = _ := by simp; ring
  have hdrift : |fderiv ℝ u x D.b| ≤ A1 * ‖D.b‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ u x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h.b1 x) (norm_nonneg _))
  have hjump : |∫ y, (u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)) ∂D.μ| ≤
      (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * Wt D := by
    rw [← Real.norm_eq_abs, Wt, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (D.hμ.const_mul _) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact h.jump_bound x y)
  unfold levyGen EthierKurtz.diffusionOperator
  have hd2 : (0:ℝ) ≤ (d:ℝ) ^ 2 := by positivity
  have hb := norm_nonneg D.b
  calc _ ≤ |(1 / 2 : ℝ) * ∑ i, ∑ j, (D.a (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)| +
        |fderiv ℝ u x D.b| + |∫ y, (u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)) ∂D.μ| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (1 / 2) * ((d : ℝ) ^ 2 * (‖D.a‖ * A2)) + A1 * ‖D.b‖ +
          (4 * A0 + 3 * A1 + 2 * ((d : ℝ) ^ 2 * A2)) * Wt D := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
        gcongr
    _ ≤ _ := by
        unfold KL
        nlinarith [mul_nonneg hd2 (mul_nonneg ha hA2), mul_nonneg hd2 (mul_nonneg ha hA0),
          mul_nonneg hd2 (mul_nonneg ha hA1), mul_nonneg hb hA0, mul_nonneg hb hA2,
          mul_nonneg hW hA0, mul_nonneg hW hA1, mul_nonneg hW hA2,
          mul_nonneg hd2 (mul_nonneg hW hA0), mul_nonneg hd2 (mul_nonneg hW hA1),
          mul_nonneg hd2 (mul_nonneg hW hA2)]

lemma p2_sub {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x a b : EuclideanSpace ℝ (Fin d)) :
    p2 (fun x => u x - v x) x a b = p2 u x a b - p2 v x a b := by
  have hf : ∀ x, fderiv ℝ (fun x => u x - v x) x = fderiv ℝ u x - fderiv ℝ v x :=
    fun x => fderiv_fun_sub (diff_of_c2 hu x) (diff_of_c2 hv x)
  have h2 : (fun y => fderiv ℝ (fun x => u x - v x) y b) =
      fun y => fderiv ℝ u y b - fderiv ℝ v y b := by
    ext y; rw [hf]; rfl
  unfold p2
  rw [h2, fderiv_fun_sub (diffw_of_c2 hu b x) (diffw_of_c2 hv b x)]
  rfl

lemma C2Bnd.sub {u v : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 B0 B1 B2 : ℝ}
    (hu : C2Bnd u A0 A1 A2) (hv : C2Bnd v B0 B1 B2) :
    C2Bnd (fun x => u x - v x) (A0 + B0) (A1 + B1) (A2 + B2) := by
  have hf : ∀ x, fderiv ℝ (fun x => u x - v x) x = fderiv ℝ u x - fderiv ℝ v x :=
    fun x => fderiv_fun_sub (hu.diff x) (hv.diff x)
  refine ⟨hu.cd.sub hv.cd, fun x => ?_, fun x => ?_, fun x i j => ?_, add_nonneg hu.a2 hv.a2⟩
  · exact (abs_sub _ _).trans (add_le_add (hu.b0 x) (hv.b0 x))
  · rw [hf]; exact (norm_sub_le _ _).trans (add_le_add (hu.b1 x) (hv.b1 x))
  · rw [p2_sub hu.cd hv.cd]
    exact (abs_sub _ _).trans (add_le_add (hu.b2 x i j) (hv.b2 x i j))

lemma levyGen_sub (D : LevyData d) {u v : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 B0 B1 B2 : ℝ}
    (hu : C2Bnd u A0 A1 A2) (hv : C2Bnd v B0 B1 B2) (x : EuclideanSpace ℝ (Fin d)) :
    levyGen D (fun x => u x - v x) x = levyGen D u x - levyGen D v x := by
  have hf : ∀ x, fderiv ℝ (fun x => u x - v x) x = fderiv ℝ u x - fderiv ℝ v x :=
    fun x => fderiv_fun_sub (hu.diff x) (hv.diff x)
  have h3 : ∀ w w' : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y => fderiv ℝ (fun x => u x - v x) y w) x w' =
      fderiv ℝ (fun y => fderiv ℝ u y w) x w' - fderiv ℝ (fun y => fderiv ℝ v y w) x w' :=
    fun w w' => p2_sub hu.cd hv.cd x w' w
  unfold levyGen EthierKurtz.diffusionOperator
  simp only [h3]
  simp only [hf]
  have hi : ∀ y, u (x + y) - v (x + y) - (u x - v x) -
      (fderiv ℝ u x - fderiv ℝ v x) y / (1 + ‖y‖ ^ 2) =
      (u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)) -
      (v (x + y) - v x - fderiv ℝ v x y / (1 + ‖y‖ ^ 2)) := fun y => by
    simp only [ContinuousLinearMap.sub_apply]; ring
  simp only [hi]
  rw [integral_sub (hu.integrable_jump D.μ D.hμ x) (hv.integrable_jump D.μ D.hμ x)]
  generalize ∫ y, (u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)) ∂D.μ = Iu
  generalize ∫ y, (v (x + y) - v x - fderiv ℝ v x y / (1 + ‖y‖ ^ 2)) ∂D.μ = Iv
  simp only [ContinuousLinearMap.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

end LevyFeller

end ModBound


section ModCut

set_option linter.unusedSectionVars false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ZeroAtInfty ContDiff

namespace LevyFeller

variable {d : ℕ}

lemma mul_d1 {φ u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    ‖fderiv ℝ (fun y => φ y * u y) x‖ ≤ |φ x| * ‖fderiv ℝ u x‖ + |u x| * ‖fderiv ℝ φ x‖ := by
  rw [fderiv_fun_mul hφ hu]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

lemma mul_p2 {φ u : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) (hu : ContDiff ℝ 2 u)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    p2 (fun y => φ y * u y) x v w = fderiv ℝ φ x v * fderiv ℝ u x w + φ x * p2 u x v w +
      (fderiv ℝ u x v * fderiv ℝ φ x w + u x * p2 φ x v w) := by
  have dφ := diff_of_c2 hφ; have du := diff_of_c2 hu
  have hfun : (fun y => fderiv ℝ (fun y => φ y * u y) y w) =
      fun y => φ y * fderiv ℝ u y w + u y * fderiv ℝ φ y w := by
    ext y; rw [fderiv_fun_mul (dφ y) (du y)]; simp [smul_eq_mul]
  have e1 : DifferentiableAt ℝ (fun y => φ y * fderiv ℝ u y w) x := (dφ x).mul (diffw_of_c2 hu w x)
  have e2 : DifferentiableAt ℝ (fun y => u y * fderiv ℝ φ y w) x := (du x).mul (diffw_of_c2 hφ w x)
  unfold p2
  rw [hfun, fderiv_fun_add e1 e2,
    fderiv_fun_mul (dφ x) (diffw_of_c2 hu w x), fderiv_fun_mul (du x) (diffw_of_c2 hφ w x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma p2_comp_clm {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (x v w : EuclideanSpace ℝ (Fin d)) :
    p2 (fun y => g (L y)) x v w = p2 g (L x) (L v) (L w) := by
  have dg := diff_of_c2 hg
  have hfun : (fun y => fderiv ℝ (fun y => g (L y)) y w) = fun y => fderiv ℝ g (L y) (L w) := by
    ext y
    rw [show (fun y => g (L y)) = g ∘ L from rfl, fderiv_comp y (dg (L y)) L.differentiableAt, L.fderiv]
    rfl
  unfold p2
  rw [hfun, show (fun y => fderiv ℝ g (L y) (L w)) = (fun z => fderiv ℝ g z (L w)) ∘ L from rfl,
    fderiv_comp x (diffw_of_c2 hg (L w) (L x)) L.differentiableAt, L.fderiv]
  rfl

/-- the fixed bump -/
noncomputable def bump0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, by norm_num, by norm_num⟩

lemma bump0_smooth : ContDiff ℝ ∞ (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) :=
  (bump0 (d := d)).contDiff

lemma bump0_c2 : ContDiff ℝ 2 (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) :=
  bump0_smooth.of_le (WithTop.coe_le_coe.2 le_top)

lemma exists_bump_C2 : ∃ c1 c2 : ℝ, C2Bnd (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) 1 c1 c2 := by
  have hs := bump0_smooth (d := d)
  have hc : HasCompactSupport (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (bump0 (d := d)).hasCompactSupport
  let G := hc.toSchwartzMap hs
  have h1 : ∀ x, ‖fderiv ℝ (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤
      SchwartzMap.seminorm ℝ 0 1 G := fun x => by
    have h := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ G 1 x
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact h
  have h2 : ∀ x i j, |p2 (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) x (eb i) (eb j)| ≤
      SchwartzMap.seminorm ℝ 0 2 G := fun x i j => by
    have hD : ‖fderiv ℝ (fderiv ℝ (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ≤
        SchwartzMap.seminorm ℝ 0 2 G := by
      have h := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ G 2 x
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
      exact h
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ)) x :=
      diff1_of_c2 bump0_c2 x
    have hp : p2 (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) x (eb i) (eb j) =
        fderiv ℝ (fderiv ℝ (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ)) x (eb i) (eb j) := by
      unfold p2
      rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
      simp
    rw [hp, ← Real.norm_eq_abs]
    refine ((fderiv ℝ (fderiv ℝ (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ)) x (eb i)).le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ
      (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ)) x).le_opNorm _) (norm_nonneg _)).trans ?_
    simp [hD]
  refine ⟨SchwartzMap.seminorm ℝ 0 1 G, SchwartzMap.seminorm ℝ 0 2 G, ⟨bump0_c2, fun x => ?_, h1,
    h2, apply_nonneg _ _⟩⟩
  rw [abs_of_nonneg (bump0 (d := d)).nonneg]; exact (bump0 (d := d)).le_one

/-- scaled cutoff -/
noncomputable def chiK (k : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) (k⁻¹ • x)

lemma chiK_eq (k : ℝ) : (chiK (d := d) k) =
    fun x => (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ)
      ((k⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x) := rfl

lemma chiK_smooth (k : ℝ) : ContDiff ℝ ∞ (chiK (d := d) k) := by
  rw [chiK_eq]; exact bump0_smooth.comp (ContinuousLinearMap.contDiff _)

lemma chiK_nonneg (k : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ chiK k x := (bump0 (d := d)).nonneg
lemma chiK_le_one (k : ℝ) (x : EuclideanSpace ℝ (Fin d)) : chiK k x ≤ 1 := (bump0 (d := d)).le_one

lemma chiK_compact {k : ℝ} (hk : 0 < k) : HasCompactSupport (chiK (d := d) k) := by
  rw [chiK_eq]
  have := (bump0 (d := d)).hasCompactSupport
  exact this.comp_homeomorph ((Homeomorph.smulOfNeZero k⁻¹ (inv_ne_zero hk.ne')))

lemma chiK_one {k : ℝ} (hk : 0 < k) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < k) :
    ∀ᶠ y in 𝓝 x, chiK k y = 1 := by
  have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) k) := Metric.isOpen_ball
  filter_upwards [hopen.mem_nhds (by simpa using hx)] with y hy
  apply (bump0 (d := d)).one_of_mem_closedBall
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hk]
  simp only [Metric.mem_ball, dist_zero_right] at hy
  rw [inv_mul_le_iff₀ hk]; show ‖y‖ ≤ k * 1; linarith

lemma norm_smul_id_le (k : ℝ) :
    ‖k⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ |k⁻¹| := by
  refine (ContinuousLinearMap.opNorm_smul_le k⁻¹ (ContinuousLinearMap.id ℝ _)).trans ?_
  rw [Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le


lemma norm_eb (i : Fin d) : ‖eb i‖ = 1 := by simp [eb]

lemma chiK_d1 {c1 c2 : ℝ} (hb : C2Bnd (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) 1 c1 c2)
    {k : ℝ} (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ (chiK k) x‖ ≤ c1 := by
  have hc0 : 0 ≤ c1 := hb.A1_nonneg
  set L := k⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hL : ‖L‖ ≤ 1 := (norm_smul_id_le k).trans (by
    rw [abs_inv, abs_of_pos (by linarith)]; exact inv_le_one_of_one_le₀ hk)
  rw [chiK_eq, show (fun x => (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) (L x)) =
    (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) ∘ L from rfl,
    fderiv_comp x (hb.diff (L x)) L.differentiableAt, L.fderiv]
  calc _ ≤ ‖fderiv ℝ (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) (L x)‖ * ‖L‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ c1 * 1 := mul_le_mul (hb.b1 _) hL (norm_nonneg _) hc0
    _ = c1 := mul_one _

lemma chiK_p2 {c1 c2 : ℝ} (hb : C2Bnd (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) 1 c1 c2)
    {k : ℝ} (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |p2 (chiK k) x (eb i) (eb j)| ≤ (d : ℝ) ^ 2 * c2 := by
  set L := k⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hL : ‖L‖ ≤ 1 := (norm_smul_id_le k).trans (by
    rw [abs_inv, abs_of_pos (by linarith)]; exact inv_le_one_of_one_le₀ hk)
  have hLe : ∀ i, ‖L (eb i)‖ ≤ 1 := fun i => (L.le_opNorm _).trans (by rw [norm_eb]; simpa using hL)
  rw [chiK_eq, p2_comp_clm bump0_c2 L]
  refine (hb.p2_bound _ _ _).trans ?_
  have := hb.A2'_nonneg
  calc (d : ℝ) ^ 2 * c2 * ‖L (eb i)‖ * ‖L (eb j)‖ ≤ (d : ℝ) ^ 2 * c2 * 1 * 1 := by
        gcongr
        · exact hLe i
        · exact hLe j
    _ = _ := by ring

/-- cutoff approximation in C² bounds -/
theorem cut_approx {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ∀ ε > 0, ∃ R, ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      |u x| ≤ ε ∧ ‖fderiv ℝ u x‖ ≤ ε ∧ ∀ i j, |p2 u x (eb i) (eb j)| ≤ ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ε > 0, ∃ k : ℝ, 1 ≤ k ∧
      C2Bnd (fun x => (1 - chiK k x) * u x) (c * ε) (c * ε) (c * ε) := by
  obtain ⟨c1, c2, hb⟩ := exists_bump_C2 (d := d)
  have hc1 := hb.A1_nonneg
  have hc2 := hb.A2'_nonneg
  refine ⟨1 + 2 * c1 + (d : ℝ) ^ 2 * c2, by positivity, fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := hv ε hε
  set k := max R 1 + 1 with hk
  have hk1 : 1 ≤ k := by rw [hk]; linarith [le_max_right R 1]
  have hkR : R ≤ k := by rw [hk]; linarith [le_max_left R 1]
  have hk0 : 0 < k := by linarith
  set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => 1 - chiK k x
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.sub (chiK_smooth k)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  have hχ2 : ContDiff ℝ 2 (chiK (d := d) k) := (chiK_smooth k).of_le (WithTop.coe_le_coe.2 le_top)
  have hDφ : ∀ x, fderiv ℝ φ x = -fderiv ℝ (chiK k) x := fun x => by
    show fderiv ℝ (fun x => 1 - chiK k x) x = _
    rw [fderiv_const_sub]
  have hp2φ : ∀ x a b, p2 φ x a b = -p2 (chiK k) x a b := fun x a b => by
    have : (fun y => fderiv ℝ φ y b) = fun y => -fderiv ℝ (chiK k) y b := by
      ext y; rw [hDφ]; rfl
    unfold p2; rw [this, fderiv_fun_neg]; rfl
  have hφb : ∀ x, |φ x| ≤ 1 := fun x => by
    have := chiK_nonneg (d := d) k x; have := chiK_le_one (d := d) k x
    simp only [φ]; rw [abs_le]; constructor <;> linarith
  have hc1n : ∀ x, ‖fderiv ℝ φ x‖ ≤ c1 := fun x => by rw [hDφ, norm_neg]; exact chiK_d1 hb hk1 x
  have hloc : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < k → (fun y => φ y * u y) =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    filter_upwards [chiK_one hk0 hx] with y hy
    simp [φ, hy]
  have hdu := diff_of_c2 hu
  have hdφ := diff_of_c2 hφ2
  refine ⟨k, hk1, hφ2.mul hu, fun x => ?_, fun x => ?_, fun x i j => ?_, by positivity⟩
  · rcases lt_or_ge ‖x‖ k with hx | hx
    · have := (hloc x hx).eq_of_nhds
      rw [this, abs_zero]; positivity
    · have := (hR x (hkR.trans hx)).1
      rw [abs_mul]
      calc |φ x| * |u x| ≤ 1 * ε := mul_le_mul (hφb x) this (abs_nonneg _) zero_le_one
        _ ≤ _ := by nlinarith
  · rcases lt_or_ge ‖x‖ k with hx | hx
    · rw [(hloc x hx).fderiv_eq, fderiv_const_apply, norm_zero]; positivity
    · obtain ⟨e0, e1, -⟩ := hR x (hkR.trans hx)
      refine (mul_d1 (hdφ x) (hdu x)).trans ?_
      calc |φ x| * ‖fderiv ℝ u x‖ + |u x| * ‖fderiv ℝ φ x‖ ≤ 1 * ε + ε * c1 := by
            gcongr
            · exact hφb x
            · exact hc1n x
        _ ≤ _ := by nlinarith
  · rcases lt_or_ge ‖x‖ k with hx | hx
    · have h2 : (fun y => fderiv ℝ (fun y => φ y * u y) y (eb j)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(hloc x hx).eventuallyEq_nhds] with y hy
        rw [hy.fderiv_eq]; simp
      unfold p2
      rw [h2.fderiv_eq]; simp; positivity
    · obtain ⟨e0, e1, e2⟩ := hR x (hkR.trans hx)
      rw [mul_p2 hφ2 hu, hp2φ]
      have t1 : |fderiv ℝ φ x (eb i)| ≤ c1 := by
        rw [← Real.norm_eq_abs]; exact ((fderiv ℝ φ x).le_opNorm _).trans (by rw [norm_eb, mul_one]; exact hc1n x)
      have t2 : |fderiv ℝ φ x (eb j)| ≤ c1 := by
        rw [← Real.norm_eq_abs]; exact ((fderiv ℝ φ x).le_opNorm _).trans (by rw [norm_eb, mul_one]; exact hc1n x)
      have t3 : |fderiv ℝ u x (eb j)| ≤ ε := by
        rw [← Real.norm_eq_abs]; exact ((fderiv ℝ u x).le_opNorm _).trans (by rw [norm_eb, mul_one]; exact e1)
      have t4 : |fderiv ℝ u x (eb i)| ≤ ε := by
        rw [← Real.norm_eq_abs]; exact ((fderiv ℝ u x).le_opNorm _).trans (by rw [norm_eb, mul_one]; exact e1)
      have t5 := e2 i j
      have t6 := chiK_p2 hb hk1 x i j
      have t7 := hφb x
      calc |fderiv ℝ φ x (eb i) * fderiv ℝ u x (eb j) + φ x * p2 u x (eb i) (eb j) +
            (fderiv ℝ u x (eb i) * fderiv ℝ φ x (eb j) + u x * -p2 (chiK k) x (eb i) (eb j))|
          ≤ c1 * ε + 1 * ε + (ε * c1 + ε * ((d : ℝ) ^ 2 * c2)) := by
            refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
              ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
            · rw [abs_mul]; exact mul_le_mul t1 t3 (abs_nonneg _) hc1
            · rw [abs_mul]; exact mul_le_mul t7 t5 (abs_nonneg _) zero_le_one
            · rw [abs_mul]; exact mul_le_mul t4 t2 (abs_nonneg _) hε.le
            · rw [abs_mul, abs_neg]; exact mul_le_mul e0 t6 (abs_nonneg _) hε.le
        _ = _ := by ring

end LevyFeller

end ModCut


section ModMol

set_option linter.unusedSectionVars false
open MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology RealInnerProductSpace ZeroAtInfty ContDiff Convolution

namespace LevyFeller

variable {d : ℕ}

lemma conv_precompR_eq {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] F')) :
    (ρ ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] F' →L[ℝ] F').precompR (EuclideanSpace ℝ (Fin d)), volume] G) =
      (ρ ⋆[lsmul ℝ ℝ, volume] G) := by
  ext1 x
  rw [convolution_def, convolution_def]
  congr 1

lemma hasFDerivAt_mol {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (hρ : LocallyIntegrable ρ volume)
    {g : EuclideanSpace ℝ (Fin d) → F'} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (ρ ⋆[lsmul ℝ ℝ, volume] g) ((ρ ⋆[lsmul ℝ ℝ, volume] fderiv ℝ g) x) x := by
  have := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hρ hg x
  rwa [conv_precompR_eq] at this

lemma conv_apply_vec (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (hρ : LocallyIntegrable ρ volume)
    {G : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)} (hG : Continuous G)
    (hc : HasCompactSupport G) (x e : EuclideanSpace ℝ (Fin d)) :
    (ρ ⋆[lsmul ℝ ℝ, volume] G) x e = (ρ ⋆[lsmul ℝ ℝ, volume] (fun z => G z e)) x := by
  rw [convolution_def, convolution_def,
    integral_apply (hc.convolutionExists_right (lsmul ℝ ℝ) hρ hG x)]
  rfl

lemma unif_close {F' : Type*} [NormedAddCommGroup F'] {G : EuclideanSpace ℝ (Fin d) → F'}
    (hG : Continuous G) (hc : HasCompactSupport G) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : EuclideanSpace ℝ (Fin d), dist y x < δ → dist (G y) (G x) ≤ ε := by
  have hu : UniformContinuous G := hc.uniformContinuous_of_continuous hG
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  exact ⟨δ, hδ, fun x y hxy => (h hxy).le⟩


lemma p2_eq_zero_of_not_mem {g : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∉ tsupport g) (a b : EuclideanSpace ℝ (Fin d)) : p2 g z a b = 0 := by
  have h0 : g =ᶠ[𝓝 z] fun _ => 0 := by
    have : (tsupport g)ᶜ ∈ 𝓝 z := (isClosed_tsupport g).isOpen_compl.mem_nhds hz
    filter_upwards [this] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have h1 : (fun y => fderiv ℝ g y b) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h0.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]; simp
  unfold p2
  rw [h1.fderiv_eq]; simp

theorem mol_approx {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      C2Bnd (fun x => g x - h x) ε ε ε := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hD1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hDc : HasCompactSupport (fderiv ℝ g) := hc.fderiv (𝕜 := ℝ)
  have hq : ∀ b, ContDiff ℝ 1 (fun z => fderiv ℝ g z b) := fun b => hD1.clm_apply contDiff_const
  have hqc : ∀ b, HasCompactSupport (fun z => fderiv ℝ g z b) := fun b =>
    hDc.mono' (fun z hz => subset_tsupport _ (fun h0 => hz (by simp [h0])))
  have hDq : ∀ b, Continuous (fderiv ℝ (fun z => fderiv ℝ g z b)) := fun b =>
    (hq b).continuous_fderiv (by norm_num)
  have hDqc : ∀ b, HasCompactSupport (fderiv ℝ (fun z => fderiv ℝ g z b)) := fun b =>
    (hqc b).fderiv (𝕜 := ℝ)
  -- the vector of second partials
  set P : EuclideanSpace ℝ (Fin d) → (Fin d × Fin d → ℝ) := fun z ij => p2 g z (eb ij.1) (eb ij.2)
  have hPc : Continuous P := continuous_pi fun ij => (hDq (eb ij.2)).clm_apply continuous_const
  have hPs : HasCompactSupport P := hc.mono' (fun z hz => by
    by_contra hz'
    exact hz (funext fun ij => p2_eq_zero_of_not_mem hz' _ _))
  obtain ⟨δ0, hδ0, u0⟩ := unif_close (d := d) hg.continuous hc hε
  obtain ⟨δ1, hδ1, u1⟩ := unif_close (d := d) hD1.continuous hDc hε
  obtain ⟨δ2, hδ2, u2⟩ := unif_close (d := d) hPc hPs hε
  set δ := min δ0 (min δ1 δ2)
  have hδ : 0 < δ := lt_min hδ0 (lt_min hδ1 hδ2)
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨δ / 2, δ, by positivity, by linarith⟩
  set ρ := φ.normed volume
  have hρi : LocallyIntegrable ρ volume := (φ.contDiff_normed (n := 0)).continuous.locallyIntegrable
  set h := ρ ⋆[lsmul ℝ ℝ, volume] g
  have hDh : fderiv ℝ h = ρ ⋆[lsmul ℝ ℝ, volume] fderiv ℝ g := by
    ext1 x; exact (hasFDerivAt_mol ρ hρi hg1 hc x).fderiv
  have hp2h : ∀ x a b, p2 h x a b = (ρ ⋆[lsmul ℝ ℝ, volume] (fun z => p2 g z a b)) x := by
    intro x a b
    have e1 : (fun y => fderiv ℝ h y b) = ρ ⋆[lsmul ℝ ℝ, volume] (fun z => fderiv ℝ g z b) := by
      ext1 y; rw [hDh, conv_apply_vec ρ hρi hD1.continuous hDc]
    unfold p2
    rw [e1, (hasFDerivAt_mol ρ hρi (hq b) (hqc b) x).fderiv,
      conv_apply_vec ρ hρi (hDq b) (hDqc b)]
  have hsm : ContDiff ℝ ∞ h :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
      hg.continuous.locallyIntegrable
  refine ⟨h, hsm, φ.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hc, ?_⟩
  have hball : ∀ x y : EuclideanSpace ℝ (Fin d), y ∈ Metric.ball x φ.rOut → dist y x < δ :=
    fun x y hy => hy
  have hh2 : ContDiff ℝ 2 h := hsm.of_le (WithTop.coe_le_coe.2 le_top)
  refine ⟨hg.sub hh2, fun x => ?_, fun x => ?_, fun x i j => ?_, hε.le⟩
  · rw [← Real.dist_eq, dist_comm]
    exact ContDiffBump.dist_normed_convolution_le hg.continuous.aestronglyMeasurable
      (fun y hy => u0 x y ((hball x y hy).trans_le (min_le_left _ _)))
  · rw [fderiv_fun_sub ((diff_of_c2 hg) x) ((diff_of_c2 hh2) x), hDh, ← dist_eq_norm, dist_comm]
    exact ContDiffBump.dist_normed_convolution_le hD1.continuous.aestronglyMeasurable
      (fun y hy => u1 x y ((hball x y hy).trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  · rw [p2_sub hg hh2, hp2h, ← Real.dist_eq, dist_comm]
    have hPij : Continuous (fun z => p2 g z (eb i) (eb j)) :=
      (continuous_apply (i, j)).comp hPc
    exact ContDiffBump.dist_normed_convolution_le hPij.aestronglyMeasurable
      (fun y hy => (dist_le_pi_dist (P y) (P x) (i, j)).trans
        (u2 x y ((hball x y hy).trans_le ((min_le_right _ _).trans (min_le_right _ _)))))

end LevyFeller

end ModMol


section ModApprox

set_option linter.unusedSectionVars false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace ZeroAtInfty ContDiff

namespace LevyFeller

variable {d : ℕ}

/-- C² functions whose value, gradient and second partials vanish at infinity -/
structure C2V (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  cd : ContDiff ℝ 2 u
  v : ∀ ε > 0, ∃ R, ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      |u x| ≤ ε ∧ ‖fderiv ℝ u x‖ ≤ ε ∧ ∀ i j, |p2 u x (eb i) (eb j)| ≤ ε

lemma C2Bnd.congr {u u' : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 : ℝ} (h : C2Bnd u A0 A1 A2)
    (he : ∀ x, u x = u' x) : C2Bnd u' A0 A1 A2 := by
  have : u = u' := funext he
  subst this; exact h

lemma C2Bnd.mono {u : EuclideanSpace ℝ (Fin d) → ℝ} {A0 A1 A2 B0 B1 B2 : ℝ} (h : C2Bnd u A0 A1 A2)
    (h0 : A0 ≤ B0) (h1 : A1 ≤ B1) (h2 : A2 ≤ B2) : C2Bnd u B0 B1 B2 :=
  ⟨h.cd, fun x => (h.b0 x).trans h0, fun x => (h.b1 x).trans h1, fun x i j => (h.b2 x i j).trans h2,
    h.a2.trans h2⟩

lemma C2Bnd.zero : C2Bnd (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ)) 0 0 0 := by
  refine ⟨contDiff_const, fun x => by simp, fun x => by simp, fun x i j => ?_, le_rfl⟩
  unfold p2; simp

/-- approximation of C2V functions by smooth compactly supported ones, in C² bounds -/
theorem approx_cc {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      C2Bnd (fun x => u x - h x) ε ε ε := by
  obtain ⟨c, hc, hcut⟩ := cut_approx hu.cd hu.v
  have hε1 : 0 < ε / (2 * (c + 1)) := by positivity
  obtain ⟨k, hk1, hU⟩ := hcut _ hε1
  have hk0 : 0 < k := by linarith
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => chiK k x * u x
  have hg : ContDiff ℝ 2 g := ((chiK_smooth k).of_le (WithTop.coe_le_coe.2 le_top)).mul hu.cd
  have hgc : HasCompactSupport g := (chiK_compact hk0).mul_right
  obtain ⟨h, hsm, hhc, hV⟩ := mol_approx hg hgc (ε := ε / 2) (by positivity)
  refine ⟨h, hsm, hhc, ?_⟩
  have hW := hU.sub (C2Bnd.zero.sub hV)
  have hce : c * (ε / (2 * (c + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine (hW.mono (by linarith) (by linarith) (by linarith)).congr fun x => ?_
  simp only [g]; ring


lemma bound_of_vanish {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F)
    (hv : ∀ ε > 0, ∃ R, ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ → |F x| ≤ ε) :
    ∃ N, 0 ≤ N ∧ ∀ x, |F x| ≤ N := by
  obtain ⟨R, hR⟩ := hv 1 one_pos
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨max C 1, le_trans zero_le_one (le_max_right _ _), fun x => ?_⟩
  rcases le_or_gt ‖x‖ R with hx | hx
  · have := hC x (by simpa using hx); rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · exact (hR x hx.le).trans (le_max_right _ _)

lemma p2_continuous {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (a b : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x => p2 u x a b) := by
  have hq : ContDiff ℝ 1 (fun z => fderiv ℝ u z b) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact (hq.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma C2V.bnd {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) : ∃ N0 N1 N2, C2Bnd u N0 N1 N2 := by
  obtain ⟨N0, -, h0⟩ := bound_of_vanish hu.cd.continuous (fun ε hε => by
    obtain ⟨R, hR⟩ := hu.v ε hε; exact ⟨R, fun x hx => (hR x hx).1⟩)
  have hc1 : Continuous (fun x => ‖fderiv ℝ u x‖) := (hu.cd.continuous_fderiv (by norm_num)).norm
  obtain ⟨N1, -, h1⟩ := bound_of_vanish hc1 (fun ε hε => by
    obtain ⟨R, hR⟩ := hu.v ε hε; exact ⟨R, fun x hx => by rw [abs_norm]; exact (hR x hx).2.1⟩)
  have hij : ∀ i j : Fin d, ∃ N, 0 ≤ N ∧ ∀ x, |p2 u x (eb i) (eb j)| ≤ N := fun i j =>
    bound_of_vanish (p2_continuous hu.cd _ _) (fun ε hε => by
      obtain ⟨R, hR⟩ := hu.v ε hε; exact ⟨R, fun x hx => (hR x hx).2.2 i j⟩)
  choose N hN0 hN using hij
  refine ⟨N0, N1, ∑ i, ∑ j, N i j, ⟨hu.cd, h0, fun x => ?_, fun x i j => ?_,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hN0 i j⟩⟩
  · have := h1 x; rwa [abs_norm] at this
  · refine (hN i j x).trans ?_
    calc N i j ≤ ∑ j', N i j' := Finset.single_le_sum (fun j' _ => hN0 i j') (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', N i' j' := Finset.single_le_sum (f := fun i' => ∑ j', N i' j')
          (fun i' _ => Finset.sum_nonneg fun j' _ => hN0 i' j') (Finset.mem_univ i)


lemma tendsto_cocompact_of_vanish {F' : Type*} [NormedAddCommGroup F']
    {F : EuclideanSpace ℝ (Fin d) → F'}
    (hv : ∀ ε > 0, ∃ R, ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ → ‖F x‖ ≤ ε) :
    Tendsto F (cocompact _) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := hv (ε / 2) (by positivity)
  rw [eventually_comap]
  filter_upwards [eventually_ge_atTop R] with r hr x hx
  rw [dist_zero_right]
  exact (hR x (hx ▸ hr)).trans_lt (by linarith)

lemma C2V.tendsto {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) : Tendsto u (cocompact _) (𝓝 0) :=
  tendsto_cocompact_of_vanish fun ε hε => by
    obtain ⟨R, hR⟩ := hu.v ε hε; exact ⟨R, fun x hx => by rw [Real.norm_eq_abs]; exact (hR x hx).1⟩

lemma C2V.tendsto1 {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) :
    Tendsto (fderiv ℝ u) (cocompact _) (𝓝 0) :=
  tendsto_cocompact_of_vanish fun ε hε => by
    obtain ⟨R, hR⟩ := hu.v ε hε; exact ⟨R, fun x hx => (hR x hx).2.1⟩

lemma levyGen_eq (D : LevyData d) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    levyGen D u x = (1 / 2) * (∑ i, ∑ j, (D.a (eb j)) i * p2 u x (eb i) (eb j)) +
      fderiv ℝ u x D.b + ∫ y, (u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)) ∂D.μ := rfl

lemma levyGen_continuous (D : LevyData d) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) :
    Continuous (levyGen D u) := by
  obtain ⟨N0, N1, N2, hN⟩ := hu.bnd
  have hD : Continuous (fderiv ℝ u) := hu.cd.continuous_fderiv (by norm_num)
  have h1 : Continuous fun x => (1 / 2 : ℝ) * (∑ i, ∑ j, (D.a (eb j)) i * p2 u x (eb i) (eb j)) :=
    continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_const.mul (p2_continuous hu.cd _ _))
  have h2 : Continuous fun x => fderiv ℝ u x D.b := hD.clm_apply continuous_const
  have h3 : Continuous fun x => ∫ y, (u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)) ∂D.μ := by
    refine continuous_of_dominated (bound := fun y => (4 * N0 + 3 * N1 + 2 * ((d : ℝ) ^ 2 * N2)) * wt y)
      (fun x => (hN.integrable_jump D.μ D.hμ x).aestronglyMeasurable)
      (fun x => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hN.jump_bound x y)
      (D.hμ.const_mul _) (ae_of_all _ fun y => ?_)
    have hc := hu.cd.continuous
    exact ((hc.comp (continuous_id.add continuous_const)).sub hc).sub
      ((hD.clm_apply continuous_const).div_const _)
  have := (h1.add h2).add h3
  refine this.congr fun x => ?_
  rw [levyGen_eq]; try rfl

lemma levyGen_tendsto (D : LevyData d) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) :
    Tendsto (levyGen D u) (cocompact _) (𝓝 0) := by
  obtain ⟨N0, N1, N2, hN⟩ := hu.bnd
  have hcc : IsCountablyGenerated (cocompact (EuclideanSpace ℝ (Fin d))) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]; infer_instance
  have hp2 : ∀ i j, Tendsto (fun x => p2 u x (eb i) (eb j)) (cocompact _) (𝓝 0) := fun i j =>
    tendsto_cocompact_of_vanish fun ε hε => by
      obtain ⟨R, hR⟩ := hu.v ε hε; exact ⟨R, fun x hx => by rw [Real.norm_eq_abs]; exact (hR x hx).2.2 i j⟩
  have h1 : Tendsto (fun x => (1 / 2 : ℝ) * (∑ i, ∑ j, (D.a (eb j)) i * p2 u x (eb i) (eb j)))
      (cocompact _) (𝓝 0) := by
    have := (tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ =>
      (hp2 i j).const_mul ((D.a (eb j)) i)).const_mul (1 / 2 : ℝ)
    simpa using this
  have h2 : Tendsto (fun x => fderiv ℝ u x D.b) (cocompact _) (𝓝 0) := by
    have := ((ContinuousLinearMap.apply ℝ ℝ D.b).continuous.tendsto _).comp hu.tendsto1
    simp only [map_zero] at this
    exact this
  have h3 : Tendsto (fun x => ∫ y, (u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)) ∂D.μ)
      (cocompact _) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂D.μ := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => (4 * N0 + 3 * N1 + 2 * ((d : ℝ) ^ 2 * N2)) * wt y)
      (Eventually.of_forall fun x => (hN.integrable_jump D.μ D.hμ x).aestronglyMeasurable)
      (Eventually.of_forall fun x => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]; exact hN.jump_bound x y)
      (D.hμ.const_mul _) (ae_of_all _ fun y => ?_)
    have ha : Tendsto (fun x => u (x + y)) (cocompact _) (𝓝 0) :=
      hu.tendsto.comp (Homeomorph.addRight y).isClosedEmbedding.tendsto_cocompact
    have hb := hu.tendsto
    have hc : Tendsto (fun x => fderiv ℝ u x y / (1 + ‖y‖ ^ 2)) (cocompact _) (𝓝 0) := by
      have := (((ContinuousLinearMap.apply ℝ ℝ y).continuous.tendsto _).comp hu.tendsto1).div_const
        (1 + ‖y‖ ^ 2)
      simpa using this
    simpa using (ha.sub hb).sub hc
  have := (h1.add h2).add h3
  simp only [add_zero] at this
  refine this.congr fun x => ?_
  rw [levyGen_eq]; try rfl

/-- the generator image as a `C₀` function -/
noncomputable def genC (D : LevyData d) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) :
    C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  ⟨⟨levyGen D u, levyGen_continuous D hu⟩, levyGen_tendsto D hu⟩

lemma genC_apply (D : LevyData d) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) (x : EuclideanSpace ℝ (Fin d)) :
    genC D hu x = levyGen D u x := rfl

end LevyFeller

end ModApprox


section ModDynkin

set_option linter.unusedSectionVars false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace ZeroAtInfty ContDiff

namespace LevyFeller

variable {d : ℕ}

namespace LevyData

variable (D : LevyData d)

lemma T_sub_norm {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    ‖D.T s' f - D.T s f‖ ≤ ‖D.T (s' - s) f - f‖ := by
  have : D.T s' = (D.T s).comp (D.T (s' - s)) := by
    rw [← D.T_add hs (by linarith)]; congr 1; ring
  rw [this, ContinuousLinearMap.comp_apply, ← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_convCLM_le _))

lemma T_continuousOn (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    ContinuousOn (fun s => D.T s f) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  have hc := D.T_strongCont f
  rw [Metric.tendsto_nhdsWithin_nhds] at hc
  obtain ⟨δ, hδ, hδc⟩ := hc ε hε
  refine ⟨δ, hδ, fun s' hs' hd => ?_⟩
  rw [dist_eq_norm]
  rcases lt_trichotomy s s' with h | h | h
  · refine (D.T_sub_norm hs h.le f).trans_lt ?_
    have := hδc (x := s' - s) (by simp [h]) (by rw [Real.dist_eq] at hd ⊢; simpa using hd)
    rwa [dist_eq_norm] at this
  · subst h; simpa using hε
  · rw [← norm_neg, neg_sub]
    refine (D.T_sub_norm hs' h.le f).trans_lt ?_
    have := hδc (x := s - s') (by simp [h]) (by
      rw [Real.dist_eq] at hd ⊢; rw [abs_sub_comm] at hd; simpa using hd)
    rwa [dist_eq_norm] at this

end LevyData

/-- C_c^∞ functions are C2V -/
lemma C2V_of_cc {h : EuclideanSpace ℝ (Fin d) → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    C2V h := by
  refine ⟨hs.of_le (WithTop.coe_le_coe.2 le_top), fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨R + 1, fun x hx => ?_⟩
  have hx' : x ∉ tsupport h := fun hm => by
    have := hR hm; simp at this; linarith
  have h0 : h =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hx'] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  refine ⟨by rw [h0.eq_of_nhds, abs_zero]; exact hε.le, by
    rw [h0.fderiv_eq, fderiv_const_apply, norm_zero]; exact hε.le, fun i j => by
    rw [p2_eq_zero_of_not_mem hx', abs_zero]; exact hε.le⟩

/-- the `C₀` function of a C2V function -/
noncomputable def c0Of {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) : C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  ⟨⟨u, hu.cd.continuous⟩, hu.tendsto⟩

lemma c0Of_apply {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) (x : EuclideanSpace ℝ (Fin d)) :
    c0Of hu x = u x := rfl


lemma eval_continuous (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun φ : C₀(EuclideanSpace ℝ (Fin d), ℝ) => φ x) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun a b => ?_)
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, ← ZeroAtInftyContinuousMap.sub_apply,
    ← Real.norm_eq_abs]
  exact c0_bound _ _

lemma eval_le (φ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) : |φ x| ≤ ‖φ‖ := by
  rw [← Real.norm_eq_abs]; exact c0_bound _ _

lemma T_eval_le (D : LevyData d) (s : ℝ) (φ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    |D.T s φ x| ≤ ‖φ‖ :=
  (eval_le _ x).trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_convCLM_le _)))

/-- Dynkin's formula for a pair `(f, g)` given the uniform generator convergence. -/
theorem dynkin_of_gen (D : LevyData d) (f g : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hgen : ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖h⁻¹ • (D.T h f - f) - g‖ ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    D.T t f x - f x = ∫ s in (0 : ℝ)..t, D.T s g x := by
  have hF : ContinuousOn (fun s => D.T s f x) (Icc 0 t) :=
    ((eval_continuous x).comp_continuousOn (D.T_continuousOn f)).mono Icc_subset_Ici_self
  have hG : ContinuousOn (fun s => D.T s g x) (Icc 0 t) :=
    ((eval_continuous x).comp_continuousOn (D.T_continuousOn g)).mono Icc_subset_Ici_self
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hF ?_
    (hG.intervalIntegrable_of_Icc ht)
  · rw [key]; simp [D.T_zero]
  intro s hs
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.diff_singleton_eq_self (show s ∉ Ioi s from lt_irrefl s),
    Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hev := hgen (ε / 2) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδh⟩ := hev
  refine ⟨δ, hδ, fun y hy hyd => ?_⟩
  have hη : 0 < y - s := sub_pos.2 hy
  have hηd : dist (y - s) 0 < δ := by rw [Real.dist_eq] at hyd ⊢; simpa using hyd
  have hb := hδh hηd hη
  have hsplit : D.T y f = D.T s (D.T (y - s) f) := by
    rw [← ContinuousLinearMap.comp_apply, ← D.T_add hs.1.le hη.le]; congr 1; ring
  rw [slope_def_field, hsplit, Real.dist_eq]
  have e : ((D.T s) ((D.T (y - s)) f) x - (D.T s) f x) / (y - s) - (D.T s) g x =
      D.T s ((y - s)⁻¹ • (D.T (y - s) f - f) - g) x := by
    simp only [map_sub, map_smul, ZeroAtInftyContinuousMap.sub_apply,
      ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
    field_simp
  rw [e]
  exact (T_eval_le D s _ x).trans_lt (by linarith)


lemma gen_cc_norm (D : LevyData d) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hs : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖t⁻¹ • (D.T t (c0Of (C2V_of_cc hs hc)) - c0Of (C2V_of_cc hs hc)) - genC D (C2V_of_cc hs hc)‖ ≤ ε := by
  intro ε hε
  filter_upwards [gen_cc D h hs hc (c0Of (C2V_of_cc hs hc)) (fun x => rfl) ε hε] with t ht
  refine LevyData.c0_norm_le _ hε.le fun x => ?_
  rw [Real.norm_eq_abs]
  simpa [genC_apply] using ht x

/-- Dynkin's formula implies uniform generator convergence. -/
theorem gen_of_dynkin (D : LevyData d) (f g : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hdyn : ∀ t : ℝ, 0 ≤ t → ∀ x, D.T t f x - f x = ∫ s in (0 : ℝ)..t, D.T s g x) :
    Tendsto (fun t : ℝ => t⁻¹ • (D.T t f - f)) (𝓝[>] (0 : ℝ)) (𝓝 g) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hc := D.T_strongCont g
  rw [Metric.tendsto_nhdsWithin_nhds] at hc
  obtain ⟨δ, hδ, hδc⟩ := hc (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  have ht0 : 0 < t := ht
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (LevyData.c0_norm_le _ (by positivity : (0:ℝ) ≤ ε / 2) fun x => ?_) (by linarith)
  have hG : ContinuousOn (fun s => D.T s g x) (Icc 0 t) :=
    ((eval_continuous x).comp_continuousOn (D.T_continuousOn g)).mono Icc_subset_Ici_self
  have hint := hG.intervalIntegrable_of_Icc (μ := volume) ht0.le
  have e : (t⁻¹ • (D.T t f - f) - g) x = t⁻¹ * ∫ s in (0 : ℝ)..t, (D.T s g x - g x) := by
    rw [intervalIntegral.integral_sub hint (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const,
      ← hdyn t ht0.le x]
    simp only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul,
      sub_zero]
    field_simp
  rw [e, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos ht0]
  have hb : ‖∫ s in (0 : ℝ)..t, (D.T s g x - g x)‖ ≤ ε / 2 * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le ht0.le] at hs
    rcases eq_or_lt_of_le hs.1.le with h0 | h0
    · subst h0; simp [D.T_zero]; positivity
    · have hsd : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos h0]
        rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htd
        linarith [hs.2]
      have := hδc h0 hsd
      rw [dist_eq_norm] at this
      rw [← ZeroAtInftyContinuousMap.sub_apply]
      exact (c0_bound _ _).trans this.le
  rw [sub_zero, abs_of_pos ht0] at hb
  calc t⁻¹ * ‖∫ s in (0 : ℝ)..t, (D.T s g x - g x)‖ ≤ t⁻¹ * (ε / 2 * t) := by gcongr
    _ = ε / 2 := by field_simp


lemma eq_zero_of_abs_le_mul {Φ C : ℝ} (hC : 0 ≤ C) (h : ∀ ε > 0, |Φ| ≤ C * ε) : Φ = 0 := by
  by_contra hΦ
  have hp : 0 < |Φ| := abs_pos.2 hΦ
  have := h (|Φ| / (2 * (C + 1))) (by positivity)
  have h2 : C * (|Φ| / (2 * (C + 1))) < |Φ| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

lemma c0_sub_norm_le {u h : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) (hh : C2V h) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ x, |u x - h x| ≤ ε) : ‖c0Of hu - c0Of hh‖ ≤ ε :=
  LevyData.c0_norm_le _ hε fun x => by
    rw [ZeroAtInftyContinuousMap.sub_apply, Real.norm_eq_abs]; exact hb x

lemma genC_sub_norm_le (D : LevyData d) {u h : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) (hh : C2V h)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : C2Bnd (fun x => u x - h x) ε ε ε) :
    ‖genC D hu - genC D hh‖ ≤ KL D * (ε + ε + ε) := by
  obtain ⟨N0, N1, N2, hN⟩ := hu.bnd
  obtain ⟨M0, M1, M2, hM⟩ := hh.bnd
  refine LevyData.c0_norm_le _ (mul_nonneg (KL_nonneg D) (by positivity)) fun x => ?_
  rw [ZeroAtInftyContinuousMap.sub_apply, genC_apply, genC_apply, Real.norm_eq_abs,
    ← levyGen_sub D hN hM]
  exact levyGen_bound D hb x

/-- Dynkin's formula on the full Ĉ² class. -/
theorem dynkin_C2V (D : LevyData d) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    D.T t (c0Of hu) x - c0Of hu x = ∫ s in (0 : ℝ)..t, D.T s (genC D hu) x := by
  rw [← sub_eq_zero]
  refine eq_zero_of_abs_le_mul (C := 2 + t * (3 * KL D)) (by have := KL_nonneg D; positivity)
    fun ε hε => ?_
  obtain ⟨h, hs, hc, hb⟩ := approx_cc hu hε
  have hh := C2V_of_cc hs hc
  have dh := dynkin_of_gen D (c0Of hh) (genC D hh) (gen_cc_norm D hs hc) ht x
  have n1 := c0_sub_norm_le hu hh hε.le (fun x => hb.b0 x)
  have n2 := genC_sub_norm_le D hu hh hε.le hb
  have hG : ∀ (g : C₀(EuclideanSpace ℝ (Fin d), ℝ)), IntervalIntegrable (fun s => D.T s g x) volume 0 t :=
    fun g => (((eval_continuous x).comp_continuousOn (D.T_continuousOn g)).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have e : D.T t (c0Of hu) x - c0Of hu x - ∫ s in (0 : ℝ)..t, D.T s (genC D hu) x =
      (D.T t (c0Of hu - c0Of hh) x - (c0Of hu - c0Of hh) x) -
        ∫ s in (0 : ℝ)..t, D.T s (genC D hu - genC D hh) x := by
    have : ∫ s in (0 : ℝ)..t, D.T s (genC D hu - genC D hh) x =
        (∫ s in (0 : ℝ)..t, D.T s (genC D hu) x) - ∫ s in (0 : ℝ)..t, D.T s (genC D hh) x := by
      rw [← intervalIntegral.integral_sub (hG _) (hG _)]
      congr 1; ext s
      simp [map_sub]
    rw [this, ← dh]
    simp only [map_sub, ZeroAtInftyContinuousMap.sub_apply]
    ring
  rw [e]
  have i1 : |D.T t (c0Of hu - c0Of hh) x - (c0Of hu - c0Of hh) x| ≤ 2 * ε := by
    have a := T_eval_le D t (c0Of hu - c0Of hh) x
    have b := eval_le (c0Of hu - c0Of hh) x
    calc _ ≤ |D.T t (c0Of hu - c0Of hh) x| + |(c0Of hu - c0Of hh) x| := abs_sub _ _
      _ ≤ ε + ε := add_le_add (a.trans n1) (b.trans n1)
      _ = 2 * ε := by ring
  have i2 : |∫ s in (0 : ℝ)..t, D.T s (genC D hu - genC D hh) x| ≤ t * (3 * KL D) * ε := by
    rw [← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun s => D.T s (genC D hu - genC D hh) x) (C := KL D * (ε + ε + ε)) fun s _ => by
        rw [Real.norm_eq_abs]; exact (T_eval_le D s _ x).trans n2
    rw [sub_zero, abs_of_nonneg ht] at this
    calc _ ≤ KL D * (ε + ε + ε) * t := this
      _ = _ := by ring
  calc _ ≤ |D.T t (c0Of hu - c0Of hh) x - (c0Of hu - c0Of hh) x| +
        |∫ s in (0 : ℝ)..t, D.T s (genC D hu - genC D hh) x| := abs_sub _ _
    _ ≤ 2 * ε + t * (3 * KL D) * ε := add_le_add i1 i2
    _ = _ := by ring

end LevyFeller

end ModDynkin


section ModGraph

set_option linter.unusedSectionVars false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace ZeroAtInfty ContDiff

namespace LevyFeller

variable {d : ℕ}

lemma exists_R_of_eventually {P : EuclideanSpace ℝ (Fin d) → Prop} (h : ∀ᶠ x in cocompact _, P x) :
    ∃ R, ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ → P x := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap,
    eventually_atTop] at h
  obtain ⟨R, hR⟩ := h
  exact ⟨R, fun x hx => hR ‖x‖ hx x rfl⟩

lemma norm_le_sum_coord (A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ‖A‖ ≤ ∑ i, |A (eb i)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _) fun v => ?_
  have hv : A v = ∑ i, v i * A (eb i) := by
    conv_lhs => rw [vec_expand v]
    simp [map_sum, map_smul]
  rw [hv, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := PiLp.norm_apply_le v i; rwa [Real.norm_eq_abs] at this

lemma ev_le_of_tendsto {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : Tendsto F (cocompact _) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in cocompact _, |F x| ≤ ε := by
  filter_upwards [(Metric.tendsto_nhds.1 h) ε hε] with x hx
  rw [Real.dist_eq, sub_zero] at hx; exact hx.le

lemma C2V_of_tendsto {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (h0 : Tendsto u (cocompact _) (𝓝 0))
    (h1 : ∀ i, Tendsto (fun x => fderiv ℝ u x (eb i)) (cocompact _) (𝓝 0))
    (h2 : ∀ i j, Tendsto (fun x => p2 u x (eb i) (eb j)) (cocompact _) (𝓝 0)) : C2V u := by
  have h1n : Tendsto (fun x => ‖fderiv ℝ u x‖) (cocompact _) (𝓝 0) := by
    have hs : Tendsto (fun x => ∑ i, |fderiv ℝ u x (eb i)|) (cocompact _) (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => (h1 i).abs
      simpa using this
    exact squeeze_zero (fun x => norm_nonneg _) (fun x => norm_le_sum_coord _) hs
  refine ⟨hu, fun ε hε => exists_R_of_eventually ?_⟩
  have e0 := ev_le_of_tendsto h0 hε
  have e1 := ev_le_of_tendsto h1n hε
  have e2 : ∀ᶠ x in cocompact _, ∀ i j, |p2 u x (eb i) (eb j)| ≤ ε := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    exact ev_le_of_tendsto (h2 i j) hε
  filter_upwards [e0, e1, e2] with x a b c
  exact ⟨a, by simpa using b, c⟩

lemma C2V_iff_ICTV {u : EuclideanSpace ℝ (Fin d) → ℝ} : C2V u ↔ EthierKurtz.IsCTwiceVanishing u := by
  constructor
  · intro hu
    refine ⟨hu.cd, hu.tendsto, fun i => ?_, fun i j => ?_⟩
    · refine squeeze_zero_norm (fun x => ?_) (hu.tendsto1.norm.congr' (Eventually.of_forall fun x => rfl)
        |>.trans (by simp))
      exact ((fderiv ℝ u x).le_opNorm _).trans (by simp)
    · exact tendsto_cocompact_of_vanish fun ε hε => by
        obtain ⟨R, hR⟩ := hu.v ε hε
        exact ⟨R, fun x hx => by rw [Real.norm_eq_abs]; exact (hR x hx).2.2 i j⟩
  · rintro ⟨hc, h0, h1, h2⟩
    exact C2V_of_tendsto hc h0 h1 h2


/-- the data built from the milestone hypotheses -/
noncomputable def mkData (a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hsym : ∀ u v, inner ℝ (a u) v = inner ℝ u (a v)) (hnonneg : ∀ u, 0 ≤ inner ℝ u (a u))
    (hfinite : Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) μ) : LevyData d where
  a := a
  b := b
  μ := μ.restrict {0}ᶜ
  hsym := hsym
  hnonneg := hnonneg
  hμ := hfinite.restrict
  hsf := by haveI := sigmaFinite_restrict_ne μ hfinite; infer_instance

lemma integral_restrict_ne (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Integrable F μ) (h0 : F 0 = 0) : ∫ y, F y ∂μ = ∫ y, F y ∂(μ.restrict {0}ᶜ) := by
  rw [← integral_add_compl (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))) hF]
  rw [setIntegral_eq_zero_of_forall_eq_zero (fun y hy => by rw [Set.mem_singleton_iff.1 hy, h0]),
    zero_add]

lemma levyGen_mkData {a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d)} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {hsym : ∀ u v, inner ℝ (a u) v = inner ℝ u (a v)} {hnonneg : ∀ u, 0 ≤ inner ℝ u (a u)}
    {hfinite : Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) μ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : C2V u) (x : EuclideanSpace ℝ (Fin d)) :
    levyGen (mkData a b μ hsym hnonneg hfinite) u x =
      EthierKurtz.diffusionOperator (fun _ => a) (fun _ => b) u x +
        ∫ y, (u (x + y) - u x - fderiv ℝ u x y / (1 + ‖y‖ ^ 2)) ∂μ := by
  obtain ⟨N0, N1, N2, hN⟩ := hu.bnd
  unfold levyGen
  congr 1
  symm
  exact integral_restrict_ne μ (hN.integrable_jump μ hfinite x) (by simp)

lemma mem_graph_iff {a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d)} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {hsym : ∀ u v, inner ℝ (a u) v = inner ℝ u (a v)} {hnonneg : ∀ u, 0 ≤ inner ℝ u (a u)}
    {hfinite : Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) μ}
    (fg : C₀(EuclideanSpace ℝ (Fin d), ℝ) × C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    fg ∈ EthierKurtz.homogeneousLevyGraph a b μ ↔
      ∃ hu : C2V (fg.1 : EuclideanSpace ℝ (Fin d) → ℝ),
        ∀ x, fg.2 x = levyGen (mkData a b μ hsym hnonneg hfinite) fg.1 x := by
  constructor
  · rintro ⟨hv, hg⟩
    have hu : C2V (fg.1 : EuclideanSpace ℝ (Fin d) → ℝ) := C2V_iff_ICTV.2 hv
    exact ⟨hu, fun x => by rw [hg x, levyGen_mkData hu]⟩
  · rintro ⟨hu, hg⟩
    exact ⟨C2V_iff_ICTV.1 hu, fun x => by rw [hg x, levyGen_mkData hu]⟩


/-- the set of pairs satisfying Dynkin's formula -/
def DynSet (D : LevyData d) : Set (C₀(EuclideanSpace ℝ (Fin d), ℝ) × C₀(EuclideanSpace ℝ (Fin d), ℝ)) :=
  {p | ∀ t : ℝ, 0 ≤ t → ∀ x, D.T t p.1 x - p.1 x = ∫ s in (0 : ℝ)..t, D.T s p.2 x}

lemma intT_intervalIntegrable (D : LevyData d) (g : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : IntervalIntegrable (fun s => D.T s g x) volume 0 t :=
  (((eval_continuous x).comp_continuousOn (D.T_continuousOn g)).mono
    Icc_subset_Ici_self).intervalIntegrable_of_Icc ht

lemma intT_continuous (D : LevyData d) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun g : C₀(EuclideanSpace ℝ (Fin d), ℝ) => ∫ s in (0 : ℝ)..t, D.T s g x) := by
  refine LipschitzWith.continuous (K := ⟨t, ht⟩) (LipschitzWith.of_dist_le_mul fun g g' => ?_)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (intT_intervalIntegrable D g ht x)
    (intT_intervalIntegrable D g' ht x), dist_eq_norm]
  have : ∀ s, D.T s g x - D.T s g' x = D.T s (g - g') x := fun s => by simp [map_sub]
  simp_rw [this]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun s => D.T s (g - g') x) (C := ‖g - g'‖) fun s _ => by
      rw [Real.norm_eq_abs]; exact T_eval_le D s _ x
  rw [sub_zero, abs_of_nonneg ht] at this
  rw [← Real.norm_eq_abs]
  calc _ ≤ ‖g - g'‖ * t := this
    _ = _ := by rw [mul_comm]; rfl

lemma DynSet_closed (D : LevyData d) : IsClosed (DynSet D) := by
  have : DynSet D = ⋂ t : {t : ℝ // 0 ≤ t}, ⋂ x : EuclideanSpace ℝ (Fin d),
      {p : C₀(EuclideanSpace ℝ (Fin d), ℝ) × C₀(EuclideanSpace ℝ (Fin d), ℝ) |
        D.T t p.1 x - p.1 x = ∫ s in (0 : ℝ)..t, D.T s p.2 x} := by
    ext p; simp [DynSet]
  rw [this]
  refine isClosed_iInter fun t => isClosed_iInter fun x => isClosed_eq ?_ ?_
  · exact ((eval_continuous x).comp ((D.T t).continuous.comp continuous_fst)).sub
      ((eval_continuous x).comp continuous_fst)
  · exact (intT_continuous D t.2 x).comp continuous_snd

lemma mem_DynSet_of_C2V (D : LevyData d) (f g : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hu : C2V (f : EuclideanSpace ℝ (Fin d) → ℝ)) (hg : ∀ x, g x = levyGen D f x) : (f, g) ∈ DynSet D := by
  have e1 : c0Of hu = f := by ext x; rfl
  have e2 : genC D hu = g := by ext x; rw [genC_apply, hg]
  intro t ht x
  have := dynkin_C2V D hu ht x
  rw [e1, e2] at this
  exact this

end LevyFeller

end ModGraph


section ModMoll2

set_option linter.unusedSectionVars false
open MeasureTheory Filter Set ContinuousLinearMap
open scoped NNReal ENNReal Topology RealInnerProductSpace ZeroAtInfty ContDiff Convolution

namespace LevyFeller

variable {d : ℕ}

/-- convolution of a `C₀` function with a compactly supported continuous kernel vanishes at infinity -/
lemma conv_tendsto {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    Tendsto ((f : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[lsmul ℝ ℝ, volume] k) (cocompact _) (𝓝 0) := by
  have hcc : IsCountablyGenerated (cocompact (EuclideanSpace ℝ (Fin d))) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]; infer_instance
  have hki : Integrable k volume := hk.integrable_of_hasCompactSupport hkc
  have h0 : (0 : ℝ) = ∫ _t : EuclideanSpace ℝ (Fin d), (0 : ℝ) := by simp
  have hdef : ((f : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[lsmul ℝ ℝ, volume] k) =
      fun x => ∫ t, f (x - t) * k t := by
    ext x; rw [convolution_lsmul_swap]; rfl
  rw [hdef, h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f‖ * |k t|) ?_ ?_
    (hki.abs.const_mul _) (ae_of_all _ fun t => ?_)
  · exact Eventually.of_forall fun x =>
      ((f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hk.aestronglyMeasurable)
  · exact Eventually.of_forall fun x => ae_of_all _ fun t => by
      rw [norm_mul, Real.norm_eq_abs (k t)]
      exact mul_le_mul_of_nonneg_right (c0_bound f _) (abs_nonneg _)
  · have h1 : Tendsto (fun x : EuclideanSpace ℝ (Fin d) => x - t) (cocompact _) (cocompact _) :=
      (Homeomorph.subRight t).isClosedEmbedding.tendsto_cocompact
    have := ((ZeroAtInftyContinuousMapClass.zero_at_infty f).comp h1).mul_const (k t)
    simpa using this


lemma lsmul_flip_eq : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
  ext a b; simp [mul_comm]

lemma C2V_mol (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    C2V ((f : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[lsmul ℝ ℝ, volume] φ.normed volume) := by
  set ρ := φ.normed volume
  have hρs : ContDiff ℝ ∞ ρ := φ.contDiff_normed
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hfi : LocallyIntegrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume := f.continuous.locallyIntegrable
  have hρ1 : ContDiff ℝ 1 ρ := hρs.of_le (WithTop.coe_le_coe.2 le_top)
  have hDρ : ContDiff ℝ 1 (fderiv ℝ ρ) := hρs.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
  have hDρc : HasCompactSupport (fderiv ℝ ρ) := hρc.fderiv (𝕜 := ℝ)
  have hq : ∀ b, ContDiff ℝ 1 (fun z => fderiv ℝ ρ z b) := fun b => hDρ.clm_apply contDiff_const
  have hqc : ∀ b, HasCompactSupport (fun z => fderiv ℝ ρ z b) := fun b =>
    hDρc.mono' (fun z hz => subset_tsupport _ (fun h0 => hz (by simp [h0])))
  have hDq : ∀ b, Continuous (fderiv ℝ (fun z => fderiv ℝ ρ z b)) := fun b =>
    (hq b).continuous_fderiv (by norm_num)
  have hDqc : ∀ b, HasCompactSupport (fderiv ℝ (fun z => fderiv ℝ ρ z b)) := fun b =>
    (hqc b).fderiv (𝕜 := ℝ)
  set h := (f : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[lsmul ℝ ℝ, volume] ρ
  have hDh : fderiv ℝ h = (f : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[lsmul ℝ ℝ, volume] fderiv ℝ ρ := by
    ext1 x; exact (hasFDerivAt_mol _ hfi hρ1 hρc x).fderiv
  have hD1 : ∀ b, (fun x => fderiv ℝ h x b) =
      (f : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[lsmul ℝ ℝ, volume] (fun z => fderiv ℝ ρ z b) := fun b => by
    ext1 x; rw [hDh, conv_apply_vec _ hfi hDρ.continuous hDρc]
  have hp2 : ∀ a b, (fun x => p2 h x a b) =
      (f : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[lsmul ℝ ℝ, volume] (fun z => p2 ρ z a b) := by
    intro a b; ext1 x
    unfold p2
    rw [hD1 b, (hasFDerivAt_mol _ hfi (hq b) (hqc b) x).fderiv,
      conv_apply_vec _ hfi (hDq b) (hDqc b)]
  refine C2V_of_tendsto (hρc.contDiff_convolution_right (lsmul ℝ ℝ) hfi
    (hρs.of_le (WithTop.coe_le_coe.2 le_top))) (conv_tendsto hρs.continuous hρc f) (fun i => ?_) (fun i j => ?_)
  · rw [hD1]
    exact conv_tendsto ((hq _).continuous) (hqc _) f
  · rw [hp2]
    exact conv_tendsto ((hDq _).clm_apply continuous_const)
      (((hDqc (eb j)).mono' (fun z hz => subset_tsupport _ (fun h0 => hz (by simp [h0]))))) f


section molF
variable (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))

lemma mol_swap (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    ((f : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[lsmul ℝ ℝ, volume] φ.normed volume) x =
      ∫ t, f (x - t) * φ.normed volume t := by
  rw [convolution_lsmul_swap]; rfl

lemma mol_integrable (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun t => f (x - t) * φ.normed volume t) volume := by
  have hi : Integrable (φ.normed volume) volume := φ.integrable_normed
  refine Integrable.bdd_mul hi ((f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (c := ‖f‖) (ae_of_all _ fun t => c0_bound f _)

/-- mollification as a `C₀`-valued map -/
noncomputable def molF (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) : C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  ⟨⟨(f : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[lsmul ℝ ℝ, volume] φ.normed volume,
    (C2V_mol f φ).cd.continuous⟩, (C2V_mol f φ).tendsto⟩

lemma molF_apply (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    molF φ f x = ∫ t, f (x - t) * φ.normed volume t := mol_swap φ f x

/-- mollification as a continuous linear map -/
noncomputable def molCLM : C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  LinearMap.mkContinuous
    { toFun := molF φ
      map_add' := fun f g => by
        ext x
        simp only [molF_apply, ZeroAtInftyContinuousMap.add_apply, add_mul]
        exact integral_add (mol_integrable φ f x) (mol_integrable φ g x)
      map_smul' := fun c f => by
        ext x
        simp only [molF_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc]
        exact integral_const_mul c _ }
    1 (fun f => by
      rw [one_mul]
      refine LevyData.c0_norm_le _ (norm_nonneg _) fun x => ?_
      change ‖molF φ f x‖ ≤ ‖f‖
      rw [molF_apply]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ t, ‖f (x - t) * φ.normed volume t‖ ≤ ∫ t, ‖f‖ * φ.normed volume t :=
            integral_mono (mol_integrable φ f x).norm (φ.integrable_normed.const_mul _) fun t => by
              rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t)]
              exact mul_le_mul_of_nonneg_right (c0_bound f _) (φ.nonneg_normed t)
        _ = ‖f‖ := by rw [integral_const_mul, φ.integral_normed, mul_one])

lemma molCLM_apply (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) : molCLM φ f = molF φ f := rfl

lemma T_molF (D : LevyData d) (s : ℝ) (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    D.T s (molF φ f) = molF φ (D.T s f) := by
  ext x
  rw [LevyData.T_apply, molF_apply]
  simp_rw [molF_apply, LevyData.T_apply]
  have hint : Integrable (Function.uncurry fun (y t : EuclideanSpace ℝ (Fin d)) =>
      f (x + y - t) * φ.normed volume t) ((D.lawAt s : Measure _).prod volume) := by
    refine Integrable.mono' ((integrable_const (‖f‖)).mul_prod φ.integrable_normed) ?_
      (ae_of_all _ fun z => ?_)
    · exact (Continuous.mul (f.continuous.comp ((continuous_const.add continuous_fst).sub continuous_snd))
        ((φ.contDiff_normed (n := 0)).continuous.comp continuous_snd)).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed _)]
      exact mul_le_mul_of_nonneg_right (c0_bound f _) (φ.nonneg_normed _)
  have e1 : ∀ y, ∫ t, f (x + y - t) * φ.normed volume t = ∫ t, f (x + y - t) * φ.normed volume t := fun y => rfl
  rw [integral_integral_swap hint]
  congr 1; ext t
  rw [← integral_mul_const]
  congr 1; ext y
  congr 2; abel

lemma molF_close (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)), ψ.rOut ≤ r → ‖molF ψ f - f‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (ZeroAtInftyContinuousMap.uniformContinuous f) ε hε
  refine ⟨δ / 2, by positivity, fun ψ hψ => LevyData.c0_norm_le _ hε.le fun x => ?_⟩
  rw [ZeroAtInftyContinuousMap.sub_apply, ← dist_eq_norm]
  have e : molF ψ f x = (ψ.normed volume ⋆[lsmul ℝ ℝ, volume] (f : EuclideanSpace ℝ (Fin d) → ℝ)) x := by
    change ((f : EuclideanSpace ℝ (Fin d) → ℝ) ⋆[lsmul ℝ ℝ, volume] ψ.normed volume) x = _
    rw [← convolution_flip, lsmul_flip_eq]
  rw [e]
  exact ContDiffBump.dist_normed_convolution_le f.continuous.aestronglyMeasurable
    (fun y hy => (h (lt_of_lt_of_le hy (by linarith))).le)

end molF


/-- every generator pair lies in the closure of the Ĉ² graph -/
theorem gen_mem_closure (D : LevyData d) (f g : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hfg : Tendsto (fun t : ℝ => t⁻¹ • (D.T t f - f)) (𝓝[>] (0 : ℝ)) (𝓝 g)) :
    (f, g) ∈ closure {p : C₀(EuclideanSpace ℝ (Fin d), ℝ) × C₀(EuclideanSpace ℝ (Fin d), ℝ) |
      ∃ _ : C2V (p.1 : EuclideanSpace ℝ (Fin d) → ℝ), ∀ x, p.2 x = levyGen D p.1 x} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r1, hr1, h1⟩ := molF_close f (ε := ε / 2) (by positivity)
  obtain ⟨r2, hr2, h2⟩ := molF_close g (ε := ε / 2) (by positivity)
  set r := min r1 r2
  have hr : 0 < r := lt_min hr1 hr2
  let ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨r / 2, r, by positivity, by linarith⟩
  have hu := C2V_mol f ψ
  set F := molF ψ f
  have hu' : C2V (F : EuclideanSpace ℝ (Fin d) → ℝ) := hu
  set G := genC D hu'
  have hG1 : Tendsto (fun t : ℝ => t⁻¹ • (D.T t F - F)) (𝓝[>] (0 : ℝ)) (𝓝 G) :=
    gen_of_dynkin D F G (mem_DynSet_of_C2V D F G hu' (fun x => rfl))
  have hG2 : Tendsto (fun t : ℝ => t⁻¹ • (D.T t F - F)) (𝓝[>] (0 : ℝ)) (𝓝 (molF ψ g)) := by
    have := ((molCLM ψ).continuous.tendsto g).comp hfg
    refine this.congr fun t => ?_
    simp only [Function.comp_apply, map_smul, map_sub, molCLM_apply, F, T_molF]
  have hGe : G = molF ψ g := tendsto_nhds_unique hG1 hG2
  refine ⟨(F, G), ⟨hu', fun x => rfl⟩, ?_⟩
  rw [Prod.dist_eq, hGe]
  refine max_lt ?_ ?_
  · rw [dist_comm, dist_eq_norm]
    exact (h1 ψ (min_le_left _ _)).trans_lt (by linarith)
  · rw [dist_comm, dist_eq_norm]
    exact (h2 ψ (min_le_right _ _)).trans_lt (by linarith)

end LevyFeller

end ModMoll2


section ModBp

set_option linter.unusedSectionVars false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace ZeroAtInfty ContDiff

namespace LevyFeller

variable {d : ℕ}

lemma chiK_C2Bnd {c1 c2 : ℝ} (hb : C2Bnd (bump0 (d := d) : EuclideanSpace ℝ (Fin d) → ℝ) 1 c1 c2)
    {k : ℝ} (hk : 1 ≤ k) : C2Bnd (chiK (d := d) k) 1 c1 ((d : ℝ) ^ 2 * c2) :=
  ⟨(chiK_smooth k).of_le (WithTop.coe_le_coe.2 le_top),
    fun x => by rw [abs_of_nonneg (chiK_nonneg k x)]; exact chiK_le_one k x,
    chiK_d1 hb hk, fun x i j => chiK_p2 hb hk x i j, hb.A2'_nonneg⟩

lemma levyGen_chiK_tendsto (D : LevyData d) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ => levyGen D (chiK ((n : ℝ) + 1)) x) atTop (𝓝 0) := by
  -- eventually the cutoff is identically one near `x`
  have hev : ∀ᶠ n : ℕ in atTop, ‖x‖ + 1 < (n : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ + 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hform : ∀ᶠ n : ℕ in atTop, levyGen D (chiK ((n : ℝ) + 1)) x =
      ∫ y, (chiK ((n : ℝ) + 1) (x + y) - 1) ∂D.μ := by
    filter_upwards [hev] with n hn
    set k : ℝ := (n : ℝ) + 1
    have hk0 : 0 < k := by positivity
    have hloc : chiK (d := d) k =ᶠ[𝓝 x] fun _ => 1 := chiK_one hk0 (by linarith)
    have hD : fderiv ℝ (chiK (d := d) k) x = 0 := by rw [hloc.fderiv_eq]; simp
    have hp2 : ∀ a b, p2 (chiK (d := d) k) x a b = 0 := fun a b => by
      have h1 : (fun y => fderiv ℝ (chiK (d := d) k) y b) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hloc.eventuallyEq_nhds] with y hy
        rw [hy.fderiv_eq]; simp
      unfold p2; rw [h1.fderiv_eq]; simp
    rw [levyGen_eq]
    simp only [hp2, hD, mul_zero, Finset.sum_const_zero, ContinuousLinearMap.zero_apply, zero_div,
      sub_zero, add_zero, zero_add, hloc.eq_of_nhds]
  rw [tendsto_congr' hform]
  have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂D.μ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => 2 * wt y) ?_ ?_
    (D.hμ.const_mul 2) (ae_of_all _ fun y => ?_)
  · exact Eventually.of_forall fun n =>
      (((chiK_smooth _).continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).aestronglyMeasurable
  · filter_upwards [hev] with n hn
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs]
    have h01 := chiK_nonneg (d := d) ((n : ℝ) + 1) (x + y)
    have h11 := chiK_le_one (d := d) ((n : ℝ) + 1) (x + y)
    rcases lt_or_ge ‖y‖ 1 with hy | hy
    · have : ‖x + y‖ < (n : ℝ) + 1 := (norm_add_le x y).trans_lt (by linarith)
      rw [(chiK_one (by positivity) this).self_of_nhds]
      rw [sub_self, abs_zero]; exact mul_nonneg zero_le_two (wt_nonneg y)
    · have hw : (1 : ℝ) / 2 ≤ wt y := by
        have := wt_ge_of_le (r := 1) zero_le_one hy
        norm_num at this; linarith
      rw [abs_le]; constructor <;> linarith
  · have : ∀ᶠ n : ℕ in atTop, chiK (d := d) ((n : ℝ) + 1) (x + y) - 1 = 0 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (‖x + y‖)
      filter_upwards [eventually_ge_atTop N] with n hn
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [(chiK_one (by positivity) (by linarith : ‖x + y‖ < (n : ℝ) + 1)).self_of_nhds]; ring
    exact tendsto_const_nhds.congr' (this.mono fun n hn => hn.symm)

end LevyFeller

end ModBp


section ModFinal

set_option linter.unusedSectionVars false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace ZeroAtInfty ContDiff

namespace LevyFeller

variable {d : ℕ}

/-- the graph in terms of `C2V` and `levyGen` -/
def gr (D : LevyData d) : Set (C₀(EuclideanSpace ℝ (Fin d), ℝ) × C₀(EuclideanSpace ℝ (Fin d), ℝ)) :=
  {p | ∃ _ : C2V (p.1 : EuclideanSpace ℝ (Fin d) → ℝ), ∀ x, p.2 x = levyGen D p.1 x}

lemma closure_gr_sub (D : LevyData d) : closure (gr D) ⊆ DynSet D :=
  closure_minimal (fun p ⟨hu, hg⟩ => mem_DynSet_of_C2V D p.1 p.2 hu hg) (DynSet_closed D)

lemma gen_of_mem_closure (D : LevyData d) {f g : C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (h : (f, g) ∈ closure (gr D)) :
    Tendsto (fun t : ℝ => t⁻¹ • (D.T t f - f)) (𝓝[>] (0 : ℝ)) (𝓝 g) :=
  gen_of_dynkin D f g (closure_gr_sub D h)

lemma cc_mem_gr (D : LevyData d) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hs : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) : (c0Of (C2V_of_cc hs hc), genC D (C2V_of_cc hs hc)) ∈ gr D :=
  ⟨C2V_of_cc hs hc, fun x => rfl⟩

lemma gr_sub_closure_cc (D : LevyData d) :
    gr D ⊆ closure {p | p ∈ gr D ∧ ContDiff ℝ ∞ (p.1 : EuclideanSpace ℝ (Fin d) → ℝ) ∧
      HasCompactSupport (p.1 : EuclideanSpace ℝ (Fin d) → ℝ)} := by
  rintro ⟨f, g⟩ ⟨hu, hg⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hK := KL_nonneg D
  set ε' := ε / (2 * (3 * KL D + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨h, hs, hc, hb⟩ := approx_cc hu hε'
  have hh := C2V_of_cc hs hc
  refine ⟨(c0Of hh, genC D hh), ⟨cc_mem_gr D hs hc, hs, hc⟩, ?_⟩
  have e1 : (c0Of hu : C₀(EuclideanSpace ℝ (Fin d), ℝ)) = f := by ext x; rfl
  have e2 : genC D hu = g := by ext x; rw [genC_apply, hg]
  have n1 := c0_sub_norm_le hu hh hε'.le (fun x => hb.b0 x)
  have n2 := genC_sub_norm_le D hu hh hε'.le hb
  rw [e1] at n1; rw [e2] at n2
  rw [Prod.dist_eq]
  have hlt : 3 * KL D * ε' < ε := by
    have : 3 * KL D * ε' = ε * (3 * KL D) / (2 * (3 * KL D + 1)) := by simp only [ε']; ring
    rw [this, div_lt_iff₀ (by positivity)]; nlinarith
  refine max_lt ?_ ?_
  · rw [dist_eq_norm]; refine n1.trans_lt ?_
    have : ε' < ε := by
      simp only [ε']; rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact this
  · rw [dist_eq_norm]; refine n2.trans_lt ?_
    calc KL D * (ε' + ε' + ε') = 3 * KL D * ε' := by ring
      _ < ε := hlt

lemma bp_one_zero (D : LevyData d) :
    (fun _ => ((1 : ℝ), (0 : ℝ))) ∈ EthierKurtz.boundedPointwiseClosure
      ((fun fg : C₀(EuclideanSpace ℝ (Fin d), ℝ) × C₀(EuclideanSpace ℝ (Fin d), ℝ) =>
        fun x => (fg.1 x, fg.2 x)) '' closure (gr D)) := by
  obtain ⟨c1, c2, hb⟩ := exists_bump_C2 (d := d)
  intro S hHS hS
  have hk : ∀ n : ℕ, 1 ≤ (n : ℝ) + 1 := fun n => by have := n.cast_nonneg (α := ℝ); linarith
  have hcc : ∀ n : ℕ, C2V (chiK (d := d) ((n : ℝ) + 1)) := fun n =>
    C2V_of_cc (chiK_smooth _) (chiK_compact (by positivity))
  set u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ × ℝ := fun n x =>
    (chiK ((n : ℝ) + 1) x, levyGen D (chiK ((n : ℝ) + 1)) x)
  refine hS u _ (fun n => hHS ⟨(c0Of (hcc n), genC D (hcc n)), subset_closure ⟨hcc n, fun x => rfl⟩,
    rfl⟩) ⟨max 1 (KL D * (1 + c1 + (d : ℝ) ^ 2 * c2)), fun n x => ?_⟩ (fun x => ?_)
  · rw [Prod.norm_def]
    refine max_le_max ?_ ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (chiK_nonneg _ x)]; exact chiK_le_one _ x
    · rw [Real.norm_eq_abs]; exact levyGen_bound D (chiK_C2Bnd hb (hk n)) x
  · refine Prod.tendsto_iff _ _ |>.2 ⟨?_, levyGen_chiK_tendsto D x⟩
    have : ∀ᶠ n : ℕ in atTop, chiK (d := d) ((n : ℝ) + 1) x = 1 := by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      exact (chiK_one (by positivity) (by linarith)).self_of_nhds
    exact tendsto_const_nhds.congr' (this.mono fun n hn => hn.symm)

end LevyFeller

end ModFinal



open MeasureTheory Filter
open scoped Topology ZeroAtInfty ContDiff

open LevyFeller in
theorem solution (d : ℕ) [NeZero d]
    (a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hsym : ∀ u v, inner ℝ (a u) v = inner ℝ u (a v))
    (hnonneg : ∀ u, 0 ≤ inner ℝ u (a u))
    (hfinite : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) μ) :
    let graph := EthierKurtz.homogeneousLevyGraph a b μ
    let A := closure graph
    (∀ f : C₀(EuclideanSpace ℝ (Fin d), ℝ),
      EthierKurtz.IsCTwiceVanishing (f : EuclideanSpace ℝ (Fin d) → ℝ) →
      ∃ g, (f, g) ∈ graph) ∧
    (∀ f g₁ g₂, (f, g₁) ∈ A → (f, g₂) ∈ A → g₁ = g₂) ∧
    (∃ T : ℝ → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ]
        C₀(EuclideanSpace ℝ (Fin d), ℝ),
      EthierKurtz.IsStronglyContinuousContractionSemigroup T ∧
      (∀ t : ℝ, 0 ≤ t → ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T t f x) ∧
      (∀ f g, Tendsto (fun t : ℝ => t⁻¹ • (T t f - f))
        (𝓝[>] (0 : ℝ)) (𝓝 g) ↔ (f, g) ∈ A) ∧
      (fun _ => (1, 0)) ∈ EthierKurtz.boundedPointwiseClosure
        ((fun fg : C₀(EuclideanSpace ℝ (Fin d), ℝ) ×
          C₀(EuclideanSpace ℝ (Fin d), ℝ) => fun x => (fg.1 x, fg.2 x)) '' A)) ∧
    closure {fg : C₀(EuclideanSpace ℝ (Fin d), ℝ) ×
        C₀(EuclideanSpace ℝ (Fin d), ℝ) |
      fg ∈ graph ∧ ContDiff ℝ ∞ (fg.1 : EuclideanSpace ℝ (Fin d) → ℝ) ∧
        HasCompactSupport (fg.1 : EuclideanSpace ℝ (Fin d) → ℝ)} = A := by
  intro graph A
  set D := mkData a b μ hsym hnonneg hfinite
  have hgr : graph = gr D := by
    ext p; exact mem_graph_iff (hsym := hsym) (hnonneg := hnonneg) (hfinite := hfinite) p
  have hA : A = closure (gr D) := by simp only [A, hgr]
  refine ⟨fun f hf => ?_, fun f g₁ g₂ h₁ h₂ => ?_, ⟨D.T, D.isSemigroup,
    fun t _ f hf x => D.T_pos t f hf x, fun f g => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩, ?_⟩
  · have hu : C2V (f : EuclideanSpace ℝ (Fin d) → ℝ) := C2V_iff_ICTV.2 hf
    refine ⟨genC D hu, ?_⟩
    rw [hgr]; exact ⟨hu, fun x => rfl⟩
  · rw [hA] at h₁ h₂
    exact tendsto_nhds_unique (gen_of_mem_closure D h₁) (gen_of_mem_closure D h₂)
  · rw [hA]; exact gen_mem_closure D f g h
  · rw [hA] at h; exact gen_of_mem_closure D h
  · rw [hA]; exact bp_one_zero D
  · rw [hA, hgr]
    refine Set.Subset.antisymm (closure_minimal (fun p hp => subset_closure hp.1) isClosed_closure) ?_
    exact closure_minimal (gr_sub_closure_cc D) isClosed_closure

