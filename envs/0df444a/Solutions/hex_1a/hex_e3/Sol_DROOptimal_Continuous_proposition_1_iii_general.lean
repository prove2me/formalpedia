-- Prove2me | solution 1 for DROOptimal.Continuous.proposition_1_iii_general
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:02.9661+00:00
-- url     : https://prove2.me/submissions/3d3b47bf-e59d-4361-b70c-c2aa1af269f8

import Mathlib
import Definitions.hex_c1.hex_5d.Def_DROOptimal_Continuous_Setting

open MeasureTheory InformationTheory Filter Real
open DROOptimal.Continuous (relEnt)
open scoped ENNReal Topology

private noncomputable def score {X : Type} [MeasurableSpace X]
    (μ ν : Measure X) (f : X → ℝ) : ℝ :=
  (∫ x, f x ∂μ) + ∫ x, (1 - exp (f x)) ∂ν

private lemma tangent_bound {u : ℝ} (hu : 0 ≤ u) (a : ℝ) :
    u * a + (1 - exp a) ≤ klFun u := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, klFun_zero, zero_mul, zero_add]
    exact sub_le_self _ (exp_pos _).le
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (a - log u)) h.le
  rw [exp_sub, exp_log h, div_mul_cancel₀ _ h.ne'] at he
  rw [klFun_apply]
  linarith only [he]

private lemma exp_error (a b B : ℝ) :
    exp (min b B) - exp a ≤ exp B * ‖a - b‖ := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (a - min b B))
    (exp_pos (min b B)).le
  rw [exp_sub, div_mul_cancel₀ _ (exp_pos _).ne'] at he
  rw [Real.norm_eq_abs]
  calc
    _ ≤ exp (min b B) * (min b B - a) := by linarith only [he]
    _ ≤ exp (min b B) * |a - b| := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith only [min_le_left b B, neg_le_abs (a - b)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (min_le_right _ _)) (abs_nonneg _)

section Measures

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma score_le_kl {f : X → ℝ} (hf : Integrable f μ)
    (hg : Integrable (fun x => 1 - exp (f x)) ν) :
    ENNReal.ofReal (score μ ν f) ≤ klDiv μ ν := by
  by_cases ht : klDiv μ ν = ∞
  · exact ht.symm ▸ le_top
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp ht
  have hk := (integrable_klFun_rnDeriv_iff hac).mpr hi
  rw [klDiv_eq_lintegral_klFun_of_ac hac,
    ← ofReal_integral_eq_lintegral_ofReal hk (ae_of_all _ fun _ => klFun_nonneg ENNReal.toReal_nonneg),
    score, ← integral_toReal_rnDeriv_mul hac (f := f),
    ← integral_add ((integrable_toReal_rnDeriv_mul_iff hac).mpr hf) hg]
  exact ENNReal.ofReal_le_ofReal (integral_mono
    (((integrable_toReal_rnDeriv_mul_iff hac).mpr hf).add hg) hk
    (fun x => tangent_bound ENNReal.toReal_nonneg (f x)))

private lemma bounded_integrals {f : X → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ ∧ Integrable (fun x => 1 - exp (f x)) μ := by
  constructor
  · exact Integrable.of_bound hf.aestronglyMeasurable B
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  · have he : Integrable (fun x => exp (f x)) μ := by
      apply Integrable.of_bound hf.exp.aestronglyMeasurable (exp B)
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (hb x))
    exact (integrable_const _).sub he

private def scoreBound (μ ν : Measure X) (r : ℝ) : Prop :=
  ∀ (f : X → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) → score μ ν f ≤ r

-- A finite bound on all tests rules out mass on any null set.
omit [IsFiniteMeasure ν] in
private lemma ac_of_bound {r : ℝ} (h : scoreBound μ ν r) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hν => ?_
  by_contra hμ
  have hp : μ.real s ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ s)).mpr hμ
  let c := (r + 1) / μ.real s
  let f := s.indicator (fun _ => c)
  have hb := h f |c| (measurable_const.indicator hs) (by
    intro x
    by_cases hx : x ∈ s <;> simp [f, hx])
  have he : (fun x => 1 - exp (f x)) =ᵐ[ν] (fun _ => (0 : ℝ)) := by
    have hn : ∀ᵐ x ∂ν, x ∉ s := by simpa [ae_iff] using hν
    filter_upwards [hn] with x hx
    simp [f, hx]
  rw [score, integral_congr_ae he, integral_zero, add_zero, integral_indicator_const c hs,
    smul_eq_mul] at hb
  dsimp [c] at hb
  rw [mul_div_cancel₀ _ hp] at hb
  linarith

-- Approximation in L¹(μ + ν), with an upper cutoff to control the exponential.
private lemma extend_bound [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {r : ℝ} (h : ∀ g : C(X, ℝ), score μ ν g ≤ r) : scoreBound μ ν r := by
  intro f B hf hb
  obtain ⟨hfμ, _⟩ := bounded_integrals hf hb μ
  obtain ⟨hfν, heν⟩ := bounded_integrals hf hb ν
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 1 + exp B := by positivity
  obtain ⟨g, hg, hgi⟩ := (hfμ.add_measure hfν).exists_boundedContinuous_integral_sub_le
    (div_pos hε hp)
  let k : C(X, ℝ) := ⟨fun x => min (g x) B, g.continuous.min continuous_const⟩
  have hk : Integrable k μ := k.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hke : Integrable (fun x => 1 - exp (k x)) ν :=
    (continuous_const.sub (continuous_exp.comp k.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdμ : Integrable (fun x => ‖f x - g x‖) μ := (hfμ.sub hgi.left_of_add_measure).norm
  have hdν : Integrable (fun x => ‖f x - g x‖) ν := (hfν.sub hgi.right_of_add_measure).norm
  have h₁ : (∫ x, f x - k x ∂μ) ≤ ∫ x, ‖f x - g x‖ ∂μ := by
    refine integral_mono (hfμ.sub hk) hdμ fun x => ?_
    change f x - min (g x) B ≤ ‖f x - g x‖
    rw [Real.norm_eq_abs, sub_le_comm]
    exact le_min (sub_le_comm.mp (le_abs_self _))
      ((sub_le_self _ (abs_nonneg _)).trans ((le_abs_self _).trans (hb x)))
  have h₂ : (∫ x, (1 - exp (f x)) - (1 - exp (k x)) ∂ν) ≤
      ∫ x, exp B * ‖f x - g x‖ ∂ν := by
    refine integral_mono (heν.sub hke) (hdν.const_mul _) fun x => ?_
    change (1 - exp (f x)) - (1 - exp (min (g x) B)) ≤ exp B * ‖f x - g x‖
    rw [sub_sub_sub_cancel_left]
    exact exp_error _ _ _
  rw [integral_sub hfμ hk] at h₁
  rw [integral_sub heν hke, integral_const_mul] at h₂
  rw [integral_add_measure hdμ hdν, le_div_iff₀ hp] at hg
  have hμ : 0 ≤ ∫ x, ‖f x - g x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hν : 0 ≤ ∫ x, ‖f x - g x‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
  have h₃ := h k
  unfold score at h₃ ⊢
  linarith only [h₁, h₂, h₃, hg, hν, mul_nonneg hμ (exp_pos B).le]

-- Use the optimal tangent wherever its slope is bounded, and the zero test elsewhere.
private noncomputable def slopeTest (n : ℕ) (u : ℝ) : ℝ :=
  if u = 0 then -(n : ℝ) else if |log u| ≤ n then log u else 0

private lemma slopeTest_bound (n : ℕ) (u : ℝ) : |slopeTest n u| ≤ n := by
  unfold slopeTest
  split
  · simp
  · split
    · assumption
    · simp

private lemma slopeTest_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u * slopeTest n u + (1 - exp (slopeTest n u)) := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, slopeTest, if_pos rfl, zero_mul, zero_add]
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))
  rw [slopeTest, if_neg h.ne']
  split
  · rw [exp_log h, ← add_sub_assoc, ← klFun_apply]
    exact klFun_nonneg h.le
  · simp

private lemma slopeTest_limit {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n => u * slopeTest n u + (1 - exp (slopeTest n u))) atTop (𝓝 (klFun u)) := by
  rcases hu.eq_or_lt with h | h
  · rw [← h]
    have he := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, slopeTest, if_true, zero_mul, zero_add, sub_zero, klFun_zero]
      using (tendsto_const_nhds (x := (1 : ℝ))).sub he
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |log u|)] with n hn
  rw [slopeTest, if_neg h.ne', if_pos hn, exp_log h, klFun_apply, add_sub_assoc]

private lemma kl_le_of_bound {r : ℝ} (h : scoreBound μ ν r) : klDiv μ ν ≤ ENNReal.ofReal r := by
  have hac := ac_of_bound h
  let d := fun x => (μ.rnDeriv ν x).toReal
  let f := fun (n : ℕ) (x : X) => slopeTest n (d x)
  let g := fun (n : ℕ) (x : X) => d x * f n x + (1 - exp (f n x))
  have hd : Measurable d := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf (n : ℕ) : Measurable (f n) :=
    Measurable.ite (measurableSet_eq_fun hd measurable_const) measurable_const
      (Measurable.ite (measurableSet_le hd.log.abs measurable_const) hd.log measurable_const)
  have hg (n : ℕ) : Measurable (g n) :=
    (hd.mul (hf n)).add (measurable_const.sub (hf n).exp)
  have hb (n : ℕ) (x : X) : |f n x| ≤ n := slopeTest_bound n _
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (g n x)) atTop ∂ν := by
      refine lintegral_congr fun x => ?_
      exact (ENNReal.tendsto_ofReal (slopeTest_limit
        (u := d x) ENNReal.toReal_nonneg)).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂ν) atTop :=
      lintegral_liminf_le (fun n => (hg n).ennreal_ofReal)
    _ ≤ _ := by
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
      have hi := (integrable_toReal_rnDeriv_mul_iff hac).mpr
        (bounded_integrals (hf n) (hb n) μ).1
      have hj := (bounded_integrals (hf n) (hb n) ν).2
      have hgi : Integrable (g n) ν := hi.add hj
      have hgn : 0 ≤ᵐ[ν] g n :=
        ae_of_all _ fun x => slopeTest_nonneg n (u := d x) ENNReal.toReal_nonneg
      have he : (∫ x, g n x ∂ν) = score μ ν (f n) := by
        unfold g d score
        rw [integral_add hi hj, integral_toReal_rnDeriv_mul hac]
      rw [← ofReal_integral_eq_lintegral_ofReal hgi hgn, he]
      exact ENNReal.ofReal_le_ofReal (h (f n) n (hf n) (hb n))

private lemma kl_variational [MetricSpace X] [CompactSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv μ ν = ⨆ g : C(X, ℝ), ENNReal.ofReal (score μ ν g) := by
  apply le_antisymm
  · let R := ⨆ g : C(X, ℝ), ENNReal.ofReal (score μ ν g)
    change klDiv μ ν ≤ R
    by_cases ht : R = ∞
    · rw [ht]
      exact le_top
    have hb : ∀ g : C(X, ℝ), score μ ν g ≤ R.toReal := fun g =>
      (ENNReal.ofReal_le_iff_le_toReal ht).mp
        (le_iSup (fun k : C(X, ℝ) => ENNReal.ofReal (score μ ν k)) g)
    exact (kl_le_of_bound (extend_bound hb)).trans_eq (ENNReal.ofReal_toReal ht)
  · refine iSup_le fun g => score_le_kl ?_ ?_
    · exact g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.sub (continuous_exp.comp g.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

end Measures

theorem solution {d : ℕ} {Ξ : Set (EuclideanSpace ℝ (Fin d))} (hΞ : IsCompact Ξ) :
    LowerSemicontinuous (fun q : DROOptimal.Continuous.Dist Ξ × DROOptimal.Continuous.Dist Ξ =>
      relEnt q.1 q.2) := by
  let : CompactSpace ↥Ξ := isCompact_iff_compactSpace.mp hΞ
  simp_rw [relEnt, kl_variational]
  refine lowerSemicontinuous_iSup fun f => Continuous.lowerSemicontinuous ?_
  let g : C(↥Ξ, ℝ) := ⟨fun x => 1 - exp (f x), continuous_const.sub
    (continuous_exp.comp f.continuous)⟩
  exact ENNReal.continuous_ofReal.comp
    (((ProbabilityMeasure.continuous_integral_continuousMap f).comp continuous_fst).add
      ((ProbabilityMeasure.continuous_integral_continuousMap g).comp continuous_snd))
