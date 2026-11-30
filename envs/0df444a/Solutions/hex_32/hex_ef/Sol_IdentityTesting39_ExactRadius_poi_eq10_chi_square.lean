-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.poi_eq10_chi_square
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:36.577903+00:00
-- url     : https://prove2.me/submissions/8ca3e589-f73e-4143-b4d9-947a0bdd1a83

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius



/-- Poisson probability as a real function of the (real) rate. -/
noncomputable def poiP (m : ℕ) (x : ℝ) : ℝ := Real.exp (-x) * x ^ m / (m.factorial : ℝ)

lemma poiP_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poiP m x := by
  unfold poiP; positivity

lemma poiP_pos (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 < poiP m x := by
  unfold poiP; positivity

lemma continuous_poiP (m : ℕ) : Continuous (poiP m) := by
  unfold poiP; fun_prop

lemma poisson_singleton_eq (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    poissonMeasure (Real.toNNReal x) {m} = ENNReal.ofReal (poiP m x) := by
  rw [poissonMeasure_singleton, Real.coe_toNNReal _ hx]; rfl

lemma mixture_singleton (n : ℝ) (hn : 0 ≤ n) (μ : Measure ℝ) (hμ : ∀ᵐ u ∂μ, 0 ≤ u) (m : ℕ) :
    scalarPoissonMixture n μ {m} = ∫⁻ u, ENNReal.ofReal (poiP m (n*u)) ∂μ := by
  unfold scalarPoissonMixture
  rw [Measure.sum_smul_dirac_singleton]
  apply lintegral_congr_ae
  filter_upwards [hμ] with u hu
  exact poisson_singleton_eq m (mul_nonneg hn hu)

lemma poiP_series (a b c : ℝ) (hc : 0 < c) :
    HasSum (fun m => poiP m a * poiP m b / poiP m c) (Real.exp (-a-b+c+a*b/c)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (a*b/c)).mul_left (Real.exp (-a) * Real.exp (-b) / Real.exp (-c))
  rw [← Real.exp_eq_exp_ℝ] at h
  have hf : (fun m => poiP m a * poiP m b / poiP m c) = fun i =>
      Real.exp (-a) * Real.exp (-b) / Real.exp (-c) * ((a * b / c) ^ i / (i.factorial : ℝ)) := by
    funext m
    unfold poiP
    have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : c ^ m ≠ 0 := by positivity
    have h3 : Real.exp (-c) ≠ 0 := by positivity
    rw [div_pow, mul_pow]; field_simp
  have hv : Real.exp (-a-b+c+a*b/c) =
      Real.exp (-a) * Real.exp (-b) / Real.exp (-c) * Real.exp (a * b / c) := by
    rw [show -a-b+c+a*b/c = (-a) + (-b) - (-c) + a*b/c by ring, Real.exp_add, Real.exp_sub, Real.exp_add]
  rw [hf, hv]; exact h

lemma exp_le_quad (y : ℝ) : Real.exp y ≤ 1 + y + y^2 * Real.exp |y| := by
  by_cases hy : |y| ≤ 1
  · have h := Real.norm_exp_sub_one_sub_id_le (x := y) (by simpa using hy)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    have h1 : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
    have := (abs_le.mp h).2
    nlinarith [sq_nonneg y]
  · push Not at hy
    have h1 : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
    have hy2 : |y| ≤ y^2 := by
      rw [← sq_abs]; nlinarith
    rcases le_or_gt 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy hy2 h1 ⊢
      have : 1 ≤ y^2 := by nlinarith
      nlinarith [Real.exp_pos y]
    · rw [abs_of_neg h0] at hy hy2
      have : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr h0.le
      nlinarith

lemma integrable_id_of_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : Integrable (fun u : ℝ => u^2) μ) : Integrable (fun u : ℝ => u) μ := by
  refine Integrable.mono' (h.add (integrable_const 1)) measurable_id.aestronglyMeasurable ?_
  filter_upwards with u
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg u, sq_abs u, sq_nonneg (|u| - 1)]

theorem poi_p10 (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
      ∀ (μ : Measure ℝ) (n R : ℝ), NonnegativeSecondMomentLaw μ →
        0 < n → 0 < scalarMean μ → 0 ≤ R →
        (∀ᵐ u ∂μ, |u-scalarMean μ| ≤ R) → n*R^2/scalarMean μ ≤ c →
        1 + chiSquare (scalarPoissonMixture n μ)
          (poissonMeasure (Real.toNNReal (n*scalarMean μ))) =
            ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp
              (n*(u-scalarMean μ)*(u'-scalarMean μ)/scalarMean μ)) ∂μ ∂μ ∧
        chiSquare (scalarPoissonMixture n μ)
          (poissonMeasure (Real.toNNReal (n*scalarMean μ))) ≤
            ENNReal.ofReal (C*n^2*(scalarVariance μ)^2/(scalarMean μ)^2) := by
  refine ⟨Real.exp c, Real.exp_pos c, ?_⟩
  intro μ n R hμ hn hr hR hbd hc'
  obtain ⟨hprob, hnn, hsq⟩ := hμ
  set r := scalarMean μ with hrdef
  set v := scalarVariance μ with hvdef
  set t := n / r with htdef
  have ht : 0 < t := div_pos hn hr
  have htR : t * R^2 ≤ c := by rw [htdef]; rw [div_mul_eq_mul_div]; exact hc'
  have hid : Integrable (fun u : ℝ => u) μ := integrable_id_of_sq μ hsq
  have hX : Integrable (fun u : ℝ => u - r) μ := hid.sub (integrable_const r)
  have hX2 : Integrable (fun u : ℝ => (u - r)^2) μ := by
    refine Integrable.mono' ((hsq.const_mul 2).add (integrable_const (2*r^2)))
      (by fun_prop) ?_
    filter_upwards with u
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (u-r))]
    nlinarith [sq_nonneg (u + r)]
  have hEX : ∫ u, (u - r) ∂μ = 0 := by
    rw [integral_sub hid (integrable_const r), integral_const]; simp [hrdef, scalarMean]
  have hEX2 : ∫ u, (u - r)^2 ∂μ = v := rfl
  -- the chi-square sum as a double integral
  have hQ : ∀ m : ℕ, poissonMeasure (Real.toNNReal (n*r)) {m} = ENNReal.ofReal (poiP m (n*r)) :=
    fun m => poisson_singleton_eq m (by positivity)
  have hP : ∀ m : ℕ, scalarPoissonMixture n μ {m} = ∫⁻ u, ENNReal.ofReal (poiP m (n*u)) ∂μ :=
    mixture_singleton n hn.le μ hnn
  have hmeas : ∀ m : ℕ, Measurable (fun u : ℝ => ENNReal.ofReal (poiP m (n*u))) := fun m =>
    ENNReal.measurable_ofReal.comp ((continuous_poiP m).comp (continuous_const.mul continuous_id)).measurable
  have hident : onePlusChiSquare (scalarPoissonMixture n μ) (poissonMeasure (Real.toNNReal (n*r))) =
      ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ ∂μ := by
    unfold onePlusChiSquare
    have step1 : ∀ m : ℕ, (scalarPoissonMixture n μ {m})^2 / poissonMeasure (Real.toNNReal (n*r)) {m}
        = ∫⁻ u, ∫⁻ u', ENNReal.ofReal (poiP m (n*u)) * ENNReal.ofReal (poiP m (n*u')) /
            ENNReal.ofReal (poiP m (n*r)) ∂μ ∂μ := by
      intro m
      rw [hP, hQ, sq, div_eq_mul_inv]
      set Q := (ENNReal.ofReal (poiP m (n*r)))⁻¹
      set I := ∫⁻ u, ENNReal.ofReal (poiP m (n*u)) ∂μ
      have e1 : ∀ u : ℝ, ∫⁻ u', ENNReal.ofReal (poiP m (n*u)) * ENNReal.ofReal (poiP m (n*u')) /
            ENNReal.ofReal (poiP m (n*r)) ∂μ = ENNReal.ofReal (poiP m (n*u)) * (I * Q) := by
        intro u
        have : ∀ u' : ℝ, ENNReal.ofReal (poiP m (n*u)) * ENNReal.ofReal (poiP m (n*u')) /
            ENNReal.ofReal (poiP m (n*r)) = (ENNReal.ofReal (poiP m (n*u)) * Q) *
              ENNReal.ofReal (poiP m (n*u')) := by
          intro u'; rw [div_eq_mul_inv]; ring
        simp_rw [this]
        rw [lintegral_const_mul _ (hmeas m)]; ring
      simp_rw [e1]
      rw [lintegral_mul_const _ (hmeas m)]; ring
    simp_rw [step1]
    have hm2 : ∀ m : ℕ, Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (poiP m (n*p.1)) *
        ENNReal.ofReal (poiP m (n*p.2)) / ENNReal.ofReal (poiP m (n*r))) := by
      intro m
      exact (((hmeas m).comp measurable_fst).mul ((hmeas m).comp measurable_snd)).div_const _
    rw [← lintegral_tsum (fun m => ((hm2 m).lintegral_prod_right').aemeasurable)]
    apply lintegral_congr_ae
    filter_upwards [hnn] with u hu
    have hm3 : ∀ m : ℕ, Measurable (fun y : ℝ => ENNReal.ofReal (poiP m (n*u)) *
        ENNReal.ofReal (poiP m (n*y)) / ENNReal.ofReal (poiP m (n*r))) :=
      fun m => (measurable_const.mul (hmeas m)).div_const _
    rw [← lintegral_tsum (fun m => (hm3 m).aemeasurable)]
    apply lintegral_congr_ae
    filter_upwards [hnn] with u' hu'
    have hpos : 0 < n*r := mul_pos hn hr
    have hs := poiP_series (n*u) (n*u') (n*r) hpos
    have hterm : ∀ m : ℕ, ENNReal.ofReal (poiP m (n*u)) * ENNReal.ofReal (poiP m (n*u')) /
        ENNReal.ofReal (poiP m (n*r)) = ENNReal.ofReal (poiP m (n*u) * poiP m (n*u') / poiP m (n*r)) := by
      intro m
      rw [ENNReal.ofReal_div_of_pos (poiP_pos m hpos), ENNReal.ofReal_mul (poiP_nonneg m (by positivity))]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by
      have := poiP_nonneg m (mul_nonneg hn.le hu); have := poiP_nonneg m (mul_nonneg hn.le hu')
      have := poiP_pos m hpos; positivity) hs.summable, hs.tsum_eq]
    congr 2
    field_simp
    ring
  -- inner integrals are real integrals
  have hexpint : ∀ u : ℝ, |u - r| ≤ R →
      Integrable (fun u' : ℝ => Real.exp (n*(u-r)*(u'-r)/r)) μ := by
    intro u hu
    refine Integrable.mono' (integrable_const (Real.exp c)) (by fun_prop) ?_
    filter_upwards [hbd] with u' hu'
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have : n*(u-r)*(u'-r)/r = t*((u-r)*(u'-r)) := by rw [htdef]; ring
    rw [this]
    calc t*((u-r)*(u'-r)) ≤ |t*((u-r)*(u'-r))| := le_abs_self _
      _ = t*(abs (u-r) * abs (u'-r)) := by rw [abs_mul, abs_mul, abs_of_pos ht]
      _ ≤ t*(R*R) := by
          apply mul_le_mul_of_nonneg_left _ ht.le
          exact mul_le_mul hu hu' (abs_nonneg _) hR
      _ = t*R^2 := by ring
      _ ≤ c := htR
  have hinner_eq : ∀ u : ℝ, |u - r| ≤ R →
      ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ =
        ENNReal.ofReal (∫ u', Real.exp (n*(u-r)*(u'-r)/r) ∂μ) := by
    intro u hu
    rw [ofReal_integral_eq_lintegral_ofReal (hexpint u hu)
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  -- lower bound
  have hlow : 1 ≤ ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ ∂μ := by
    calc (1 : ℝ≥0∞) = ∫⁻ _u, 1 ∂μ := by simp
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [hbd] with u hu
        rw [hinner_eq u hu]
        have : (1 : ℝ) ≤ ∫ u', Real.exp (n*(u-r)*(u'-r)/r) ∂μ := by
          calc (1 : ℝ) = ∫ u', (1 + (n*(u-r)/r)*(u'-r)) ∂μ := by
                rw [integral_add (integrable_const 1) (hX.const_mul _), integral_const_mul, hEX]
                simp
            _ ≤ _ := by
                apply integral_mono (integrable_const 1 |>.add (hX.const_mul _)) (hexpint u hu)
                intro u'
                have := Real.add_one_le_exp (n*(u-r)*(u'-r)/r)
                calc 1 + n*(u-r)/r*(u'-r) = n*(u-r)*(u'-r)/r + 1 := by ring
                  _ ≤ _ := this
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal this
  -- upper bound
  set K := Real.exp c with hK
  have hK1 : 1 ≤ K := Real.one_le_exp hc.le
  have hup : ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ ∂μ ≤
      ENNReal.ofReal (1 + K*t^2*v^2) := by
    have hinner : ∀ᵐ u ∂μ, ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ ≤
        ENNReal.ofReal (1 + K*t^2*v*(u-r)^2) := by
      filter_upwards [hbd] with u hu
      rw [hinner_eq u hu]
      apply ENNReal.ofReal_le_ofReal
      have hI : Integrable (fun u' : ℝ => 1 + (t*(u-r))*(u'-r) + (K*t^2*(u-r)^2)*(u'-r)^2) μ :=
        ((integrable_const 1).add (hX.const_mul _)).add (hX2.const_mul _)
      calc ∫ u', Real.exp (n*(u-r)*(u'-r)/r) ∂μ
          ≤ ∫ u', (1 + (t*(u-r))*(u'-r) + (K*t^2*(u-r)^2)*(u'-r)^2) ∂μ := by
            apply integral_mono_ae (hexpint u hu) hI
            filter_upwards [hbd] with u' hu'
            have e1 : n*(u-r)*(u'-r)/r = t*((u-r)*(u'-r)) := by rw [htdef]; ring
            rw [e1]
            set y := t*((u-r)*(u'-r))
            have hy : |y| ≤ c := by
              calc |y| = t*(abs (u-r) * abs (u'-r)) := by rw [abs_mul, abs_mul, abs_of_pos ht]
                _ ≤ t*(R*R) := by
                    apply mul_le_mul_of_nonneg_left _ ht.le
                    exact mul_le_mul hu hu' (abs_nonneg _) hR
                _ = t*R^2 := by ring
                _ ≤ c := htR
            have h1 := exp_le_quad y
            have h2 : Real.exp |y| ≤ K := Real.exp_le_exp.mpr hy
            have h3 : y^2 * Real.exp |y| ≤ y^2 * K := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
            calc Real.exp y ≤ 1 + y + y^2*K := by linarith
              _ = _ := by rw [show y = t*((u-r)*(u'-r)) from rfl]; ring
        _ = 1 + K*t^2*v*(u-r)^2 := by
            have i1 : Integrable (fun u' : ℝ => 1 + t*(u-r)*(u'-r)) μ :=
              (integrable_const 1).add (hX.const_mul _)
            have i2 : Integrable (fun u' : ℝ => K*t^2*(u-r)^2*(u'-r)^2) μ := hX2.const_mul _
            rw [integral_add (f := fun u' : ℝ => 1 + t*(u-r)*(u'-r))
              (g := fun u' : ℝ => K*t^2*(u-r)^2*(u'-r)^2) i1 i2,
              integral_add (f := fun _ : ℝ => (1:ℝ)) (g := fun u' : ℝ => t*(u-r)*(u'-r))
                (integrable_const 1) (hX.const_mul _),
              integral_const_mul (t*(u-r)) (fun u' : ℝ => u'-r),
              integral_const_mul (K*t^2*(u-r)^2) (fun u' : ℝ => (u'-r)^2), hEX, hEX2]
            simp; ring
    calc ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ ∂μ
        ≤ ∫⁻ u, ENNReal.ofReal (1 + K*t^2*v*(u-r)^2) ∂μ := lintegral_mono_ae hinner
      _ = ENNReal.ofReal (∫ u, (1 + K*t^2*v*(u-r)^2) ∂μ) := by
          have i3 : Integrable (fun u : ℝ => 1 + K*t^2*v*(u-r)^2) μ :=
            (integrable_const 1).add (hX2.const_mul _)
          rw [ofReal_integral_eq_lintegral_ofReal i3]
          filter_upwards with u
          have : 0 ≤ v := integral_nonneg (fun u => sq_nonneg (u - r))
          positivity
      _ = ENNReal.ofReal (1 + K*t^2*v^2) := by
          rw [integral_add (f := fun _ : ℝ => (1:ℝ)) (g := fun u : ℝ => K*t^2*v*(u-r)^2)
            (integrable_const 1) (hX2.const_mul _),
            integral_const_mul (K*t^2*v) (fun u : ℝ => (u-r)^2), hEX2]
          simp; ring_nf
  have hchi : chiSquare (scalarPoissonMixture n μ) (poissonMeasure (Real.toNNReal (n*r))) =
      onePlusChiSquare (scalarPoissonMixture n μ) (poissonMeasure (Real.toNNReal (n*r))) - 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [hchi, hident, add_tsub_cancel_of_le hlow]
  · rw [hchi, hident]
    have hv : 0 ≤ v := integral_nonneg (fun u => sq_nonneg (u - r))
    calc _ ≤ ENNReal.ofReal (1 + K*t^2*v^2) - 1 := tsub_le_tsub_right hup 1
      _ = ENNReal.ofReal (K*t^2*v^2) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
            ENNReal.add_sub_cancel_left ENNReal.one_ne_top]
      _ = _ := by
          congr 1; rw [htdef]; field_simp


end IdentityTesting39.ExactRadius

open IdentityTesting39.ExactRadius

theorem solution (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
      ∀ (μ : Measure ℝ) (n R : ℝ), NonnegativeSecondMomentLaw μ →
        0 < n → 0 < scalarMean μ → 0 ≤ R →
        (∀ᵐ u ∂μ, |u-scalarMean μ| ≤ R) → n*R^2/scalarMean μ ≤ c →
        1 + chiSquare (scalarPoissonMixture n μ)
          (poissonMeasure (Real.toNNReal (n*scalarMean μ))) =
            ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp
              (n*(u-scalarMean μ)*(u'-scalarMean μ)/scalarMean μ)) ∂μ ∂μ ∧
        chiSquare (scalarPoissonMixture n μ)
          (poissonMeasure (Real.toNNReal (n*scalarMean μ))) ≤
            ENNReal.ofReal (C*n^2*(scalarVariance μ)^2/(scalarMean μ)^2) :=
  poi_p10 c hc
