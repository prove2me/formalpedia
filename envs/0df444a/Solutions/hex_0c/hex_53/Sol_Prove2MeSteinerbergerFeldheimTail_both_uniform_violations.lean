-- Prove2me | solution 1 for Prove2MeSteinerbergerFeldheimTail.both_uniform_violations
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:34:30.371817+00:00
-- url     : https://prove2.me/submissions/07877c91-5391-4f05-9b49-7719357d5a3e

import Definitions.hex_d9.hex_b6.Def_Prove2MeSteinerbergerFeldheimTail

open Prove2MeSteinerbergerFeldheimTail MeasureTheory Set Filter Topology

open scoped BigOperators

noncomputable def fhTS (x : ℝ) : ℝ := Real.exp (-x - x^2/200)

lemma fhTS_pos (x : ℝ) : 0 < fhTS x := Real.exp_pos _

lemma fh_hasDerivAt_negS (x : ℝ) :
    HasDerivAt (fun x => -fhTS x) ((1 + x/100) * fhTS x) x := by
  have h : DifferentiableAt ℝ (fun x : ℝ => -Real.exp (-x - x^2/200)) x := by fun_prop
  unfold fhTS
  refine h.hasDerivAt.congr_deriv ?_
  simp (disch := fun_prop) [deriv_mul, deriv_add, deriv_sub, deriv_neg, deriv_div_const,
    deriv_const_mul, deriv_pow, deriv_exp]
  ring

lemma fh_tendsto_negS : Tendsto (fun x => -fhTS x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => -x - x^2/200) atTop atBot := by
    refine tendsto_atBot_mono (fun x => ?_) tendsto_neg_atTop_atBot
    have : 0 ≤ x^2/200 := by positivity
    linarith
  have h2 := (Real.tendsto_exp_atBot.comp h1).neg
  simpa [fhTS, Function.comp] using h2

lemma fh_integral_tail {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi a, (1 + x/100) * fhTS x = fhTS a := by
  have := integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => fh_hasDerivAt_negS x)
    (fun x hx => by
      have : 0 ≤ x := le_trans ha (le_of_lt hx)
      have := fhTS_pos x
      positivity) fh_tendsto_negS
  simpa using this

lemma fh_integrableOn_tail {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x => (1 + x/100) * fhTS x) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => fh_hasDerivAt_negS x)
    (fun x hx => by
      have : 0 ≤ x := le_trans ha (le_of_lt hx)
      have := fhTS_pos x
      positivity) fh_tendsto_negS

lemma fh_density_of_nonneg {x : ℝ} (hx : 0 ≤ x) : density x = (1 + x/100) * fhTS x := by
  simp [density, hx, fhTS]

lemma fh_density_of_neg {x : ℝ} (hx : x < 0) : density x = 0 := by
  simp [density, not_le.2 hx]

lemma fh_density_nonneg (x : ℝ) : 0 ≤ density x := by
  by_cases hx : 0 ≤ x
  · rw [fh_density_of_nonneg hx]; have := fhTS_pos x; positivity
  · rw [fh_density_of_neg (not_le.1 hx)]

lemma fh_density_meas : Measurable density := by
  unfold density
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

lemma fh_law_Ioi {a : ℝ} (ha : 0 ≤ a) : law (Ioi a) = ENNReal.ofReal (fhTS a) := by
  unfold law
  rw [withDensity_apply _ measurableSet_Ioi]
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun x => ENNReal.ofReal ((1 + x/100) * fhTS x))
    (fun x hx => by
      simp only
      rw [fh_density_of_nonneg (le_trans ha (le_of_lt hx))])]
  rw [← ofReal_integral_eq_lintegral_ofReal (fh_integrableOn_tail ha)]
  · rw [fh_integral_tail ha]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have : 0 ≤ x := le_trans ha (le_of_lt hx)
    have := fhTS_pos x
    simp only [Pi.zero_apply]
    positivity

lemma fh_law_singleton (a : ℝ) : law {a} = 0 := by
  unfold law
  rw [withDensity_apply _ (measurableSet_singleton a)]
  exact setLIntegral_measure_zero _ _ (Real.volume_singleton)

instance fh_noAtoms : NullSingletonClass law := ⟨fh_law_singleton⟩

lemma fh_law_Ici {a : ℝ} (ha : 0 ≤ a) : law (Ici a) = ENNReal.ofReal (fhTS a) := by
  rw [← fh_law_Ioi ha]
  exact measure_congr Ioi_ae_eq_Ici.symm

lemma fh_law_Iio : law (Iio 0) = 0 := by
  unfold law
  rw [withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)
    (fun x hx => by simp [fh_density_of_neg (show x < 0 from hx)])]
  simp

lemma fh_law_Iic : law (Iic 0) = 0 := by
  rw [← fh_law_Iio]; exact measure_congr Iio_ae_eq_Iic.symm

lemma fh_isProb : IsProbabilityMeasure law := by
  constructor
  rw [← Iic_union_Ioi (a := (0:ℝ)), measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    fh_law_Iic, fh_law_Ioi le_rfl]
  simp [fhTS]

lemma fh_expneg_le {v : ℝ} (hv : 0 ≤ v) : Real.exp (-v) ≤ 1 - v + v^2/2 := by
  have h := Real.sum_le_exp_of_nonneg hv 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have hA : 0 < 1 - v + v^2/2 := by nlinarith [sq_nonneg (v-1)]
  have h1 : 1 ≤ (1 - v + v^2/2) * Real.exp v := by
    nlinarith [mul_le_mul_of_nonneg_left h hA.le, pow_nonneg hv 3, pow_nonneg hv 4, pow_nonneg hv 5]
  have h2 : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-v)
  nlinarith

noncomputable def fhq (x : ℝ) : ℝ := x^6/8000000 + x^5/80000 - x^4/20000 - x^3/200 + x^2/100 + x
noncomputable def fhQ (x : ℝ) : ℝ := x^6/8000000 + 53*x^5/4000000 + 13*x^4/800000 - 987*x^3/200000
  - 961*x^2/200000 + 99039*x/100000 + 99039/100000

lemma fh_hasDerivAt_Q (x : ℝ) :
    HasDerivAt (fun x => -fhQ x * Real.exp (-x)) (fhq x * Real.exp (-x)) x := by
  have h : DifferentiableAt ℝ (fun x : ℝ => -(x^6/8000000 + 53*x^5/4000000 + 13*x^4/800000
    - 987*x^3/200000 - 961*x^2/200000 + 99039*x/100000 + 99039/100000) * Real.exp (-x)) x := by
    fun_prop
  unfold fhQ fhq
  refine h.hasDerivAt.congr_deriv ?_
  simp (disch := fun_prop) [deriv_mul, deriv_add, deriv_sub, deriv_neg, deriv_div_const,
    deriv_const_mul, deriv_pow, deriv_exp]
  ring

lemma fhq_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ fhq x * Real.exp (-x) := by
  have : fhq x = x * (1 + x/100) * (((x^2/200 - 1)^2 + 1)/2) := by unfold fhq; ring
  rw [this]; positivity

lemma fh_tendsto_Q : Tendsto (fun x => -fhQ x * Real.exp (-x)) atTop (𝓝 0) := by
  have hk := fun n => Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have := ((((((((hk 6).const_mul (1/8000000)).add ((hk 5).const_mul (53/4000000))).add
    ((hk 4).const_mul (13/800000))).sub ((hk 3).const_mul (987/200000))).sub
    ((hk 2).const_mul (961/200000))).add ((hk 1).const_mul (99039/100000))).add
    ((hk 0).const_mul (99039/100000))).neg
  simp only [mul_zero, add_zero, sub_zero, neg_zero] at this
  refine this.congr (fun x => ?_)
  unfold fhQ; ring

lemma fh_integrableOn_q : IntegrableOn (fun x => fhq x * Real.exp (-x)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => fh_hasDerivAt_Q x)
    (fun x hx => fhq_nonneg (le_of_lt hx)) fh_tendsto_Q

lemma fh_integral_q : ∫ x in Ioi (0:ℝ), fhq x * Real.exp (-x) = 99039/100000 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => fh_hasDerivAt_Q x)
    (fun x hx => fhq_nonneg (le_of_lt hx)) fh_tendsto_Q]
  simp [fhQ]

lemma fh_dx_le {x : ℝ} (hx : 0 ≤ x) : density x * x ≤ fhq x * Real.exp (-x) := by
  rw [fh_density_of_nonneg hx]
  have h1 : fhTS x = Real.exp (-x) * Real.exp (-(x^2/200)) := by
    rw [fhTS, ← Real.exp_add]; ring_nf
  have h2 := fh_expneg_le (v := x^2/200) (by positivity)
  have h3 := Real.exp_pos (-x)
  have h4 : fhq x = x * (1 + x/100) * (1 - x^2/200 + (x^2/200)^2/2) := by unfold fhq; ring
  rw [h1, h4]
  have h5 : 0 ≤ x * (1 + x/100) * Real.exp (-x) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h5]

lemma fh_dx_zero {x : ℝ} (hx : x ≤ 0) : density x * x = 0 := by
  rcases hx.lt_or_eq with h | h
  · rw [fh_density_of_neg h, zero_mul]
  · rw [h, mul_zero]

lemma fh_dx_nonneg (x : ℝ) : 0 ≤ density x * x := by
  by_cases hx : 0 ≤ x
  · exact mul_nonneg (fh_density_nonneg x) hx
  · rw [fh_dx_zero (le_of_lt (not_le.1 hx))]

lemma fh_integrable_dx : Integrable (fun x => density x * x) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · exact (integrableOn_zero).congr_fun (fun x hx => (fh_dx_zero hx).symm) measurableSet_Iic
  · refine Integrable.mono' fh_integrableOn_q ?_ ?_
    · exact (fh_density_meas.mul measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (fh_dx_nonneg x)]
      exact fh_dx_le (le_of_lt hx)

lemma fh_ofReal_meas : Measurable (fun x => ENNReal.ofReal (density x)) :=
  ENNReal.measurable_ofReal.comp fh_density_meas

lemma fh_integrable_id : Integrable (fun x : ℝ => x) law := by
  unfold law
  rw [integrable_withDensity_iff_integrable_smul' fh_ofReal_meas
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine fh_integrable_dx.congr (Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (fh_density_nonneg x)]

lemma fh_mean_eq : mean = ∫ x, density x * x := by
  unfold mean law
  rw [integral_withDensity_eq_integral_toReal_smul fh_ofReal_meas
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  congr 1; funext x
  simp [ENNReal.toReal_ofReal (fh_density_nonneg x)]

lemma fh_mean_le : mean ≤ 99039/100000 := by
  rw [fh_mean_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
    (fun x hx => fh_dx_zero (not_lt.1 hx)), ← fh_integral_q]
  exact setIntegral_mono_on fh_integrable_dx.integrableOn fh_integrableOn_q measurableSet_Ioi
    (fun x hx => fh_dx_le (le_of_lt hx))

lemma fh_mean_pos : 0 < mean := by
  rw [fh_mean_eq, integral_pos_iff_support_of_nonneg (fun x => fh_dx_nonneg x) fh_integrable_dx]
  have hsub : Ioi (0:ℝ) ⊆ Function.support (fun x => density x * x) := by
    intro x hx
    have hx' : (0:ℝ) < x := hx
    rw [Function.mem_support, fh_density_of_nonneg hx'.le]
    have := fhTS_pos x
    positivity
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

noncomputable def fhJ (z x : ℝ) : ℝ := (1 + x/100) * Real.exp (-(z-x)^2/100)

lemma fh_poly_ineq {z : ℝ} (hz : 0 < z) (hz2 : z ≤ 16) :
    (1 + z/100) * (z - z^3/300 + z^5/100000) - (z^2/200 - z^4/40000 + z^6/12000000)
      ≤ 1003/1000 * z := by
  have key : 0 ≤ 3/1000 - z/200 + z^2/300 + z^3/120000 - z^4/100000 - z^5/60000000 := by
    rcases le_total z 4 with h | h
    · nlinarith [sq_nonneg (z - 3/4), mul_nonneg hz.le (sub_nonneg.2 h), pow_pos hz 2, pow_pos hz 3,
        mul_nonneg (pow_pos hz 2).le (sub_nonneg.2 h), mul_nonneg (pow_pos hz 3).le (sub_nonneg.2 h),
        mul_nonneg (pow_pos hz 4).le (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hz2), pow_pos hz 2, pow_pos hz 3,
        mul_nonneg (pow_pos hz 2).le (sub_nonneg.2 hz2), mul_nonneg (pow_pos hz 3).le (sub_nonneg.2 hz2),
        mul_nonneg (pow_pos hz 4).le (sub_nonneg.2 hz2),
        mul_nonneg (mul_nonneg (pow_pos hz 2).le (sub_nonneg.2 hz2)) (sub_nonneg.2 h)]
  nlinarith [mul_nonneg hz.le key]

lemma fh_poly_antideriv (z x : ℝ) :
    HasDerivAt (fun x => -((1 + z/100) * ((z-x) - (z-x)^3/300 + (z-x)^5/100000)
        - ((z-x)^2/200 - (z-x)^4/40000 + (z-x)^6/12000000)))
      ((1 + x/100) * (1 - (z-x)^2/100 + (z-x)^4/20000)) x := by
  have h : DifferentiableAt ℝ (fun x => -((1 + z/100) * ((z-x) - (z-x)^3/300 + (z-x)^5/100000)
        - ((z-x)^2/200 - (z-x)^4/40000 + (z-x)^6/12000000))) x := by fun_prop
  refine h.hasDerivAt.congr_deriv ?_
  simp (disch := fun_prop) [deriv_mul, deriv_add, deriv_sub, deriv_neg, deriv_div_const,
    deriv_const_mul, deriv_pow, deriv_exp, deriv_const_sub]
  ring

lemma fh_J_small {z : ℝ} (hz : 0 < z) (hz2 : z ≤ 16) :
    ∫ x in (0:ℝ)..z, fhJ z x ≤ 1003/1000 * z := by
  have hmono : ∫ x in (0:ℝ)..z, fhJ z x ≤
      ∫ x in (0:ℝ)..z, (1 + x/100) * (1 - (z-x)^2/100 + (z-x)^4/20000) := by
    apply intervalIntegral.integral_mono_on hz.le
    · exact (by unfold fhJ; fun_prop : Continuous (fhJ z)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun x : ℝ =>
        (1 + x/100) * (1 - (z-x)^2/100 + (z-x)^4/20000))).intervalIntegrable _ _
    · intro x hx
      unfold fhJ
      have h1 : 0 ≤ 1 + x/100 := by linarith [hx.1]
      have h2 := fh_expneg_le (v := (z-x)^2/100) (by positivity)
      have h3 : -(z-x)^2/100 = -((z-x)^2/100) := by ring
      rw [h3]
      have h4 : (1 - (z - x) ^ 2 / 100 + ((z - x) ^ 2 / 100) ^ 2 / 2) =
        1 - (z-x)^2/100 + (z-x)^4/20000 := by ring
      rw [h4] at h2
      exact mul_le_mul_of_nonneg_left h2 h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => fh_poly_antideriv z x)
    ((by fun_prop : Continuous (fun x : ℝ =>
        (1 + x/100) * (1 - (z-x)^2/100 + (z-x)^4/20000))).intervalIntegrable _ _)] at hmono
  have := fh_poly_ineq hz hz2
  simp only [sub_self, sub_zero] at hmono
  nlinarith [hmono]

lemma fh_exp_quarter : Real.exp (1/4) < 4/3 := by
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1/4) (by norm_num) (by norm_num)
  norm_num at this ⊢; linarith

lemma fh_J_large {z : ℝ} (hz : 16 ≤ z) :
    ∫ x in (0:ℝ)..z, fhJ z x ≤ 1003/1000 * z := by
  have hz0 : 0 ≤ z := by linarith
  have hmono : ∫ x in (0:ℝ)..z, fhJ z x ≤
      ∫ x in (0:ℝ)..z, (1 + z/100) * Real.exp (1/4 - (z-x)/10) := by
    apply intervalIntegral.integral_mono_on hz0
    · exact (by unfold fhJ; fun_prop : Continuous (fhJ z)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun x : ℝ =>
        (1 + z/100) * Real.exp (1/4 - (z-x)/10))).intervalIntegrable _ _
    · intro x hx
      unfold fhJ
      have h1 : 0 ≤ 1 + x/100 := by linarith [hx.1]
      have h2 : Real.exp (-(z-x)^2/100) ≤ Real.exp (1/4 - (z-x)/10) := by
        apply Real.exp_le_exp.2
        nlinarith [sq_nonneg ((z-x)/10 - 1/2)]
      have h3 : 1 + x/100 ≤ 1 + z/100 := by linarith [hx.2]
      have h4 := Real.exp_pos (-(z-x)^2/100)
      calc (1 + x/100) * Real.exp (-(z-x)^2/100) ≤ (1 + x/100) * Real.exp (1/4 - (z-x)/10) :=
            mul_le_mul_of_nonneg_left h2 h1
        _ ≤ (1 + z/100) * Real.exp (1/4 - (z-x)/10) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have hd : ∀ x, HasDerivAt (fun x => (1 + z/100) * (10 * Real.exp (1/4 - (z-x)/10)))
      ((1 + z/100) * Real.exp (1/4 - (z-x)/10)) x := by
    intro x
    have h : DifferentiableAt ℝ (fun x => (1 + z/100) * (10 * Real.exp (1/4 - (z-x)/10))) x := by
      fun_prop
    refine h.hasDerivAt.congr_deriv ?_
    simp (disch := fun_prop) [deriv_mul, deriv_add, deriv_sub, deriv_neg, deriv_div_const,
      deriv_const_mul, deriv_pow, deriv_exp, deriv_const_sub]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x : ℝ =>
        (1 + z/100) * Real.exp (1/4 - (z-x)/10))).intervalIntegrable _ _)] at hmono
  simp only [sub_self, sub_zero, zero_div] at hmono
  have h5 := Real.exp_pos (1/4 - z/10)
  have h6 := fh_exp_quarter
  have h7 : 0 < 1 + z/100 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h6.le h7.le, mul_pos h7 h5]

lemma fh_J_le {z : ℝ} (hz : 0 < z) : ∫ x in (0:ℝ)..z, fhJ z x ≤ 1003/1000 * z := by
  rcases le_total z 16 with h | h
  · exact fh_J_small hz h
  · exact fh_J_large h

instance fh_prob_inst : IsProbabilityMeasure law := fh_isProb

lemma fh_denominator {z : ℝ} (hz : 0 < z) : denominator z = fhTS z ^ 2 := by
  have hset : {p : ℝ×ℝ | 2*z ≤ p.1+p.2 ∧ z ≤ min p.1 p.2} = Ici z ×ˢ Ici z := by
    ext p
    simp only [mem_setOf_eq, le_min_iff, mem_prod, mem_Ici]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, h2⟩
  unfold denominator
  rw [hset, Measure.prod_prod, fh_law_Ici hz.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (fhTS_pos z).le]
  ring

lemma fh_numerator {z : ℝ} (hz : 0 < z) :
    numerator z ≤ 2 * (fhTS z ^ 2 * ∫ x in (0:ℝ)..z, fhJ z x) := by
  set A : Set (ℝ×ℝ) := {p | p.1 ≤ z ∧ 2*z ≤ p.1+p.2} with hA
  have hAm : MeasurableSet A := by
    rw [hA]
    exact (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
  have hsub : {p : ℝ×ℝ | 2*z ≤ p.1+p.2 ∧ min p.1 p.2 ≤ z} ⊆ A ∪ Prod.swap ⁻¹' A := by
    rintro p ⟨h1, h2⟩
    rcases min_le_iff.1 h2 with h | h
    · left; exact ⟨h, h1⟩
    · right; show p.2 ≤ z ∧ 2*z ≤ p.2 + p.1; exact ⟨h, by linarith⟩
  have hswap : (law.prod law) (Prod.swap ⁻¹' A) = (law.prod law) A := by
    rw [← Measure.map_apply measurable_swap hAm, Measure.prod_swap]
  have hslice : ∀ x, law (Prod.mk x ⁻¹' A) =
      (Iic z).indicator (fun x => ENNReal.ofReal (fhTS (2*z - x))) x := by
    intro x
    by_cases hx : x ≤ z
    · have : Prod.mk x ⁻¹' A = Ici (2*z - x) := by
        ext y; simp only [hA, mem_preimage, mem_setOf_eq, mem_Ici]
        constructor
        · rintro ⟨_, h⟩; linarith
        · intro h; exact ⟨hx, by linarith⟩
      rw [this, fh_law_Ici (by linarith), indicator_of_mem (show x ∈ Iic z from hx)]
    · have : Prod.mk x ⁻¹' A = ∅ := by
        ext y; simp only [hA, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h, _⟩; exact hx h
      rw [this, measure_empty, indicator_of_notMem (show x ∉ Iic z from hx)]
  have hcont : Continuous (fun x => fhTS z ^ 2 * fhJ z x) := by unfold fhJ; fun_prop
  have hJint : (∫⁻ x in Icc 0 z, ENNReal.ofReal (fhTS z ^ 2 * fhJ z x)) =
      ENNReal.ofReal (fhTS z ^ 2 * ∫ x in (0:ℝ)..z, fhJ z x) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz.le,
        intervalIntegral.integral_const_mul]
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
      have : 0 ≤ 1 + x/100 := by linarith [hx.1]
      simp only [Pi.zero_apply, fhJ]
      positivity
  have hA_le : (law.prod law) A ≤ ENNReal.ofReal (fhTS z ^ 2 * ∫ x in (0:ℝ)..z, fhJ z x) := by
    rw [Measure.prod_apply hAm]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Iic]
    unfold law
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ fh_ofReal_meas
      (show Measurable (fun x => ENNReal.ofReal (fhTS (2*z - x))) from
        ENNReal.measurable_ofReal.comp (by unfold fhTS; fun_prop)) measurableSet_Iic]
    calc _ ≤ ∫⁻ x in Iic z, (Icc 0 z).indicator
          (fun x => ENNReal.ofReal (fhTS z ^ 2 * fhJ z x)) x := by
          apply setLIntegral_mono
          · exact (ENNReal.measurable_ofReal.comp hcont.measurable).indicator measurableSet_Icc
          · intro x hx
            simp only [Pi.mul_apply]
            by_cases h0 : 0 ≤ x
            · rw [indicator_of_mem (show x ∈ Icc 0 z from ⟨h0, hx⟩), ← ENNReal.ofReal_mul
                (fh_density_nonneg x), fh_density_of_nonneg h0]
              apply le_of_eq; congr 1
              unfold fhJ fhTS
              have : Real.exp (-x - x^2/200) * Real.exp (-(2*z-x) - (2*z-x)^2/200) =
                  Real.exp (-z - z^2/200) ^ 2 * Real.exp (-(z-x)^2/100) := by
                rw [sq (Real.exp (-z - z^2/200)), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
              linear_combination (1 + x/100) * this
            · rw [fh_density_of_neg (not_le.1 h0)]; simp
      _ ≤ ∫⁻ x, (Icc 0 z).indicator
          (fun x => ENNReal.ofReal (fhTS z ^ 2 * fhJ z x)) x := setLIntegral_le_lintegral _ _
      _ = _ := by rw [lintegral_indicator measurableSet_Icc, hJint]
  have hJnn : 0 ≤ fhTS z ^ 2 * ∫ x in (0:ℝ)..z, fhJ z x := by
    apply mul_nonneg (by positivity)
    apply intervalIntegral.integral_nonneg hz.le
    intro x hx; unfold fhJ
    have : 0 ≤ 1 + x/100 := by linarith [hx.1]
    positivity
  have hE : (law.prod law) {p : ℝ×ℝ | 2*z ≤ p.1+p.2 ∧ min p.1 p.2 ≤ z} ≤
      ENNReal.ofReal (2 * (fhTS z ^ 2 * ∫ x in (0:ℝ)..z, fhJ z x)) := by
    calc _ ≤ (law.prod law) (A ∪ Prod.swap ⁻¹' A) := measure_mono hsub
      _ ≤ (law.prod law) A + (law.prod law) (Prod.swap ⁻¹' A) := measure_union_le _ _
      _ ≤ _ := by
        rw [hswap, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, two_mul]
        exact add_le_add hA_le hA_le
  unfold numerator
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hE

theorem solution :
    MeasureTheory.IsProbabilityMeasure law ∧
    MeasureTheory.Integrable (fun x : ℝ => x) law ∧
    (∀ z : ℝ, 0 ≤ z → (law (Set.Ioi z)).toReal=Real.exp (-z-z^2/200)) ∧
    ∃ m : ℝ, 0 < m ∧ law (Set.Iic m)=1/2 ∧
      ∀ z : ℝ, 0 < z → 0 < denominator z ∧
      ratio z < 2*Real.log 2*z/m ∧ ratio z < 2*z/mean := by
  refine ⟨fh_isProb, fh_integrable_id, fun z hz => ?_, ?_⟩
  · rw [fh_law_Ioi hz, ENNReal.toReal_ofReal (fhTS_pos z).le]; rfl
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  -- median
  obtain ⟨m, ⟨hm0, hm1⟩, hm⟩ : ∃ m ∈ Icc (0:ℝ) 1, m + m^2/200 = Real.log 2 := by
    have hc : ContinuousOn (fun m : ℝ => m + m^2/200) (Icc 0 1) := by fun_prop
    have := intermediate_value_Icc (zero_le_one) hc
    exact this ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hm6 : 6/10 < m := by nlinarith
  refine ⟨m, by linarith, ?_, fun z hz => ?_⟩
  · have hS : fhTS m = 1/2 := by
      unfold fhTS
      rw [show -m - m^2/200 = -Real.log 2 by linarith, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, fh_law_Ioi (by linarith), hS]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp [ENNReal.one_sub_inv_two]
  have hden := fh_denominator hz
  have hS := fhTS_pos z
  have hS2 : 0 < fhTS z ^ 2 := by positivity
  have hratio : ratio z ≤ 2 * ∫ x in (0:ℝ)..z, fhJ z x := by
    unfold ratio
    rw [hden, div_le_iff₀ hS2]
    have := fh_numerator hz
    linarith
  have hJ := fh_J_le hz
  have hmean := fh_mean_le
  have hmpos := fh_mean_pos
  refine ⟨by rw [hden]; exact hS2, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith [mul_pos hz (show (0:ℝ) < m - 6/10 by linarith)]
  · rw [lt_div_iff₀ hmpos]
    have h1 : ratio z * mean ≤ 2 * (1003/1000 * z) * mean := by
      apply mul_le_mul_of_nonneg_right _ hmpos.le; linarith
    nlinarith
