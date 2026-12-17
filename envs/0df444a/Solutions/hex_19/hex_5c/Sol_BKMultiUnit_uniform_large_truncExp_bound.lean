-- Prove2me | solution 1 for BKMultiUnit.uniform_large_truncExp_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:35:54.081497+00:00
-- url     : https://prove2.me/submissions/5e70fb09-0018-4136-90cd-571f82d9e04e

import Theorems.hex_1c.hex_4c.Thm_BKMultiUnit_order_statistic_moments
import Theorems.hex_51.hex_20.Thm_BKMultiUnit_order_statistic_quantile_law
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_ef.hex_77.Def_BKMultiUnit_tn
open BKMultiUnit MeasureTheory Set
open scoped ENNReal
private lemma dens_mass (a x y : ℝ) (ha : 0 ≤ a) (h : x ≤ y) :
    (∫⁻ v in Ico x y, ENNReal.ofReal (a * Real.exp (-a*v))) =
    ENNReal.ofReal (Real.exp (-a*x) - Real.exp (-a*y)) := by
  have hc : Continuous (fun v : ℝ => a * Real.exp (-a*v)) := by fun_prop
  have hi := (hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (α := ℝ) (a := x) (b := y))).mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun v => mul_nonneg ha (Real.exp_pos _).le),
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
  congr 1
  have hd (v : ℝ) : HasDerivAt (fun z : ℝ => -Real.exp (-a*z)) (a * Real.exp (-a*v)) v := by
    convert! (((hasDerivAt_id v).const_mul (-a)).exp.neg) using 1 <;> simp [mul_comm]
  simpa [sub_eq_add_neg,add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc.intervalIntegrable x y)

private lemma exp_end {r : ℝ} (hr : 1 ≤ r) :
    Real.exp (-(Real.log r / r) * r) = 1/r := by
  have h : 0 < r := by linarith
  rw [neg_mul,div_mul_cancel₀ _ h.ne',Real.exp_neg,Real.exp_log h,one_div]

private lemma prob {r : ℝ} (hr : 1 ≤ r) : IsProbabilityMeasure (truncExp r) := by
  have hp : 0 < r := by linarith
  have ha : 0 ≤ Real.log r / r := div_nonneg (Real.log_nonneg hr) hp.le
  constructor
  simp only [truncExp,Measure.add_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [dens_mass _ _ _ ha hp.le,exp_end hr]
  simp only [mul_zero,Real.exp_zero]
  rw [← ENNReal.ofReal_add (by have := one_div_le_one_div_of_le zero_lt_one hr; linarith) (by positivity)]
  simp

private lemma tail {r : ℝ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 ≤ p) :
    truncExp r (Ici p) = if p ≤ r then ENNReal.ofReal (Real.exp (-(Real.log r / r)*p)) else 0 := by
  have hrp : 0 < r := by linarith
  have ha : 0 ≤ Real.log r / r := div_nonneg (Real.log_nonneg hr) hrp.le
  simp only [truncExp,Measure.add_apply,withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ici,smul_eq_mul]
  have hs : Ici p ∩ Ico 0 r = Ico p r := by ext x; simp; grind
  rw [hs]
  split_ifs with h
  · simp only [indicator_of_mem (show r ∈ Ici p from h),Pi.one_apply,mul_one]
    rw [dens_mass _ _ _ ha h]
    have hh : Real.exp (-(Real.log r / r)*r) ≤ Real.exp (-(Real.log r / r)*p) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha))
    rw [exp_end hr] at hh ⊢
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hh) (by positivity)]
    simp
  · simp [Ico_eq_empty_of_le (le_of_not_ge h),indicator_of_notMem (show r ∉ Ici p from h)]

private lemma tcdf {r : ℝ} (hr : 1 ≤ r) (v : ℝ) :
    1 - cdfLeft (truncExp r) v = ((truncExp r) (Ici v)).toReal := by
  let _ : IsProbabilityMeasure (truncExp r) := prob hr
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
  rfl

private lemma vd {r : ℝ} (hr : 1 ≤ r) : IsValueDist (truncExp r) := by
  refine ⟨prob hr,?_⟩
  have h := tcdf hr 0
  rw [tail hr le_rfl,if_pos (by linarith : (0:ℝ) ≤ r)] at h
  simp only [mul_zero,Real.exp_zero,ENNReal.ofReal_one,ENNReal.toReal_one] at h
  let _ : IsProbabilityMeasure (truncExp r) := prob hr
  exact (ENNReal.toReal_eq_zero_iff _).mp (show cdfLeft (truncExp r) 0 = 0 by linarith) |>.resolve_right (measure_ne_top _ _)

private lemma quant {r x : ℝ} (hr : 1 < r) (hx : x ∈ Ioc (0:ℝ) 1) :
    upperQuantile (truncExp r) x = min r (-Real.log x / (Real.log r / r)) := by
  let a := Real.log r / r
  have hrp : 0 < r := by linarith
  have ha : 0 < a := div_pos (Real.log_pos hr) hrp
  have H {p : ℝ} (hp : 0 ≤ p) : cdfLeft (truncExp r) p ≤ 1-x ↔ p ≤ min r (-Real.log x / a) := by
    have h := tcdf hr.le p
    rw [tail hr.le hp] at h
    by_cases hpr : p ≤ r
    · rw [if_pos hpr, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
      change 1-cdfLeft (truncExp r) p = Real.exp (-a*p) at h
      rw [le_min_iff,and_iff_right hpr,le_div_iff₀ ha]
      have hlog := Real.log_le_iff_le_exp hx.1 (y := -a*p)
      constructor
      · intro hz
        have hb := hlog.mpr (show x ≤ Real.exp (-a*p) by linarith)
        nlinarith
      · intro hz
        have hb := hlog.mp (show Real.log x ≤ -a*p by nlinarith)
        linarith
    · simp [hpr] at h
      simp only [le_min_iff,hpr,false_and,iff_false,not_le]
      linarith [hx.1]
  have hmin : 0 ≤ min r (-Real.log x / a) := le_min hrp.le (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)) ha.le)
  have ub : ∀ p ∈ {v | cdfLeft (truncExp r) v ≤ 1-x}, p ≤ min r (-Real.log x / a) :=
    fun p hp => (le_total 0 p).elim (fun h => (H h).mp hp) (fun h => h.trans hmin)
  exact le_antisymm (csSup_le ⟨_,(H hmin).mpr le_rfl⟩ ub)
    (le_csSup ⟨_,ub⟩ ((H hmin).mpr le_rfl))

private lemma stat_ae {N m : ℕ} (hm : m < N) : ∀ᵐ q ∂orderStatLaw (m+1) N, q ∈ Ioc (0:ℝ) 1 := by
  rw [orderStatLaw,if_pos (show m+1 ≤ N from hm)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have h : ∀ᵐ q : ℝ ∂volume.restrict (Icc (0:ℝ) 1), q ≠ 0 := by apply ae_restrict_of_ae; simp [ae_iff]
  filter_upwards [h,ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with x hx hI
  exact ⟨lt_of_le_of_ne hI.1 hx.symm,hI.2⟩

private lemma kth_finite {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : kthHighest k v ≠ ⊤ := by
  unfold kthHighest
  exact Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞) < ⊤) |>.mpr (fun _ _ => ENNReal.ofReal_lt_top) |>.ne



private lemma lawprob {n N : ℕ} (h : n < N) : IsProbabilityMeasure (orderStatLaw (n+1) N) := by
  constructor
  let _ : IsProbabilityMeasure (truncExp 1) := prob le_rfl
  have H := order_statistic_quantile_law (by omega) h (truncExp 1) (vd le_rfl) (fun _ => 1) measurable_const
  simpa using H.symm


private lemma int_cont {n N : ℕ} (hN : n < N) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable f (orderStatLaw (n+1) N) := by
  letI : IsProbabilityMeasure (orderStatLaw (n+1) N) := lawprob hN
  have hi := hf.continuousOn.integrableOn_compact (μ := orderStatLaw (n+1) N) (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have he : Icc (0:ℝ) 1 =ᵐ[orderStatLaw (n+1) N] univ := (stat_ae hN).mono fun x hx => propext ⟨fun _ => mem_univ x,fun _ => ⟨hx.1.le,hx.2⟩⟩
  simpa [IntegrableOn,Measure.restrict_congr_set he] using hi

private lemma capped_bound {n N : ℕ} (hN : n < N) {a b c : ℝ} :
    let u := ((n+1:ℕ):ℝ)/((N:ℝ)+1)
    let d := Real.exp c
    let y := c+1-d*u
    b < a → b ≤ y → d^2 * (u*(1-u)/((N:ℝ)+2)) ≤ 4*(a-b)*(y-b) →
      b ≤ ∫ x, max 0 (min a (c+1-d*x)) ∂orderStatLaw (n+1) N := by
  intro u d y ha hy hvar
  let D := a+y-2*b
  have hD : 0 < D := by dsimp [D]; linarith
  let ν := orderStatLaw (n+1) N
  letI : IsProbabilityMeasure ν := lawprob hN
  let f (x : ℝ) := max 0 (min a (c+1-d*x))
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hi (g : ℝ → ℝ) (hg : Continuous g) : Integrable g ν := int_cont hN g hg
  let g (x : ℝ) := 4*D*b+4*(a-b)*(y-b) - (4*d*(a-b))*(x-u) - d^2*(x-u)^2
  have hg : Continuous g := by dsimp [g]; fun_prop
  have lb (x : ℝ) : g x ≤ (4*D)*f x := by
    have hf : min a (c+1-d*x) ≤ f x := le_max_right _ _
    apply le_trans _ (mul_le_mul_of_nonneg_left hf (by positivity))
    by_cases h : a ≤ c+1-d*x
    · rw [min_eq_left h]
      dsimp only [g,D]
      nlinarith only [sq_nonneg (d*(x-u) + 2*(a-b))]
    · rw [min_eq_right (le_of_not_ge h), show c+1-d*x = y-d*(x-u) by dsimp [y]; ring]
      dsimp only [g,D]
      nlinarith only [sq_nonneg (d*(x-u) - 2*(y-b))]
  obtain ⟨h1,h2⟩ := order_statistic_moments (m := n+1) (Nat.succ_pos n) hN
  change (∫ x, x ∂ν) = u at h1
  change (∫ x, (x-u)^2 ∂ν) = u*(1-u)/((N:ℝ)+2) at h2
  have hcen : (∫ x, x-u ∂ν) = 0 := by rw [integral_sub (hi (fun x : ℝ => x) continuous_id) (integrable_const _),h1]; simp
  have H : (∫ x, g x ∂ν) ≤ ∫ x, (4*D)*f x ∂ν := integral_mono (hi _ hg) (hi _ (continuous_const.mul hc)) lb
  simp only [g] at H
  rw [integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),integral_sub (integrable_const _) (hi _ (by fun_prop)),
    integral_const,probReal_univ,one_smul,integral_const_mul (4*d*(a-b)),hcen,mul_zero,sub_zero,integral_const_mul (d^2),h2,integral_const_mul (4*D)] at H
  change b ≤ ∫ x, f x ∂ν
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*D)
  linarith

private lemma revenue_moment {n t : ℕ} (ht : 0 < t) {r c b : ℝ} (hr : 1 < r) :
    let u := ((n+1:ℕ):ℝ)/(((n+t:ℕ):ℝ)+1)
    let d := Real.exp c
    let y := c+1-d*u
    b < Real.log r → b ≤ y →
    d^2*(u*(1-u)/(((n+t:ℕ):ℝ)+2)) ≤ 4*(Real.log r-b)*(y-b) →
    (n:ℝ≥0∞)*ENNReal.ofReal (r/Real.log r*b) ≤ revVCG n (n+t) (truncExp r) := by
  intro u d y hb hy hv
  have hp : 0 < r := by linarith
  have ha := Real.log_pos hr
  let ν := orderStatLaw (n+1) (n+t)
  let f (x : ℝ) := max 0 (min (Real.log r) (c+1-d*x))
  have hc : Continuous f := by dsimp [f]; fun_prop
  have H : b ≤ ∫ x, f x ∂ν := capped_bound (by omega : n < n+t) hb hy hv
  have integr : Integrable (fun x => r/Real.log r*f x) ν := int_cont (by omega) _ (continuous_const.mul hc)
  have hbound (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : r/Real.log r*f x ≤ upperQuantile (truncExp r) x := by
    have hd : 0 < d := Real.exp_pos _
    have HS := Real.log_le_sub_one_of_pos (mul_pos hd hx.1)
    rw [Real.log_mul hd.ne' hx.1.ne',show Real.log d = c from Real.log_exp _] at HS
    have hmin : 0 ≤ min (Real.log r) (-Real.log x) := le_min ha.le (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2))
    have hf : f x ≤ min (Real.log r) (-Real.log x) := max_le hmin (min_le_min_left _ (by linarith))
    rw [quant hr hx]
    refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ r/Real.log r)).trans ?_
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ r / Real.log r),div_mul_cancel₀ _ ha.ne']
    apply min_le_min_left
    exact le_of_eq (by field_simp)
  have H' := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ r/Real.log r)
  rw [← integral_const_mul] at H'
  have HE := ENNReal.ofReal_le_ofReal H'
  rw [ofReal_integral_eq_lintegral_ofReal integr (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (le_max_left _ _))] at HE
  rw [revVCG,lintegral_const_mul' _ _ (by simp)]
  have HK := order_statistic_quantile_law (Nat.succ_pos n) (by omega : n+1 ≤ n+t) (truncExp r) (vd hr.le) ENNReal.ofReal ENNReal.measurable_ofReal
  simp only [ENNReal.ofReal_toReal (kth_finite _ _)] at HK
  rw [HK]
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact HE.trans (lintegral_mono_ae ((stat_ae (by omega : n < n+t)).mono fun x hx => ENNReal.ofReal_le_ofReal (hbound x hx)))

private lemma exp_scale : Real.exp (1/Real.exp 1) ≤ 3/2 := by
  have H : 5*(1/Real.exp 1) ≤ 2 := by
    rw [mul_one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  have HH := Real.exp_le_exp.mpr H
  rw [show 5*(1/Real.exp 1) = (5:ℕ)*(1/Real.exp 1) by norm_num,Real.exp_nat_mul,
    show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul] at HH
  have he : (Real.exp 1)^2 ≤ (2.72:ℝ)^2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : 5 ≠ 0)).mp (HH.trans (he.trans (by norm_num)))

private lemma log_four {n : ℕ} (hn : 100 ≤ n) : 4 ≤ Real.log n := by
  have h : (100:ℝ) ≤ n := by exact_mod_cast hn
  apply (Real.le_log_iff_exp_le (by linarith)).mpr
  rw [show (4:ℝ) = (4:ℕ)*1 by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 4).trans (by norm_num; linarith)

private lemma moderate (n : ℕ) (hn : 100 ≤ n) (r : ℝ) (hr : 5/4 ≤ r) :
    (n:ℝ≥0∞) ≤ revVCG n (n+tn n) (truncExp r) := by
  let c := 1/Real.exp 1
  let d := Real.exp c
  let N : ℝ := (n+tn n:ℕ)
  let u : ℝ := ((n+1:ℕ):ℝ)/(N+1)
  let a := Real.log r
  let b := a/r
  have hr1 : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  have ha : 0 < a := Real.log_pos hr1
  have hd0 : 0 < d := Real.exp_pos _
  have hd1 : 1 < d := Real.one_lt_exp_iff.mpr (by dsimp [c]; positivity)
  have hd2 : d ≤ 3/2 := exp_scale
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hN1 : 0 < N+1 := by linarith
  have hN2 : 0 < N+2 := by linarith
  have hceil := Nat.le_ceil ((d-1)*n+1.05*Real.log n)
  change _ ≤ (tn n:ℝ) at hceil
  have hln := log_four hn
  have ht : 0 < tn n := by
    have hh : 0 < (tn n:ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hd1.le) (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hh
  have hb : b ≤ c := by
    have h := Real.mul_exp_neg_le_exp_neg_one a
    simpa [a,b,c,Real.exp_neg,Real.exp_log hr0,div_eq_mul_inv] using h
  have hnfrac : (1:ℝ)/5 ≤ 1-1/r := by
    have h := (div_le_iff₀ hr0).mpr (show 1 ≤ (4/5:ℝ)*r by linarith)
    linarith
  have ha' : (1:ℝ)/5 ≤ a := by
    have h := Real.one_sub_inv_le_log_of_pos hr0
    simpa only [one_div] using hnfrac.trans (by simpa only [one_div] using h)
  have hgap : (1:ℝ)/25 ≤ a-b := by
    have h := mul_le_mul ha' hnfrac (by norm_num) ha.le
    dsimp [b]; nlinarith [show a*(1-1/r) = a-a/r by ring]
  have hm : (37/10)/(N+1) ≤ 1-d*u := by
    dsimp only [u]
    rw [le_sub_iff_add_le,← mul_div_assoc,← add_div,div_le_iff₀ hN1]
    dsimp only [N]; push_cast; nlinarith
  have hmu : (37/10)/(N+1) ≤ c+1-d*u-b := by linarith
  have hmu0 : 0 ≤ c+1-d*u-b := (by positivity : 0 ≤ (37/10)/(N+1)).trans hmu
  have hvar : d^2*(u*(1-u)/(N+2)) ≤ 4*(a-b)*(c+1-d*u-b) := by
    have huvar : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
    have hdvar : d^2*(u*(1-u)) ≤ (3/2)^2*(1/4) :=
      (mul_le_mul_of_nonneg_left huvar (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hd2 2) (by norm_num))
    have H := mul_le_mul hgap hmu (by positivity) (by linarith)
    rw [← mul_div_assoc]
    refine ((div_le_div_of_nonneg_right hdvar hN2.le).trans ?_).trans (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 4) |>.trans_eq (by ring))
    field_simp; nlinarith
  have H := revenue_moment (n := n) ht (b := b) (c := c) hr1 (by linarith) (by linarith) hvar
  have hid : r/Real.log r*b = 1 := by dsimp [b,a]; field_simp [hr0.ne',(Real.log_pos hr1).ne']
  simpa [hid] using H
private lemma cmono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (cdfLeft μ) :=
  fun _ _ h => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio h))

private lemma cap (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q) :
    BddAbove {v : ℝ | cdfLeft μ v ≤ 1 - q} := by
  have h : ∃ x : ℝ, 1 - q < cdfLeft μ x := by
    by_contra! hh
    have hmono : Monotone (Iio : ℝ → Set ℝ) := fun _ _ => Iio_subset_Iio
    have hsup := hmono.measure_iUnion (μ := μ)
    rw [iUnion_Iio,measure_univ] at hsup
    have H : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1-q) := by
      rw [hsup]
      exact iSup_le fun x => by
        simpa [cdfLeft, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (hh x)
    simpa using (ENNReal.ofReal_lt_one.mpr (by linarith : 1-q < 1)).not_ge H
  obtain ⟨x,hx⟩ := h
  exact ⟨x, fun v hv => le_of_not_gt fun h => hx.not_ge ((cmono μ h.le).trans hv)⟩

private lemma zeroMem {μ : Measure ℝ} (h : IsValueDist μ) {q : ℝ} (hq : q ≤ 1) :
    (0 : ℝ) ∈ {v : ℝ | cdfLeft μ v ≤ 1-q} := by
  simpa [cdfLeft,h.2] using sub_nonneg.mpr hq

private lemma qadj {μ : Measure ℝ} (hμ : IsValueDist μ) {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) (v : ℝ) :
    v ≤ upperQuantile μ q ↔ q ≤ (μ (Ici v)).toReal := by
  let _ := hμ.1
  have htail : (μ (Ici v)).toReal = 1 - cdfLeft μ v := by
    rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
    rfl
  rw [htail,le_sub_comm]
  constructor
  · intro hv
    have H (x : Iio v) : cdfLeft μ x ≤ 1-q := by
      by_contra! hh
      have : upperQuantile μ q ≤ x := csSup_le ⟨0,zeroMem hμ hq.2⟩ fun y hy =>
        le_of_not_gt fun hyx => hh.not_ge ((cmono μ hyx.le).trans hy)
      exact x.2.not_ge (hv.trans this)
    have hm : Monotone (fun x : Iio v => Iio (x : ℝ)) := fun _ _ h => Iio_subset_Iio h
    have hu : (⋃ x : Iio v, Iio (x : ℝ)) = Iio v := by
      ext y; simp only [mem_iUnion,mem_Iio]
      exact ⟨fun ⟨x,hx⟩ => hx.trans x.2, fun hy => by
        obtain ⟨x,hx,hx'⟩ := exists_between hy
        exact ⟨⟨x,hx'⟩,hx⟩⟩
    apply (ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hq.2) ?_)
    rw [← hu,hm.measure_iUnion]
    exact iSup_le fun x => by
      simpa [cdfLeft, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (H x)
  · intro hv
    exact le_csSup (cap μ hq.1) hv

private lemma density_step (n j : ℕ) (hj : n+j+2 ≤ 4*(j+1)) {x w : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hw : w ≤ x) :
    orderStatDensity (n+1) (n+j+2) x ≤ 4*(1-w)*orderStatDensity (n+1) (n+j+1) x := by
  have hc := Nat.choose_mul_succ_eq (n+j) n
  rw [show n+j+1-n=j+1 by omega] at hc
  have hcoef : (n+j+2) * (n+j+1).choose n ≤ 4 * ((n+j+1) * (n+j).choose n) := by
    calc
      _ ≤ 4*(j+1)*(n+j+1).choose n := Nat.mul_le_mul_right _ hj
      _ = _ := by rw [mul_assoc,mul_comm (j+1),← hc]; ac_rfl
  have H : ((n:ℝ)+j+2)*((n+j+1).choose n:ℝ) ≤ 4 * (((n:ℝ)+j+1)*((n+j).choose n:ℝ)) := by exact_mod_cast hcoef
  have h0 := hx.1
  have h1 := sub_nonneg.mpr hx.2
  have h' := mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ x^n * (1-x)^j*(1-x))
  have h'' := mul_le_mul_of_nonneg_left (sub_le_sub_left hw 1) (by positivity : 0 ≤ 4*(((n:ℝ)+j+1)*((n+j).choose n:ℝ))*(x^n*(1-x)^j))
  simp only [orderStatDensity,show n+j+2-1=n+j+1 by omega,Nat.add_sub_cancel,
    show n+j+2-(n+1)=j+1 by omega,show n+j+1-(n+1)=j by omega,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ (1-x) j]
  linarith only [h',h'']

private lemma tail_step (n j : ℕ) (hj : n+j+2 ≤ 4*(j+1)) {w : ℝ} (hw : w ≤ 1) :
    orderStatLaw (n+1) (n+j+2) (Ioi w) ≤ ENNReal.ofReal (4*(1-w)) * orderStatLaw (n+1) (n+j+1) (Ioi w) := by
  simp only [orderStatLaw,if_pos (show n+1 ≤ n+j+2 by omega),if_pos (show n+1 ≤ n+j+1 by omega),withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_Ioi.inter measurableSet_Icc) fun x hx => ?_
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 4*(1-w))]
  exact ENNReal.ofReal_le_ofReal (density_step n j hj hx.2 hx.1.le)

private lemma many_tail (n j l : ℕ) (hN : n+j+1+l ≤ 4*(j+1)) {w : ℝ} (hw : w ≤ 1) :
    orderStatLaw (n+1) (n+j+1+l) (Ioi w) ≤ (ENNReal.ofReal (4*(1-w)))^l := by
  induction l with
  | zero =>
    letI : IsProbabilityMeasure (orderStatLaw (n+1) (n+j+1)) := lawprob (by omega)
    simpa using (prob_le_one (μ := orderStatLaw (n+1) (n+j+1)) (s := Ioi w))
  | succ l ih =>
    have hs := tail_step n (j+l) (by omega) hw
    rw [show n+(j+l)+2=n+j+1+(l+1) by omega,show n+(j+l)+1=n+j+1+l by omega] at hs
    rw [pow_succ']
    exact hs.trans (mul_le_mul_of_nonneg_left (ih (by omega)) zero_le)

private lemma cap_mass {n t : ℕ} (ht : 8 < t) (hn : n+t ≤ 4*(t-8)) {w : ℝ} (hw : w ∈ Icc (4/5:ℝ) 1) :
    ENNReal.ofReal w ≤ orderStatLaw (n+1) (n+t) (Iic w) := by
  let ν := orderStatLaw (n+1) (n+t)
  letI : IsProbabilityMeasure ν := lawprob (by omega)
  have h := many_tail n (t-9) 8 (by omega) hw.2
  rw [show n+(t-9)+1+8=n+t by omega,← ENNReal.ofReal_pow (by linarith [hw.2] : 0 ≤ 4*(1-w))] at h
  have hx := sub_nonneg.mpr hw.2
  have hp := pow_le_pow_left₀ hx (show 1-w ≤ 1/5 by linarith [hw.1]) 7
  have hp' : (4*(1-w))^8 ≤ 1-w := by
    rw [mul_pow,pow_succ (1-w) 7]
    nlinarith only [mul_le_mul_of_nonneg_right hp hx,hx]
  have he : ν (Ioi w) ≤ ENNReal.ofReal (1-w) := h.trans (ENNReal.ofReal_le_ofReal hp')
  change _ ≤ ν _
  rw [← compl_Ioi,prob_compl_eq_one_sub measurableSet_Ioi]
  have hh : ENNReal.ofReal w + ENNReal.ofReal (1-w) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith [hw.1]) hx]; simp
  have h' := (add_le_add_right he (ENNReal.ofReal w)).trans_eq hh
  exact ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) h'

private lemma vcg_cap {n t : ℕ} (ht : 0 < t) {r : ℝ} (hr : 1 ≤ r) :
    (n:ℝ≥0∞) * (ENNReal.ofReal r * orderStatLaw (n+1) (n+t) (Iic (1/r))) ≤ revVCG n (n+t) (truncExp r) := by
  have hp : 0 < r := by linarith
  rw [revVCG,lintegral_const_mul' _ _ (by simp)]
  have H := order_statistic_quantile_law (Nat.succ_pos n) (by omega : n+1 ≤ n+t) (truncExp r) (vd hr) ENNReal.ofReal ENNReal.measurable_ofReal
  simp only [ENNReal.ofReal_toReal (kth_finite _ _)] at H
  rw [H,← setLIntegral_const,← lintegral_indicator measurableSet_Iic]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply lintegral_mono_ae
  filter_upwards [stat_ae (by omega : n < n+t)] with q hq
  by_cases hqw : q ≤ 1/r
  · rw [indicator_of_mem (show q ∈ Iic (1/r) from hqw)]
    apply ENNReal.ofReal_le_ofReal
    apply (qadj (vd hr) hq r).mpr
    rwa [tail hr hp.le,if_pos le_rfl,exp_end hr,ENNReal.toReal_ofReal (one_div_pos.mpr hp).le]
  · rw [indicator_of_notMem (show q ∉ Iic (1/r) from hqw)]; exact zero_le


private lemma coarse_scale : (2/5:ℝ) ≤ Real.exp (1/Real.exp 1) - 1 := by
  let c := 1/Real.exp 1
  have h : 919/5000 ≤ c/2 := by
    dsimp [c]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_lt_d9]
  have h1 := Real.add_one_le_exp (c/2)
  have h2 : (1+919/5000:ℝ)^2 ≤ (Real.exp (c/2))^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rw [sq (Real.exp _),← Real.exp_add,show c/2+c/2 = c by ring] at h2
  change _ ≤ Real.exp c-1
  linarith

theorem solution (n : ℕ) (hn : 100 ≤ n) (r : ℝ) (hr : r ∈ Icc (1:ℝ) (Real.exp 1)) :
    (n:ℝ≥0∞) ≤ revVCG n (n+tn n) (truncExp r) := by
  rcases le_total (5/4:ℝ) r with h|h
  · exact moderate n hn r h
  have hlarge : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hc := Nat.le_ceil ((Real.exp (1/Real.exp 1)-1)*n+1.05*Real.log n)
  change _ ≤ (tn n:ℝ) at hc
  have hnum : (n:ℝ)+32 ≤ 3*(tn n:ℝ) := by nlinarith only [hlarge,hc,log_four hn,mul_le_mul_of_nonneg_right coarse_scale (Nat.cast_nonneg (α := ℝ) n)]
  have hnat : n+32 ≤ 3*tn n := by exact_mod_cast hnum
  have hp : 0 < r := by linarith [hr.1]
  have H := cap_mass (n := n) (t := tn n) (by omega) (by omega) (w := 1/r) ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_one hp).mpr hr.1⟩
  have h' := mul_le_mul_of_nonneg_left H (zero_le (a := ENNReal.ofReal r))
  rw [← ENNReal.ofReal_mul hp.le,mul_one_div_cancel hp.ne',ENNReal.ofReal_one] at h'
  refine le_trans ?_ (vcg_cap (n := n) (t := tn n) (by omega) hr.1)
  simpa using mul_le_mul_of_nonneg_left h' (zero_le (a := (n:ℝ≥0∞)))
