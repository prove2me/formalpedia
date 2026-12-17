-- Prove2me | solution 1 for BKMultiUnit.lemma_E_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:22:09.114783+00:00
-- url     : https://prove2.me/submissions/68d6c485-bad2-4913-883f-c537ea07bdbc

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


private lemma total_upper {n : ℕ} (hn : 594 ≤ n) :
    ((n+tn n:ℕ):ℝ)+1 ≤ 1.6*(n:ℝ) := by
  have hnr : (594:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hlog32 : Real.log 32 ≤ 5 := by
    rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]; linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have heq : Real.log (n:ℝ) = Real.log ((n:ℝ)/32)+Real.log 32 := by rw [Real.log_div hn0.ne' (by norm_num)]; ring
  have hln : Real.log n ≤ (n:ℝ)/32+4 := by linarith [Real.log_le_sub_one_of_pos (div_pos hn0 (by norm_num : 0 < (32:ℝ)))]
  have hpos := Real.one_lt_exp_iff.mpr (by positivity : 0 < 1/Real.exp 1)
  have hc := Nat.ceil_lt_add_one (add_nonneg (mul_nonneg (sub_nonneg.mpr hpos.le) hn0.le)
    (mul_nonneg (by norm_num : (0:ℝ)≤1.05) (Real.log_nonneg (by linarith : (1:ℝ)≤n))))
  change (tn n:ℝ) < _ at hc
  push_cast; nlinarith only [hc,hln,hnr,mul_le_mul_of_nonneg_right exp_scale hn0.le]

theorem solution (n : ℕ) (hn : 594 ≤ n) :
    (n : ℝ≥0∞) + 8 ≤ revVCG n (n + tn n) (truncExp (Real.exp 1)) := by
  let e := Real.exp 1
  let c := 1/e
  let d := Real.exp c
  let N : ℝ := (n+tn n:ℕ)
  let u : ℝ := ((n+1:ℕ):ℝ)/(N+1)
  let b := c+8/(e*n)
  have hnR : (594:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have he : 2.5 ≤ e := by dsimp [e]; linarith [Real.exp_one_gt_d9]
  have he0 : 0 < e := Real.exp_pos _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hN1 : 0 < N+1 := by linarith
  have hN2 : 0 < N+2 := by linarith
  have heN := mul_pos he0 hn0
  have hd0 : 0 < d := Real.exp_pos _
  have hd1 : 1 < d := Real.one_lt_exp_iff.mpr (by dsimp [c]; positivity)
  have hd2 : d ≤ 3/2 := exp_scale
  have hc : c ≤ 0.4 := (div_le_iff₀ he0).mpr (by linarith)
  have hb : b ≤ 0.5 := by
    have hh : 8/(e*n) ≤ 0.1 := (div_le_iff₀ heN).mpr (by nlinarith only [mul_le_mul he hnR (by norm_num) he0.le])
    dsimp [b]; linarith
  have hln : 6 ≤ Real.log n := by
    apply (Real.le_log_iff_exp_le hn0).mpr
    rw [show (6:ℝ)=(6:ℕ)*1 by norm_num,Real.exp_nat_mul]
    have HH := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.8) 6
    exact HH.trans (by norm_num; linarith)
  have hceil := Nat.le_ceil ((d-1)*n+1.05*Real.log n)
  change _ ≤ (tn n:ℝ) at hceil
  have ht : 0 < tn n := by
    have HH : 0 < (tn n:ℝ) := by nlinarith only [hceil,hln,mul_nonneg (sub_nonneg.mpr hd1.le) hn0.le]
    exact_mod_cast HH
  have hraw : (5.8:ℝ)/(N+1) ≤ 1-d*u := by
    dsimp only [u]
    rw [le_sub_iff_add_le,← mul_div_assoc,← add_div,div_le_iff₀ hN1]
    dsimp only [N]; push_cast; nlinarith
  have hslack : 8/(e*n) ≤ 5.2/(N+1) := by
    apply (div_le_div_iff₀ heN hN1).mpr
    nlinarith only [total_upper hn,mul_le_mul_of_nonneg_right he hn0.le]
  have hmu : (0.6:ℝ)/(N+1) ≤ c+1-d*u-b := by dsimp [b]; linarith only [hraw,hslack,show (0.6:ℝ)/(N+1)=5.8/(N+1)-5.2/(N+1) by ring]
  have hmu0 : 0 ≤ c+1-d*u-b := (by positivity : 0 ≤ (0.6:ℝ)/(N+1)).trans hmu
  have hvar : d^2*(u*(1-u)/(N+2)) ≤ 4*(1-b)*(c+1-d*u-b) := by
    have huvar : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
    have hdvar : d^2*(u*(1-u)) ≤ (3/2)^2*(1/4) :=
      (mul_le_mul_of_nonneg_left huvar (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hd2 2) (by norm_num))
    have H := mul_le_mul (by linarith : 0.5 ≤ 1-b) hmu (by positivity) (by linarith)
    rw [← mul_div_assoc]
    refine ((div_le_div_of_nonneg_right hdvar hN2.le).trans ?_).trans (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 4) |>.trans_eq (by ring))
    field_simp; nlinarith
  have heLog : Real.log e=1 := Real.log_exp _
  have H := revenue_moment (n := n) ht (r := e) (b := b) (c := c) (by linarith) (by rw [heLog]; linarith) (by linarith) (by rwa [heLog])
  apply le_trans _ H
  rw [heLog,div_one,← ENNReal.ofReal_natCast n,← ENNReal.ofReal_mul hn0.le]
  have h : (n:ℝ)*(e*b) = n+8 := by dsimp [b,c]; field_simp <;> ring
  rw [h,ENNReal.ofReal_add hn0.le (by norm_num)]; norm_num
