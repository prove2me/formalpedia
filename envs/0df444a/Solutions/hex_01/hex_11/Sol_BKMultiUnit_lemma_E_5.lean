-- Prove2me | solution 1 for BKMultiUnit.lemma_E_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:20:55.642669+00:00
-- url     : https://prove2.me/submissions/c0617e7a-22f1-4cff-b282-be6ea2882ef0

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



theorem solution (n : ℕ) (hn : 594 ≤ n) (r : ℝ)
    (hr : r ∈ Icc (Real.exp 1 / (1 + 1 / (n : ℝ))) (Real.exp 1)) :
    revVCG n (n + tn n) (truncExp (Real.exp 1)) ≤ revVCG n (n + tn n) (truncExp r) + 8 := by
  let e := Real.exp 1
  let N := n+tn n
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have he : 2 < e := by dsimp [e]; linarith [Real.exp_one_gt_d9]
  have hninv : 1/(n:ℝ) ≤ 1 := (div_le_one hn0).mpr hn1
  have hdpos : 0 < 1+1/(n:ℝ) := by positivity
  have hr1 : 1 < r := ((lt_div_iff₀ hdpos).mpr (by linarith : 1*(1+1/(n:ℝ))<e)).trans_le hr.1
  have hgap : (n:ℝ)*(e-r) ≤ 8 := by
    have H := (div_le_iff₀ hdpos).mp hr.1
    have H' := mul_le_mul_of_nonneg_right H hn0.le
    have hid : r*(1+1/(n:ℝ))*(n:ℝ)=r*n+r := by field_simp
    rw [hid] at H'
    nlinarith only [H',hr.2,Real.exp_one_lt_three,show e=Real.exp 1 from rfl]
  have ht : 0 < tn n := by
    apply Nat.ceil_pos.mpr
    have H : 1 < Real.exp (1/Real.exp 1) := Real.one_lt_exp_iff.mpr (by positivity)
    nlinarith only [mul_pos (sub_pos.mpr H) hn0,mul_nonneg (by norm_num : (0:ℝ)≤1.05) (Real.log_nonneg hn1)]
  have hN : n<N := by dsimp [N]; omega
  let ν := orderStatLaw (n+1) N
  let _ : IsProbabilityMeasure ν := lawprob hN
  have form (a : ℝ) (ha : 1 ≤ a) : revVCG n N (truncExp a) = (n:ℝ≥0∞)*∫⁻ q, ENNReal.ofReal (upperQuantile (truncExp a) q) ∂ν := by
    rw [revVCG,lintegral_const_mul' _ _ (by simp)]
    have H := order_statistic_quantile_law (Nat.succ_pos n) hN (truncExp a) (vd ha) ENNReal.ofReal ENNReal.measurable_ofReal
    simp only [ENNReal.ofReal_toReal (kth_finite _ _)] at H
    rw [H]
  have hdiff : ∀ᵐ q ∂ν, ENNReal.ofReal (upperQuantile (truncExp e) q) ≤ ENNReal.ofReal (upperQuantile (truncExp r) q) + ENNReal.ofReal (e-r) := by
    filter_upwards [stat_ae hN] with q hq
    rw [quant hr1 hq,quant (by linarith : 1<e) hq]
    have hlq : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hq.1.le hq.2)
    have hrr : 0 < Real.log r/r := div_pos (Real.log_pos hr1) (by linarith)
    have hrn : 0 ≤ min r (-Real.log q/(Real.log r/r)) := le_min (by linarith) (div_nonneg hlq hrr.le)
    rw [← ENNReal.ofReal_add hrn (sub_nonneg.mpr hr.2)]
    apply ENNReal.ofReal_le_ofReal
    have H := Real.mul_exp_neg_le_exp_neg_one (Real.log r)
    have hc : Real.log r/r ≤ 1/e := by simpa [e,Real.exp_neg,Real.exp_log (by linarith : 0<r),div_eq_mul_inv] using H
    have heLog : Real.log e=1 := Real.log_exp _
    rw [heLog,← min_add_add_right]
    apply le_min
    · nlinarith only [min_le_left e (-Real.log q/(1/e))]
    · exact (min_le_right ..).trans ((div_le_div_of_nonneg_left hlq hrr hc).trans (le_add_of_nonneg_right (sub_nonneg.mpr hr.2)))
  have HI := lintegral_mono_ae hdiff
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one] at HI
  change revVCG n N (truncExp e) ≤ revVCG n N (truncExp r)+8
  rw [form e (by linarith),form r hr1.le]
  refine (mul_le_mul_of_nonneg_left HI zero_le).trans ?_
  rw [mul_add]; apply add_le_add (le_refl _)
  simpa [ENNReal.ofReal_mul (Nat.cast_nonneg n)] using ENNReal.ofReal_le_ofReal hgap
