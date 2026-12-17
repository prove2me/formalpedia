-- Prove2me | solution 1 for BKMultiUnit.lemma_E_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:24:56.117484+00:00
-- url     : https://prove2.me/submissions/1c277ba9-31e2-4224-88d7-9809881b9098

import Theorems.hex_7a.hex_f1.Thm_BayesProphet_MultiSec_binomial_chernoff_hoeffding
import Theorems.hex_55.hex_5e.Thm_binomial_upper_tail_eq_incomplete_beta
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

open MatrixCompletion
private lemma stat_cdf {N m : ℕ} (hm : m < N) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    orderStatLaw (m+1) N (Iic z) =
      ENNReal.ofReal (∑ k ∈ Finset.Ioo m (N+1), binomialCardinalityProb N k z) := by
  rw [binomial_upper_tail_eq_incomplete_beta N m hm z,orderStatLaw,if_pos (show m+1 ≤ N from hm),withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  have hs : Iic z ∩ Icc (0:ℝ) 1 = Icc 0 z := by ext x; simp; grind [hz.2]
  rw [hs,intervalIntegral.integral_of_le hz.1,← integral_Icc_eq_integral_Ioc]
  let f (x : ℝ) := (N:ℝ) * ((N-1).choose m:ℝ) * x^m*(1-x)^(N-1-m)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have he (x : ℝ) : orderStatDensity (m+1) N x = f x := by
    simp [f,orderStatDensity,show N-(m+1)=N-1-m by omega]; ring
  simp_rw [he]
  symm
  apply ofReal_integral_eq_lintegral_ofReal (hf.continuousOn.integrableOn_compact isCompact_Icc)
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro x hx
  have hx0 := hx.1
  have hx1 := sub_nonneg.mpr (hx.2.trans hz.2)
  dsimp [f]; positivity


private noncomputable def Q (a q : ℝ) := max 0 (min a ((-Real.log q)*(a/Real.log a)))

private lemma q_integrable {n N : ℕ} (hN : n < N) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (Q a) (orderStatLaw (n+1) N) := by
  let _ : IsProbabilityMeasure (orderStatLaw (n+1) N) := lawprob hN
  apply (integrable_const a).mono' (by unfold Q; fun_prop)
  exact Filter.Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left ..)]
    exact max_le ha (min_le_left ..)

private lemma Q_eq {a q : ℝ} (ha : 1 < a) (hq : q ∈ Ioc (0:ℝ) 1) :
    Q a q = upperQuantile (truncExp a) q := by
  rw [quant ha hq,Q]
  have hlog := neg_nonneg.mpr (Real.log_nonpos hq.1.le hq.2)
  rw [max_eq_right (le_min (by linarith : 0 ≤ a) (mul_nonneg hlog (div_nonneg (by linarith) (Real.log_pos ha).le)))]
  congr 1; field_simp

private lemma rev_form {n N : ℕ} (hN : n < N) {a : ℝ} (ha : 1 < a) :
    revVCG n N (truncExp a) = (n:ℝ≥0∞)*ENNReal.ofReal (∫ q, Q a q ∂orderStatLaw (n+1) N) := by
  rw [revVCG,lintegral_const_mul' _ _ (by simp),ofReal_integral_eq_lintegral_ofReal (q_integrable hN (by linarith : 0 ≤ a))
    (Filter.Eventually.of_forall fun q => le_max_left ..)]
  have H := order_statistic_quantile_law (Nat.succ_pos n) hN (truncExp a) (vd ha.le) ENNReal.ofReal ENNReal.measurable_ofReal
  simp only [ENNReal.ofReal_toReal (kth_finite _ _)] at H
  rw [H]
  congr 1
  exact lintegral_congr_ae ((stat_ae hN).mono fun q hq => congrArg ENNReal.ofReal (Q_eq ha hq).symm)

private lemma small_tail {n N : ℕ} (hN : n < N) (hn : 594 ≤ n) (hu : (N:ℝ) ≤ 1.6*n) :
    (orderStatLaw (n+1) N).real (Iic (1/2:ℝ)) ≤ 1/(8*((n:ℝ)+1)) := by
  let p := (1/2:ℝ)
  have hn' : (594:ℝ) ≤ n := by exact_mod_cast hn
  have he : (∑ k ∈ Finset.Ioo n (N+1), binomialCardinalityProb N k p) ≤ Real.exp (-2*(1/8:ℝ)^2*N) := by
    refine le_trans ?_ (BayesProphet.MultiSec.binomial_chernoff_hoeffding N p (1/8) (by norm_num [p]) (by norm_num [p]) (by norm_num)).2
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨h1,h2⟩ := Finset.mem_Ioo.mp hj
      apply Finset.mem_filter.mpr
      have hjn : (n:ℝ) < j := by exact_mod_cast h1
      exact ⟨Finset.mem_range.mpr h2,by dsimp [p]; linarith⟩
    · intro j _ _; change 0 ≤ binomialCardinalityProb N j p; norm_num [p,binomialCardinalityProb] <;> positivity
  rw [measureReal_def,stat_cdf hN (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num),ENNReal.toReal_ofReal]
  · apply he.trans
    rw [show -2*(1/8:ℝ)^2*N= -((N:ℝ)/32) by ring,Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have HH : (2:ℝ)^12 ≤ Real.exp 12 := by
      rw [show (12:ℝ)=(12:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    have H := Real.add_one_le_exp ((N:ℝ)/32-12)
    have hNn : (n:ℝ) ≤ N := by exact_mod_cast hN.le
    have H' := mul_le_mul HH H (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add,show (12:ℝ)+(N/32-12)=N/32 by ring] at H'
    norm_num at H'
    have : (n:ℝ) ≤ N := by exact_mod_cast hN.le
    linarith
  · apply Finset.sum_nonneg; intro j _; unfold binomialCardinalityProb; norm_num <;> positivity

private lemma slope_bound {n : ℕ} (hn : 0 < (n:ℝ)) {r R : ℝ} (hr : 2 ≤ r) (hrR : r ≤ R)
    (hR : R = Real.exp 1/(1+1/(n:ℝ))) :
    r/Real.log r - R/Real.log R ≥ (R-r)/((n:ℝ)+1) := by
  let d := 1/((n:ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hm : AntitoneOn (fun a : ℝ => a/Real.log a + d*a) (Icc r R) := by
    have hp {a : ℝ} (ha : a ∈ Icc r R) : 1 < a := by linarith [ha.1]
    have der {a : ℝ} (ha : a ∈ Icc r R) :
        HasDerivAt (fun z : ℝ => z/Real.log z+d*z) ((Real.log a-1)/(Real.log a)^2+d) a := by
      have h := hp ha
      apply (((hasDerivAt_id a).div (Real.hasDerivAt_log (by linarith)) (Real.log_pos h).ne').add
        ((hasDerivAt_id a).const_mul d)).congr_deriv
      dsimp; field_simp <;> ring
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) (fun a ha => (der ha).continuousAt.continuousWithinAt)
      (fun a ha => (der (interior_subset ha)).hasDerivWithinAt)
    intro a ha
    have hmem : a ∈ Icc r R := interior_subset ha
    have h0 : 0 < 1+1/(n:ℝ) := by positivity
    have hlog : Real.log a ≤ 1-Real.log (1+1/(n:ℝ)) := by
      have H := Real.log_le_log (by linarith [hp hmem]) hmem.2
      rwa [hR,Real.log_div (Real.exp_pos _).ne' h0.ne',Real.log_exp] at H
    have H := Real.one_sub_inv_le_log_of_pos h0
    have hid : 1-(1+1/(n:ℝ))⁻¹ = d := by dsimp [d]; field_simp; ring
    rw [hid] at H
    have hl := Real.log_pos (hp hmem)
    have hs : Real.log a ^2 ≤ 1 := by nlinarith only [mul_nonneg hl.le (by linarith : 0 ≤ 1-Real.log a),hlog,H,hd]
    apply le_sub_iff_add_le.mp
    apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hs hd.le,hlog,H]
  have H := hm (left_mem_Icc.mpr hrR) (right_mem_Icc.mpr hrR) hrR
  dsimp at H; dsimp [d] at H; linarith only [H,show (R-r)/((n:ℝ)+1) = 1/((n:ℝ)+1)*R-1/((n:ℝ)+1)*r by ring]

theorem solution (n : ℕ) (hn : 594 ≤ n) (r : ℝ)
    (hr : r ∈ Icc (2 : ℝ) (Real.exp 1 / (1 + 1 / (n : ℝ)))) :
    revVCG n (n + tn n) (truncExp (Real.exp 1 / (1 + 1 / (n : ℝ)))) ≤
      revVCG n (n + tn n) (truncExp r) := by
  let R := Real.exp 1/(1+1/(n:ℝ))
  let N := n+tn n
  let ν := orderStatLaw (n+1) N
  let D := R-r
  let K := D/((n:ℝ)+1)
  have hhr : 2 ≤ r := hr.1
  have hrR : r ≤ R := hr.2
  have hD : 0 ≤ D := sub_nonneg.mpr hrR
  have hn' : (594:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have hn1p : 0 < (n:ℝ)+1 := by positivity
  have hK : 0 ≤ K := div_nonneg hD hn1p.le
  have hKD : K ≤ D := div_le_self hD (by linarith : 1 ≤ (n:ℝ)+1)
  have hc := Nat.le_ceil ((Real.exp (1/Real.exp 1)-1)*n+1.05*Real.log n)
  change _ ≤ (tn n:ℝ) at hc
  have ht : (0.4:ℝ)*n ≤ tn n := by nlinarith only [hc,Real.log_nonneg hn1,mul_le_mul_of_nonneg_right coarse_scale hn0.le]
  have hN : n<N := by
    have ht0 : 0 < (tn n:ℝ) := by linarith
    have : 0 < tn n := by exact_mod_cast ht0
    dsimp [N]; omega
  letI : IsProbabilityMeasure ν := lawprob hN
  have hslope := slope_bound hn0 hhr hrR (show R=_ from rfl)
  change K ≤ r/Real.log r-R/Real.log R at hslope
  let I := Iic (1/2:ℝ)
  let g := I.indicator (fun _ => D+K)
  have hg : Integrable g ν := (integrable_const _).indicator measurableSet_Iic
  have hpt : ∀ᵐ q ∂ν, Q R q + K*(1-q) ≤ Q r q + g q := by
    filter_upwards [stat_ae hN] with q hq
    have hq0 := hq.1
    have hlq := neg_nonneg.mpr (Real.log_nonpos hq.1.le hq.2)
    have clean (a : ℝ) (ha : 2 ≤ a) : Q a q = min a ((-Real.log q)*(a/Real.log a)) := by
      rw [Q,max_eq_right]; exact le_min (by linarith) (mul_nonneg hlq (div_nonneg (by linarith) (Real.log_pos (by linarith)).le))
    rw [clean r hhr,clean R (hhr.trans hrR)]
    have htK : 0 ≤ r/Real.log r-R/Real.log R := hK.trans hslope
    by_cases hqI : q ∈ I
    · rw [show g q=D+K from indicator_of_mem hqI _]
      have hh : min R (-Real.log q*(R/Real.log R)) ≤ min (r+D) (-Real.log q*(r/Real.log r)+D) := by
        apply le_min
        · rw [show r+D=R by dsimp [D]; ring]
          exact min_le_left ..
        · refine (min_le_right ..).trans ?_
          nlinarith only [mul_nonneg hlq htK,hD]
      rw [min_add_add_right] at hh
      nlinarith only [hh,mul_nonneg hK hq0.le]
    · have hx : (1/2:ℝ) < q := lt_of_not_ge hqI
      have hL : -Real.log q ≤ Real.log 2 := by
        rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr hq0) ((inv_le_comm₀ hq0 (by norm_num : 0<(2:ℝ))).mpr (by linarith))
      have H (a : ℝ) (ha : 2 ≤ a) : (-Real.log q)*(a/Real.log a) ≤ a := by
        have hla := Real.log_pos (by linarith : 1<a)
        rw [← mul_div_assoc,div_le_iff₀ hla]
        nlinarith only [mul_le_mul_of_nonneg_right (hL.trans (Real.log_le_log (by norm_num) ha)) (by linarith : 0 ≤ a)]
      rw [min_eq_right (H R (hhr.trans hrR)),min_eq_right (H r hhr),show g q=0 from indicator_of_notMem hqI _,add_zero]
      have hxL : 1-q ≤ -Real.log q := by linarith [Real.log_le_sub_one_of_pos hq0]
      nlinarith only [mul_le_mul_of_nonneg_left hslope hlq,mul_le_mul_of_nonneg_left hxL hK]
  have hI := integral_mono_ae
    ((q_integrable hN (by linarith : 0 ≤ R)).add ((int_cont hN (fun q => 1-q) (by fun_prop)).const_mul K))
    ((q_integrable hN (by linarith : 0 ≤ r)).add hg) hpt
  simp only [Pi.add_apply] at hI
  change (∫ q, Q R q + K*(1-q) ∂ν) ≤ ∫ q, Q r q+g q ∂ν at hI
  rw [integral_add (q_integrable hN (by linarith)) ((int_cont hN (fun q => 1-q) (by fun_prop)).const_mul K),
    integral_add (q_integrable hN (by linarith)) hg,integral_const_mul,
    integral_sub (integrable_const _) (int_cont hN (fun q => q) continuous_id),integral_const,probReal_univ,one_smul] at hI
  have hgm : (∫ q, g q ∂ν) = ν.real I*(D+K) := by rw [show g=I.indicator (fun _ => D+K) from rfl,integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul]
  rw [hgm] at hI
  have hmean : (∫ q : ℝ, q ∂ν) ≤ 3/4 := by
    rw [(order_statistic_moments (Nat.succ_pos n) hN).1,div_le_iff₀ (by positivity)]
    dsimp [N]; push_cast; linarith
  have hmass : ν.real I ≤ 1/(8*((n:ℝ)+1)) := small_tail hN hn (by linarith only [total_upper hn])
  have hh : ν.real I*(D+K) ≤ K*(1-(∫ q : ℝ, q ∂ν)) := calc
    _ ≤ 1/(8*((n:ℝ)+1))*(2*D) := mul_le_mul hmass (by linarith) (by linarith) (by positivity)
    _ = K*(1/4) := by dsimp [K]; field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK
  change revVCG n N (truncExp R) ≤ revVCG n N (truncExp r)
  rw [rev_form hN (by linarith : 1<R),rev_form hN (by linarith : 1<r)]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by change (∫ q,Q R q ∂ν) ≤ ∫ q,Q r q ∂ν; linarith only [hI,hh])) zero_le
