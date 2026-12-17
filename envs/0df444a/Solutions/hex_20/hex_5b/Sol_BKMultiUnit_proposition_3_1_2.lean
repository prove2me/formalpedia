-- Prove2me | solution 2 for BKMultiUnit.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:26:03.352984+00:00
-- url     : https://prove2.me/submissions/5ebe4101-abec-4678-b4f4-68c6f6b09155

import Definitions.hex_ba.hex_65.Def_BKMultiUnit_compComplexity
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
import Definitions.hex_05.hex_5c.Def_BKMultiUnit_texpClass
import Theorems.hex_95.hex_96.Thm_BKMultiUnit_balanced_truncExp_opt
import Theorems.hex_70.hex_a5.Thm_BKMultiUnit_balanced_reserve_revenue
import Theorems.hex_51.hex_20.Thm_BKMultiUnit_order_statistic_quantile_law

open BKMultiUnit MeasureTheory Set SinglePointPricing.Det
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

private lemma price {r : ℝ} (hr : r ∈ Icc 1 (Real.exp 1)) (p : ℝ) (hp : 0 ≤ p) :
    p * (1 - cdfLeft (truncExp r) p) ≤ 1 := by
  let μ := truncExp r
  let _ : IsProbabilityMeasure μ := prob hr.1
  have he : 1 - cdfLeft μ p = (μ (Ici p)).toReal := by
    rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
    rfl
  change p*(1-cdfLeft μ p) ≤ 1
  rw [he]
  change p * (truncExp r (Ici p)).toReal ≤ 1
  rw [tail hr.1 hp]
  split_ifs with h
  · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have hrp : 0 < r := by linarith [hr.1]
    have hl : Real.log r ≤ 1 := (Real.log_le_iff_le_exp hrp).mpr hr.2
    have hs := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)
    have hz : p/r ≤ Real.exp ((Real.log r / r)*(p-r)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      field_simp
      nlinarith
    have Hz := mul_le_mul_of_nonneg_right hz (Real.exp_pos (-(Real.log r / r)*p)).le
    rw [← Real.exp_add,show Real.log r/r*(p-r)+ -(Real.log r/r)*p = -(Real.log r/r)*r by ring,exp_end hr.1] at Hz
    field_simp at Hz
    convert Hz using 2; ring_nf
  · simp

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

private lemma stat_ae {N m : ℕ} (hm : m < N) : ∀ᵐ q ∂orderStatLaw (m+1) N, q ∈ Ioc (0:ℝ) 1 := by
  rw [orderStatLaw,if_pos (show m+1 ≤ N from hm)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have h : ∀ᵐ q : ℝ ∂volume.restrict (Icc (0:ℝ) 1), q ≠ 0 := by apply ae_restrict_of_ae; simp [ae_iff]
  filter_upwards [h,ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with x hx hI
  exact ⟨lt_of_le_of_ne hI.1 hx.symm,hI.2⟩

private lemma tail_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (v : ℝ) :
    (μ (Ici v)).toReal = 1 - cdfLeft μ v := by
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
  rfl

private lemma kth_finite {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : kthHighest k v ≠ ⊤ := by
  unfold kthHighest
  exact Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞) < ⊤) |>.mpr (fun _ _ => ENNReal.ofReal_lt_top) |>.ne


private lemma family_mem {s : ℝ} (hs : s ∈ Icc 1 (Real.exp 1)) : truncExp s ∈ lambdaRegClass 0 := by
  have hs0 : 0 < s := by linarith [hs.1]
  let _ := prob hs.1
  have tailS (p : ℝ) (hp : 0 ≤ p) : sf (truncExp s) p = if p ≤ s then Real.exp (-(Real.log s/s)*p) else 0 := by
    simp only [sf,tail hs.1 hp]; split_ifs <;> simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine ⟨vd hs.1,?_,s,?_,hs0.le,?_⟩
  · have he : {v : ℝ | 0 ≤ v ∧ 0 < sf (truncExp s) v} = Icc 0 s := by
      ext x; by_cases hx : 0 ≤ x <;> by_cases hxs : x ≤ s <;> simp [hx,hxs,tailS x,Real.exp_pos]
    simp only [IsAlphaSR,he,sub_zero]
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have hxy := (convex_Icc (0:ℝ) s) hx hy ha hb hab
    simp only [smul_eq_mul] at *
    rw [GammaAInv,if_pos rfl,tailS _ hxy.1,if_pos hxy.2,Real.log_exp,
      GammaAInv,if_pos rfl,tailS _ hx.1,if_pos hx.2,Real.log_exp,
      GammaAInv,if_pos rfl,tailS _ hy.1,if_pos hy.2,Real.log_exp]; linarith only [le_of_eq (by ring : -( -(Real.log s/s)*(a*x+b*y)) = a*(-( -(Real.log s/s)*x))+b*(-( -(Real.log s/s)*y)))]
  · rw [Measure.mem_support_iff_forall]
    intro U hU
    have hm : 0 < truncExp s {s} := by
      simp only [truncExp,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton s),indicator_of_mem (mem_singleton s),Pi.one_apply,smul_eq_mul,mul_one]
      exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hs0)).trans_le (le_add_self)
    exact hm.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  · intro p hp
    have he : s*(1-cdfLeft (truncExp s) s) = 1 := by
      rw [tcdf hs.1,tail hs.1 hs0.le,if_pos le_rfl,exp_end hs.1,ENNReal.toReal_ofReal (by positivity)]
      field_simp
    rw [he]; exact price hs _ hp

private lemma seg {μ : Measure ℝ} (hμ : IsValueDist μ) (hc : IsAlphaSR 1 μ) {r : ℝ} (hr : 0 ≤ r)
    (hp : 0 < sf μ r) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Real.exp (t*Real.log (sf μ r)) ≤ sf μ (t*r) := by
  let _ := hμ.1
  have hz : sf μ 0 = 1 := by simp [sf,tail_eq,cdfLeft,hμ.2]
  have h0 : (0:ℝ) ∈ {v : ℝ | 0 ≤ v ∧ 0 < sf μ v} := ⟨le_rfl,hz ▸ zero_lt_one⟩
  have h1 : r ∈ {v : ℝ | 0 ≤ v ∧ 0 < sf μ v} := ⟨hr,hp⟩
  have H := hc.2 h0 h1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have Hmem := hc.1 h0 h1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,zero_add,GammaAInv,if_true,hz,Real.log_one,neg_zero] at H
  have Hpos : 0 < sf μ (t*r) := by simpa only [smul_eq_mul,mul_zero,zero_add] using Hmem.2
  exact (Real.le_log_iff_exp_le Hpos).mp (by linarith)

private lemma quantile_floor {μ : Measure ℝ} (hμ : IsValueDist μ) (hc : IsAlphaSR 1 μ) {r : ℝ}
    (hr : IsMonopolyReserve μ r) (hr0 : 0 < r) (hp : 0 < sf μ r) : Real.exp (-1) ≤ sf μ r := by
  let _ := hμ.1
  let u := -Real.log (sf μ r)
  by_contra! H
  have hu : 1 < u := by have := (Real.log_lt_iff_lt_exp hp).mpr H; dsimp [u]; linarith
  have ht : 1/u ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one (by linarith)).mpr hu.le⟩
  have hs := seg hμ hc hr.1 hp ht
  have hid : (1/u) * Real.log (sf μ r) = -1 := by change 1/(-Real.log (sf μ r))*Real.log (sf μ r) = -1; field_simp [show Real.log (sf μ r) ≠ 0 by dsimp [u] at hu; linarith]
  rw [hid] at hs
  have ht0 := mul_nonneg ht.1 hr.1
  have Hopt := hr.2 _ ht0
  simp only [← tail_eq] at Hopt
  change 1/u*r*sf μ (1/u*r) ≤ r*sf μ r at Hopt
  have H' : (1/u)*Real.exp (-1) ≤ sf μ r := by
    apply le_of_mul_le_mul_right _ hr0
    nlinarith only [Hopt,mul_le_mul_of_nonneg_left hs ht0]
  have hu0 : 0 < u := by linarith
  have H'' : Real.exp (-1) ≤ sf μ r*u := by rwa [show 1/u*Real.exp (-1) = Real.exp (-1)/u by ring,div_le_iff₀ hu0] at H'
  have hep : sf μ r * Real.exp u = 1 := by simp [u,Real.exp_neg,Real.exp_log hp, hp.ne']
  have HH := mul_le_mul_of_nonneg_right H'' (Real.exp_pos u).le
  rw [← Real.exp_add] at HH
  nlinarith only [HH,congrArg (· * u) hep,Real.add_one_lt_exp (show -1+u ≠ 0 by linarith)]

private lemma compare_quant {μ : Measure ℝ} (hμ : IsValueDist μ) (hc : IsAlphaSR 1 μ) {r : ℝ}
    (hr : 0 < r) (hp : 0 < sf μ r) {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) :
    (r*sf μ r) * upperQuantile (truncExp (1/sf μ r)) q ≤ upperQuantile μ q := by
  let _ := hμ.1
  let ρ := sf μ r
  let s := 1/ρ
  have hρ : ρ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := Ici r)))
  have hs : 1 ≤ s := (one_le_div hp).mpr hρ
  let T := truncExp s
  let _ : IsProbabilityMeasure T := prob hs
  let u := upperQuantile T q
  have hu : 0 ≤ u := le_csSup (cap T hq.1) (zeroMem (vd hs) hq.2)
  have hqt : q ≤ sf T u := (qadj (vd hs) hq _).mp le_rfl
  have hu' : u ≤ s := by
    by_contra! hn
    have h0 : sf T u = 0 := by simp [sf,T,tail hs hu,hn.not_ge]
    linarith [hq.1]
  have hsρ : ρ*s = 1 := by dsimp only [s]; field_simp [show ρ ≠ 0 from hp.ne']
  have htu : ρ*u ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hp.le hu,(mul_le_mul_of_nonneg_left hu' hp.le).trans_eq hsρ⟩
  have H := seg hμ hc hr.le hp htu
  have hh : sf T u = Real.exp ((ρ*u)*Real.log ρ) := by
    rw [sf,show T = _ from rfl,tail hs hu,if_pos hu',ENNReal.toReal_ofReal (Real.exp_pos _).le]
    dsimp only [s]
    rw [Real.log_div one_ne_zero hp.ne',Real.log_one,zero_sub]
    congr 1; dsimp only [ρ]; simp only [div_eq_mul_inv,one_mul,inv_inv]; ring
  rw [hh] at hqt
  apply (qadj hμ hq _).mpr
  change q ≤ sf μ (r*ρ*u)
  rw [show r*ρ*u = ρ*u*r by ring]
  exact hqt.trans H

private lemma vg_compare {m N : ℕ} (hm : 0 < m) (hN : m < N) {μ : Measure ℝ} (hμ : IsValueDist μ) (hc : IsAlphaSR 1 μ) {r : ℝ}
    (hr : 0 < r) (hp : 0 < sf μ r) :
    ENNReal.ofReal (r*sf μ r) * revVCG m N (truncExp (1/sf μ r)) ≤ revVCG m N μ := by
  let _ := hμ.1
  have hρ : sf μ r ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := Ici r)))
  have hs := (one_le_div hp).mpr hρ
  have eqVCG (F : Measure ℝ) (hF : IsValueDist F) :
      revVCG m N F = (m:ℝ≥0∞)*∫⁻ q, ENNReal.ofReal (upperQuantile F q) ∂orderStatLaw (m+1) N := by
    rw [revVCG,lintegral_const_mul' _ _ (by simp),← order_statistic_quantile_law (by omega) hN F hF ENNReal.ofReal ENNReal.measurable_ofReal]
    simp only [ENNReal.ofReal_toReal (kth_finite _ _)]
  rw [eqVCG _ (vd hs),eqVCG _ hμ,mul_left_comm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply lintegral_mono_ae
  filter_upwards [stat_ae hN] with q hq
  rw [← ENNReal.ofReal_mul (mul_nonneg hr.le hp.le)]
  exact ENNReal.ofReal_le_ofReal (compare_quant hμ hc hr hp hq)

private lemma no_price {n : ℕ} (μ : Measure ℝ) : revVCG n n μ = 0 := by
  classical
  have hk (v : Fin n → ℝ) : kthHighest (n+1) v = 0 := by
    have hb (i : Fin n) : ¬ n+1 ≤ (Finset.univ.filter (fun j => v i ≤ v j)).card := by
      have H : (Finset.univ.filter (fun j => v i ≤ v j)).card ≤ n := by
        simpa using Finset.card_le_card (Finset.filter_subset (fun j => v i ≤ v j) Finset.univ)
      omega
    simp [kthHighest,hb]
  simp [revVCG,hk]

theorem solution (n : ℕ) : compComplexity n n (lambdaRegClass 0) 1 = compComplexity n n texpClass 1 := by
  refine le_antisymm (le_iInf fun k => le_iInf fun hk => iInf₂_le k ?_)
    (le_iInf fun k => le_iInf fun hk => iInf₂_le k ?_)
  · intro μ hμ
    obtain ⟨hv,hc,_⟩ := hμ
    let _ := hv.1
    simp only [ENNReal.ofReal_one,one_mul]
    apply iSup_le; intro r; apply iSup_le; intro hr
    rw [balanced_reserve_revenue,← ENNReal.ofReal_toReal (measure_ne_top μ (Ici r)),← ENNReal.ofReal_mul hr.1]
    change (n:ℝ≥0∞)*ENNReal.ofReal (r*sf μ r) ≤ _
    by_cases hn : n = 0
    · simp [hn]
    by_cases hr0 : 0 < r
    · by_cases hp : 0 < sf μ r
      · have Hρ := quantile_floor hv (by simpa using hc) hr hr0 hp
        have hρ : sf μ r ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := Ici r)))
        have hs : 1/sf μ r ∈ Icc (1:ℝ) (Real.exp 1) := ⟨(one_le_div hp).mpr hρ,by
          rw [Real.exp_neg,← one_div] at Hρ
          exact (div_le_iff₀ hp).mpr (by simpa [mul_comm] using (div_le_iff₀ (Real.exp_pos 1)).mp Hρ)⟩
        have H := hk (truncExp (1/sf μ r)) ⟨_,hs,rfl⟩
        rw [ENNReal.ofReal_one,one_mul,balanced_truncExp_opt n _ hs] at H
        by_cases hk0 : k = 0
        · simp [hk0,no_price] at H; contradiction
        · rw [mul_comm]
          exact (mul_le_mul_of_nonneg_left H zero_le).trans (vg_compare (by omega) (by omega) hv (by simpa using hc) hr0 hp)
      · have hz : sf μ r = 0 := le_antisymm (le_of_not_gt hp) ENNReal.toReal_nonneg
        simp [hz]
    · simp [(le_antisymm (le_of_not_gt hr0) hr.1 : r = 0)]
  · rintro μ ⟨s,hs,rfl⟩
    exact hk _ (family_mem hs)
