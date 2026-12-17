-- Prove2me | solution 1 for TargetingNoTransfers.threshold_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:25:26.200153+00:00
-- url     : https://prove2.me/submissions/b909bdc3-211c-4294-a2c4-91db119700f9

import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods
import Definitions.hex_87.hex_63.Def_TargetingNoTransfers_Problem1
open Set MeasureTheory TargetingNoTransfers
open Filter hiding mk

private def pt (t : ℝ) : Pt 2 := mk ![1-t,t]
private def score (t : ℝ) (v : Pt 2) := (1-t)*v 0+t*v 1
private def slope' (v : Pt 2) := v 1-v 0

private lemma pt_mem {t : ℝ} (ht : t ∈ Icc 0 1) : pt t ∈ simplex 2 := by
  constructor
  · intro i; fin_cases i <;> simp [pt,mk,sub_nonneg.mpr ht.2,ht.1]
  · simp [pt,mk,Fin.sum_univ_two]
private lemma score_eq (t : ℝ) (v : Pt 2) : dot (pt t) v = score t v := by
  simp [pt,score,dot,mk,Fin.sum_univ_two]

private noncomputable def extendRule (x : Pt 2 → Pt 2) (t : ℝ) : Pt 2 :=
  if t < 0 then mk ![x (pt 0) 0,0] else if 1 < t then mk ![0,x (pt 1) 1] else x (pt t)

private def LineIC (y : ℝ → Pt 2) : Prop := ∀ t s, score t (y s) ≤ score t (y t)

private lemma extend_ic (x : Pt 2 → Pt 2) (hn : IsAllocation x) (hic : IsIC x) :
    LineIC (extendRule x) := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hnorm (a b : ℝ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
      score a (x (pt b)) ≤ score a (x (pt a)) := by
    simpa only [← score_eq] using hic _ (pt_mem ha) _ (pt_mem hb)
  have bound (s : ℝ) : 0 ≤ extendRule x s 0 ∧ extendRule x s 0 ≤ x (pt 0) 0 ∧
      0 ≤ extendRule x s 1 ∧ extendRule x s 1 ≤ x (pt 1) 1 := by
    unfold extendRule
    split
    · simp [mk,hn _ (pt_mem h0),hn _ (pt_mem h1)]
    split
    · simp [mk,hn _ (pt_mem h0),hn _ (pt_mem h1)]
    rename_i ha hb
    have hs : s ∈ Icc 0 1 := ⟨le_of_not_gt ha,le_of_not_gt hb⟩
    exact ⟨hn _ (pt_mem hs) _,by simpa [score] using hnorm 0 s h0 hs,
      hn _ (pt_mem hs) _,by simpa [score] using hnorm 1 s h1 hs⟩
  intro t s
  obtain ⟨a,b,c,d⟩ := bound s
  by_cases h : t < 0
  · rw [show extendRule x t = _ by exact if_pos h]
    simp only [score,mk,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,mul_zero,add_zero]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-t) (sub_nonneg.mpr b),mul_nonpos_of_nonpos_of_nonneg h.le c]
  by_cases h' : 1 < t
  · rw [show extendRule x t = _ by exact (if_neg h).trans (if_pos h')]
    simp [score,mk]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1-t ≤ 0) a,mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr d)]
  have ht : t ∈ Icc 0 1 := ⟨le_of_not_gt h,le_of_not_gt h'⟩
  rw [show extendRule x t = x (pt t) by simp [extendRule,h,h']]
  unfold extendRule
  split
  · apply le_trans _ (hnorm t 0 ht h0)
    simp [score,mk,mul_nonneg ht.1 (hn _ (pt_mem h0) 1)]
  split
  · apply le_trans _ (hnorm t 1 ht h1)
    simp [score,mk,mul_nonneg (sub_nonneg.mpr ht.2) (hn _ (pt_mem h1) 0)]
  rename_i hl hr
  exact hnorm t s ht ⟨le_of_not_gt hl,le_of_not_gt hr⟩

private lemma mono_slope {y : ℝ → Pt 2} (hy : LineIC y) : Monotone (fun t => slope' (y t)) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | h
  · rfl
  have H := add_le_add (hy a b) (hy b a)
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp
  dsimp [score,slope'] at H ⊢; linarith

private lemma deriv_score {y : ℝ → Pt 2} (hy : LineIC y) (t : ℝ)
    (hd : DifferentiableAt ℝ (fun s => score s (y s)) t) :
    deriv (fun s => score s (y s)) t = slope' (y t) := by
  let U := fun s => score s (y s)
  have hm : IsLocalMin (fun s => U s-score s (y t)) t :=
    Filter.Eventually.of_forall fun s => by dsimp [U]; linarith [hy s t]
  have hlin : HasDerivAt (fun s => score s (y t)) (slope' (y t)) t := by
    unfold score slope'
    convert! (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const ((y t) 0)).add
      ((hasDerivAt_id t).mul_const ((y t) 1)) using 1 <;> simp <;> ring
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hd.hasDerivAt.sub hlin))

private lemma slope_measure {x : Pt 2 → Pt 2} (hx : IsAllocation x) (hi : IsIC x) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ᵐ z ∂ν, z ∈ Icc 0 1) ∧
      ∃ L : ℝ, ∃ S : Set ℝ, S.Countable ∧ ∀ t ∉ S,
        ν.real (Iic t) = slope' (extendRule x t) - L := by
  let d := fun t => slope' (extendRule x t)
  have hmono : Monotone d := mono_slope (extend_ic x hx hi)
  let F := hmono.stieltjesFunction
  let L := -x (pt 0) 0
  let H := x (pt 1) 1
  have hleft (t : ℝ) (ht : t < 0) : F t = L := by
    apply rightLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
    simp [d,extendRule,show s < 0 from hs,slope',mk,L]
  have hright (t : ℝ) (ht : 1 ≤ t) : F t = H := by
    apply rightLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with s hs
    have hs1 := ht.trans_lt hs
    simp [d,extendRule,show ¬s<0 by linarith,hs1,slope',mk,H]
  have hbot : Tendsto F atBot (nhds L) := tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun t ht => (hleft t ht).symm)
  have htop : Tendsto F atTop (nhds H) := tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht => (hright t ht).symm)
  have hL : Function.leftLim F 0 = L := by
    apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Iio (0:ℝ))] with t ht
    exact (hleft t ht).symm
  refine ⟨F.measure,F.isFiniteMeasure hbot htop,?_,L,{t | ¬ ContinuousAt d t},hmono.countable_not_continuousAt,?_⟩
  · have hlo : F.measure (Iio 0) = 0 := by rw [F.measure_Iio hbot,hL]; simp
    have hhi : F.measure (Ioi 1) = 0 := by rw [F.measure_Ioi htop,hright _ le_rfl]; simp
    have he : ∀ᵐ z ∂F.measure, ¬z<0 := ae_iff.mpr (by simpa [Iio] using hlo)
    have he' : ∀ᵐ z ∂F.measure, ¬1<z := ae_iff.mpr (by simpa [Ioi] using hhi)
    exact he.and he' |>.mono fun _ hh => ⟨le_of_not_gt hh.1,le_of_not_gt hh.2⟩
  · intro t ht
    have hc : ContinuousAt d t := by simpa using ht
    have he : F t = d t := hc.continuousWithinAt.rightLim_eq
    have hft : L ≤ F t := by
      calc
        L = F (min 0 t - 1) := (hleft _ (by have := min_le_left (0:ℝ) t; linarith)).symm
        _ ≤ _ := F.mono (by have := min_le_right (0:ℝ) t; linarith)
    rw [Measure.real,F.measure_Iic hbot,ENNReal.toReal_ofReal (sub_nonneg.mpr hft),he]

private noncomputable def mix (ν : Measure ℝ) (t : ℝ) : Pt 2 :=
  mk (fun i => ∫ z, thresholdRule z (pt t) i ∂ν)

private lemma coordInt (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ∀ᵐ z ∂ν, z ∈ Icc 0 1) (t : ℝ) (i : Fin 2) :
    Integrable (fun z => thresholdRule z (pt t) i) ν := by
  refine Integrable.of_bound ?_ 1 ?_
  · have he (z) : thresholdRule z (pt t) i = if t<z then (mk ![z,0] : Pt 2) i else (mk ![0,1-z] : Pt 2) i := by
      by_cases hz : t < z <;> simp [thresholdRule,pt,mk,hz]
    simp_rw [he]
    apply Measurable.aestronglyMeasurable
    apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
    all_goals fin_cases i <;> simp [mk] <;> fun_prop
  · filter_upwards [hν] with z hz
    by_cases h : t<z <;> fin_cases i <;> simp [thresholdRule,pt,mk,h,abs_of_nonneg hz.1,abs_of_nonneg (sub_nonneg.mpr hz.2),hz.2,hz.1]

private lemma slope_mix (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ∀ᵐ z ∂ν, z ∈ Icc 0 1) (t : ℝ) :
    slope' (mix ν t) = ν.real (Iic t) - ∫ z, z ∂ν := by
  have hi : Integrable (fun z : ℝ => z) ν := Integrable.of_bound (by fun_prop) 1
    (hν.mono fun z hz => by simpa [Real.norm_eq_abs,abs_of_nonneg hz.1] using hz.2)
  change (∫ z, thresholdRule z (pt t) 1 ∂ν) - (∫ z, thresholdRule z (pt t) 0 ∂ν) = _
  rw [← integral_sub (coordInt ν hν _ _) (coordInt ν hν _ _),← integral_indicator_one measurableSet_Iic,
    ← integral_sub (f := (Iic t).indicator (1 : ℝ → ℝ)) ((integrable_const (1:ℝ)).indicator measurableSet_Iic) hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  by_cases h : t<z
  · simp [thresholdRule,pt,mk,h,Set.indicator,h.not_ge]
  · simp [thresholdRule,pt,mk,h,Set.indicator,le_of_not_gt h]

private lemma mix_score (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ∀ᵐ z ∂ν, z ∈ Icc 0 1) (s t : ℝ) :
    score s (mix ν t) = ∫ z, score s (thresholdRule z (pt t)) ∂ν := by
  unfold score mix
  change (1-s)*(∫ z, thresholdRule z (pt t) 0 ∂ν)+s*(∫ z, thresholdRule z (pt t) 1 ∂ν) = _
  rw [← integral_const_mul,← integral_const_mul,
    integral_add ((coordInt ν hν t 0).const_mul _) ((coordInt ν hν t 1).const_mul _)]
private lemma mix_ic (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ∀ᵐ z ∂ν, z ∈ Icc 0 1) : LineIC (mix ν) := by
  intro t s
  rw [mix_score ν hν,mix_score ν hν]
  have hi (s : ℝ) : Integrable (fun z => score t (thresholdRule z (pt s))) ν :=
    ((coordInt ν hν s 0).const_mul _).add ((coordInt ν hν s 1).const_mul _)
  apply integral_mono (hi _) (hi _)
  intro z
  by_cases hs : s<z <;> by_cases ht : t<z <;> simp [score,pt,thresholdRule,mk,hs,ht] <;> linarith

private lemma ac_utility {y : ℝ → Pt 2} (hy : LineIC y) :
    AbsolutelyContinuousOnInterval (fun t => score t (y t)) (-2) 3 := by
  let d := fun t => slope' (y t)
  let M := |d (-2)| + |d 3|
  let K : NNReal := ⟨M,add_nonneg (abs_nonneg _) (abs_nonneg _)⟩
  have H (a b) (ha : a ∈ uIcc (-2:ℝ) 3) :
      score a (y a)-score b (y b) ≤ M*|a-b| := by
    rw [uIcc_of_le (by norm_num)] at ha
    have dlow : d (-2) ≤ d a := mono_slope hy ha.1
    have dhigh : d a ≤ d 3 := mono_slope hy ha.2
    calc
      _ ≤ score a (y a)-score b (y a) := by linarith [hy b a]
      _ = (a-b)*d a := by simp [score,d,slope']; ring
      _ ≤ |(a-b)*d a| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul,mul_comm M]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        dsimp [M]; rw [abs_le]
        constructor <;> linarith [neg_abs_le (d (-2)),le_abs_self (d 3),abs_nonneg (d 3),abs_nonneg (d (-2))]
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  simp only [Real.dist_eq,abs_le]
  exact ⟨by have := H b a hb; rw [abs_sub_comm b] at this; change - (M * _) ≤ _; linarith,H a b ha⟩

private lemma representation_line (x : Pt 2 → Pt 2) (hx : IsAllocation x) (hi : IsIC x) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ᵐ z ∂ν, z ∈ Icc 0 1) ∧ ∃ S : Set ℝ,
      S.Countable ∧ ∀ t ∈ Icc 0 1, t ∉ S → x (pt t) = mix ν t := by
  obtain ⟨ν,hf,hs,L,S,hS,hcdf⟩ := slope_measure hx hi
  letI := hf
  refine ⟨ν,hf,hs,S,hS,?_⟩
  let X := extendRule x
  let Y := mix ν
  let U := fun t => score t (X t)
  let V := fun t => score t (Y t)
  let k := L + ∫ z, z ∂ν
  have eqd (t) (ht : t ∉ S) : slope' (X t) - slope' (Y t) = k := by
    dsimp only [X,Y,k]; rw [slope_mix ν hs, hcdf t ht]; ring
  have hx' := extend_ic x hx hi
  have hy := mix_ic ν hs
  have hu := ac_utility hx'
  have hv := ac_utility hy
  have hlin : AbsolutelyContinuousOnInterval (fun t : ℝ => t*k) (-2) 3  := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ‖k‖₊)
    apply LipschitzOnWith.of_dist_le_mul
    intro a _ b _; simp [Real.dist_eq,← sub_mul,abs_mul,mul_comm]
  have hac := (hu.sub hv).sub hlin
  obtain ⟨C,hC⟩ := hac.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hu.ae_differentiableAt,hv.ae_differentiableAt,hS.ae_notMem volume] with t hU hV ht hloc
    have hdU := (hU hloc).hasDerivAt
    have hdV := (hV hloc).hasDerivAt
    rw [deriv_score hx' _ (hU hloc)] at hdU
    rw [deriv_score hy _ (hV hloc)] at hdV
    convert! (hdU.sub hdV).sub ((hasDerivAt_id t).mul_const k) using 1
    have H := eqd t ht
    dsimp only [X,Y] at H
    simp [H])
  have residual (t : ℝ) (ht : t ∈ uIcc (-2:ℝ) 3) : U t - V t - t*k = C := hC t ht
  have left (t : ℝ) (ht : t < 0) : U t - V t = (1-t) * (x (pt 0) 0 - ∫ z, z ∂ν) := by
    dsimp only [U,V,X,Y]
    rw [mix_score ν hs]
    have h : ∫ z, score t (thresholdRule z (pt t)) ∂ν = (1-t)*(∫ z, z ∂ν) := by
      rw [← integral_const_mul]; apply integral_congr_ae
      filter_upwards [hs] with z hz
      simp [score,thresholdRule,pt,mk,ht.trans_le hz.1]
    rw [h]; simp [extendRule,ht,score,mk]; ring
  have right (t : ℝ) (ht : 1 < t) : U t - V t = t * (x (pt 1) 1 - ∫ z, 1-z ∂ν) := by
    dsimp only [U,V,X,Y]
    rw [mix_score ν hs]
    have h : ∫ z, score t (thresholdRule z (pt t)) ∂ν = t*(∫ z, 1-z ∂ν) := by
      rw [← integral_const_mul]; apply integral_congr_ae
      filter_upwards [hs] with z hz
      simp [score,thresholdRule,pt,mk,(hz.2.trans ht.le).not_gt]
    rw [h]; simp [extendRule,ht,show ¬t<0 by linarith,score,mk]; ring
  have hc (t : ℝ) (h : -2 ≤ t ∧ t ≤ 3) := residual t (by simpa [uIcc_of_le (by norm_num : (-2:ℝ) ≤ 3)] using h)
  have H1 := hc (-2) (by norm_num)
  have H2 := hc (-1) (by norm_num)
  have H3 := hc 2 (by norm_num)
  have H4 := hc 3 (by norm_num)
  rw [left _ (by norm_num)] at H1 H2
  rw [right _ (by norm_num)] at H3 H4
  have hC0 : C = 0 := by linarith
  have hk0 : k = 0 := by linarith
  intro t ht hnot
  have H := hc t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have Hd := eqd t hnot
  change score t (extendRule x t)-score t (mix ν t)-t*k = C at H
  change slope' (extendRule x t) - slope' (mix ν t) = k at Hd
  simp only [extendRule,ht.1.not_gt,ht.2.not_gt,if_false,score,slope',hk0,hC0,mul_zero,sub_zero] at H Hd
  ext i
  fin_cases i
  · change x (pt t) 0 = mix ν t 0
    linear_combination H - t*Hd
  · change x (pt t) 1 = mix ν t 1
    linear_combination H + (1-t)*Hd
private lemma simplex_meas : MeasurableSet (simplex 2) := by
  change MeasurableSet ({x : Pt 2 | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = 1})
  apply MeasurableSet.inter
  · simp_rw [Set.ofPred_forall]; exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) (by fun_prop))
  · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)

private lemma on_simplex (P : Primitives 2) : ∀ᵐ θ ∂P.G, θ ∈ simplex 2 :=
  (ae_restrict_mem simplex_meas).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private lemma no_tie (P : Primitives 2) (t : ℝ) : ∀ᵐ θ ∂P.G, θ 1 ≠ t := by
  apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  apply ae_iff.mpr
  rw [Measure.restrict_apply (by simpa using measurableSet_eq_fun (by fun_prop : Measurable (fun θ : Pt 2 => θ 1)) (measurable_const (a := t)))]
  have sub : {x : Pt 2 | ¬ x 1 ≠ t} ∩ simplex 2 ⊆ {mk ![1-t,t]} := by
    rintro θ ⟨hc, ht⟩
    have h1 : θ 1 = t := not_not.mp hc
    have hh := ht.2
    rw [Fin.sum_univ_two,h1] at hh
    apply Set.mem_singleton_iff.mpr
    ext i; fin_cases i <;> simp [mk,h1] <;> linarith
  apply measure_mono_null sub
  haveI := Measure.nullSingletonClass_hausdorff (Pt 2) (by norm_num : (0:ℝ)<1)
  simp [volH,hausdorffNorm]


theorem solution (P : Primitives 2) (x : Pt 2 → Pt 2) (hx : IsAllocation x) (hi : IsIC x) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ᵐ z ∂ν, z ∈ Set.Icc 0 1) ∧
      ∀ᵐ θ ∂P.G, ∀ i, x θ i = ∫ z, thresholdRule z θ i ∂ν := by
  obtain ⟨ν,hν,hs,S,hS,rep⟩ := representation_line x hx hi
  refine ⟨ν,hν,hs,?_⟩
  have hn : ∀ᵐ θ ∂P.G, ∀ t ∈ S, θ 1 ≠ t := (ae_ball_iff hS).mpr fun t _ => no_tie P t
  filter_upwards [on_simplex P,hn] with θ ht hnot
  have he := ht.2
  rw [Fin.sum_univ_two] at he
  have H : pt (θ 1) = θ := by
    ext i; fin_cases i <;> simp [pt,mk] <;> linarith
  have hrep := rep (θ 1) ⟨ht.1 1,by linarith [ht.1 0]⟩ (fun h => hnot _ h rfl)
  intro i
  have hh := congrArg (fun z : Pt 2 => z i) hrep
  change x (pt (θ 1)) i = ∫ z, thresholdRule z (pt (θ 1)) i ∂ν at hh
  simpa [H] using hh
