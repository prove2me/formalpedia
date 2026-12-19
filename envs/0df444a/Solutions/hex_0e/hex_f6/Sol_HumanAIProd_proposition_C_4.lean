-- Prove2me | solution 1 for HumanAIProd.proposition_C_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:45.821018+00:00
-- url     : https://prove2.me/submissions/ba13185c-f19c-4e05-9e00-01415faf6784

import Mathlib
import Definitions.hex_b2.hex_33.Def_HumanAIProd_Unreliable

open HumanAIProd Set Filter

open MDPFinance.FinancialMarkets

private lemma optimizer (f : ℝ → ℝ) (hf : Continuous f) (tail : ∀ᶠ x in atTop, f x < f 0) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x} (largestMaximizer f) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 tail
  let S := {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x}
  have h0 : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) hf.continuousOn
  have hne : S.Nonempty := by
    refine ⟨x, hx.1, fun y hy => ?_⟩
    rcases le_total y (max R 0) with h | h
    · exact hmax ⟨hy, h⟩
    · exact (hR y ((le_max_left _ _).trans h)).le.trans (hmax ⟨le_rfl, h0⟩)
  have hb : BddAbove S := by
    refine ⟨R, fun x hx => ?_⟩
    exact le_of_not_gt fun h => (hR x h.le).not_ge (hx.2 0 le_rfl)
  have hc : IsClosed S := by
    change IsClosed (Ici (0 : ℝ) ∩ {x | ∀ y, 0 ≤ y → f y ≤ f x})
    simp only [ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const hf)
  exact ⟨hc.csSup_mem hne hb, fun _ hx => le_csSup hb hx⟩


private lemma growthTail {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) (a b : ℝ) :
    ∀ᶠ e in atTop, p (e + a) - γ * e < b := by
  obtain ⟨c, hc, hh⟩ := hp.growth
  obtain ⟨R, hR⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (R - a),
    eventually_gt_atTop ((c * a - b) / (γ - c))] with e he he'
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp he'
  nlinarith [hR (e+a) (by linarith)]


private lemma best {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    {u v q : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let f := fun e => q*p (e+u) + (1-q)*p (e+v) - γ*e
    IsGreatest {e : ℝ | 0 ≤ e ∧ ∀ y, 0 ≤ y → f y ≤ f e} (largestMaximizer f) := by
  intro f
  apply optimizer
  · have hp' := hp.diff.continuous
    unfold f
    fun_prop
  · filter_upwards [growthTail hp u (f 0), eventually_ge_atTop 0] with e he he'
    apply lt_of_le_of_lt _ he
    have hm := hp.mono (add_nonneg he' hv) (add_nonneg he' (hv.trans hu))
      (add_le_add_right hu e)
    change q*p (e+u) + (1-q)*p (e+v) - γ*e ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.2 hq')]


private lemma identify (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hm : ∀ y, 0 ≤ y → f y ≤ f x) (hs : ∀ y, x < y → f y < f x) :
    largestMaximizer f = x := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨hx, hm⟩, fun y hy => le_of_not_gt fun h => (hs y h).not_ge (hy.2 x hx)⟩


private lemma capD (z : ℝ) : HasDerivAt (fun y : ℝ => (max y 0)^2) (2*max z 0) z := by
  rcases lt_trichotomy z 0 with hz|rfl|hz
  · rw [max_eq_right hz.le,mul_zero]
    apply (hasDerivAt_const _ ((0:ℝ)^2)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hz] with y hy using congrArg (·^2) (max_eq_right (show y < 0 from hy).le)
  · rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [slope_def_field,max_eq_right (show y < 0 from hy).le]
    · apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      change 0 < y at hy
      simp [slope_def_field,max_eq_left hy.le,sq,hy.ne']
  · rw [max_eq_left hz.le]
    have h : HasDerivAt (fun y : ℝ => y^2) (2*z) z := by simpa using! ((hasDerivAt_id' z).pow 2)
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with y hy using congrArg (·^2) (max_eq_left (show 0 < y from hy).le)

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ (p : ℝ → ℝ) (γ s q : ℝ), 0 < γ ∧ IsProductionFn p γ ∧ IsRelaxedIARA p ∧ 0 ≤ s ∧
      0 < q ∧ q < 1 ∧
      ∃ al ah : ℝ, 0 ≤ al ∧ al < ah ∧
        0 < pstar p (fun s a => s + a) γ s al q ∧
        pstar p (fun s a => s + a) γ s ah q ≤ ε * pstar p (fun s a => s + a) γ s al q := by
  let q := min (1/2:ℝ) (ε/2)
  have hq : 0 < q := lt_min (by norm_num) (by linarith)
  have hq' : q ≤ 1/2 := min_le_left _ _
  let γ := 1-q/2
  have hγ : 0 < γ := by unfold γ; linarith
  let t := fun x : ℝ => max (x-1) 0
  let r := fun x : ℝ => max (1-(t x)^2) 0
  let f := fun x : ℝ => (r x)^2
  let p := fun x : ℝ => ∫ u in (0:ℝ)..x, f u
  have ht : Monotone t := fun _ _ h => max_le_max (sub_le_sub_right h _) le_rfl
  have ht0 (x : ℝ) : 0 ≤ t x := le_max_right _ _
  have hr : Antitone r := fun x y h => max_le_max (sub_le_sub_left
    (pow_le_pow_left₀ (ht0 _) (ht h) 2) _) le_rfl
  have hr0 (x : ℝ) : 0 ≤ r x := le_max_right _ _
  have hf : Antitone f := fun x y h => pow_le_pow_left₀ (hr0 _) (hr h) 2
  have hf1 (x : ℝ) (hx : x ≤ 1) : f x = 1 := by simp [f,r,t,max_eq_right (sub_nonpos.mpr hx)]
  have hf2 (x : ℝ) (hx : 2 ≤ x) : f x = 0 := by
    have h : 1 ≤ t x := le_trans (by linarith : 1 ≤ x-1) (le_max_left _ _)
    simp [f,r,max_eq_right (by nlinarith : 1-(t x)^2 ≤ 0)]
  have hfd (x : ℝ) : HasDerivAt f (-4*r x*t x) x := by
    have d := (capD (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)
    have d' := (capD (1-(t x)^2)).comp x (d.const_sub 1)
    convert! d' using 1
    unfold r t
    ring
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hfd x).continuousAt
  have hp (x : ℝ) : HasDerivAt p (f x) x := intervalIntegral.integral_hasDerivAt_right
    (cf.intervalIntegrable _ _) cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have pd : Differentiable ℝ p := fun x => (hp x).differentiableAt
  have pd' : deriv p = f := funext fun x => (hp x).deriv
  have p0 : p 0 = 0 := by simp [p]
  have pm : Monotone p := monotone_of_deriv_nonneg pd (fun x => by rw [pd']; exact sq_nonneg _)
  have p1 : p 1 = 1 := by
    have h := (convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv pd.continuous.continuousOn
      pd.differentiableOn (C:=1) (fun x hx => by rw [pd',hf1 _ (interior_subset hx).2])
      0 ⟨le_rfl,zero_le_one⟩ 1 ⟨zero_le_one,le_rfl⟩ zero_le_one
    have h' := image_sub_le_mul_sub_of_deriv_le pd (C:=1)
      (fun x => by rw [pd']; exact pow_le_one₀ (hr0 x) (max_le (sub_le_self _ (sq_nonneg _)) zero_le_one))
      (show (0:ℝ) ≤ 1 from zero_le_one)
    linarith
  have pl (x : ℝ) (hx : 0 ≤ x) : p x ≤ x := by
    have h' := image_sub_le_mul_sub_of_deriv_le pd (C:=1)
      (fun y => by rw [pd']; exact pow_le_one₀ (hr0 y) (max_le (sub_le_self _ (sq_nonneg _)) zero_le_one))
      hx
    linarith
  have p2 (x : ℝ) (hx : 2 ≤ x) : p x = p 2 := by
    apply le_antisymm _ (pm hx)
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2) pd.continuous.continuousOn pd.differentiableOn _
      (mem_Ici.mpr le_rfl) hx hx
    intro y hy
    rw [pd',hf2 y (interior_subset hy)]
  have model : IsProductionFn p γ := by
    refine ⟨fun x hx => p0.ge.trans (pm hx),pm.monotoneOn _,?_,pd,?_,?_⟩
    · apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) pd.continuous.continuousOn
      · exact pd.differentiableOn
      rw [pd']
      exact hf.antitoneOn _
    · rw [pd']
      exact fun x => (hfd x).differentiableAt
    · refine ⟨γ/2,by linarith,?_⟩
      filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (p 2/(γ/2))] with x hx hx'
      rw [p2 _ hx]
      exact (div_le_iff₀' (by linarith : 0 < γ/2)).1 hx'
  have iara : IsRelaxedIARA p := by
    intro x hx y hy hxy
    by_cases h : r y = 0
    · have hz : deriv p y = 0 := by rw [pd']; simp [f,h]
      simp [araExt,hz]
    have hpy := lt_of_le_of_ne (hr0 y) (Ne.symm h)
    have hpx := hpy.trans_le (hr hxy)
    have form (z : ℝ) (hz : 0 < r z) : araExt p z = ((4*t z/r z : ℝ) : EReal) := by
      have hn : deriv p z ≠ 0 := by rw [pd']; exact (sq_pos_of_pos hz).ne'
      rw [araExt,if_neg hn,arrowPrattCoefficient,pd',(hfd z).deriv]
      unfold f
      congr 1
      field_simp
    rw [form x hpx,form y hpy]
    apply EReal.coe_le_coe_iff.2
    exact (div_le_div_iff₀ hpx hpy).2 (mul_le_mul
      (mul_le_mul_of_nonneg_left (ht hxy) (by norm_num : (0:ℝ) ≤ 4))
      (hr hxy) hpy.le (mul_nonneg (by norm_num) (ht0 y)))
  let h := fun s a : ℝ => s+a
  have low : 1 ≤ pstar p h γ 0 0 q := by
    have he := best model (v:=0) (u:=0) le_rfl le_rfl hq.le (by linarith)
    let e := effort p h γ 0 0 q
    have he0 : 0 ≤ e := by simpa [e,effort,h] using he.1.1
    have hopt : q*p 1+(1-q)*p 1-γ ≤ q*p e+(1-q)*p e-γ*e := by
      simpa [e,effort,h] using he.1.2 1 zero_le_one
    have hn : 1 ≤ e := by
      by_contra! hl
      have hγ' : γ < 1 := by unfold γ; linarith
      linarith only [hopt,p1,pl e he0,mul_pos (sub_pos.2 hγ') (sub_pos.2 hl)]
    change 1 ≤ q*p (e+(0+0)) + (1-q)*p (e+(0+0))
    simp only [add_zero]
    linarith [pm hn]
  have high : effort p h γ 0 2 q = 0 := by
    let g := fun e => q*p (e+(0+2))+(1-q)*p (e+(0+0))-γ*e
    have dec (y : ℝ) (hy : 0 < y) : g y < g 0 := by
      unfold g
      simp only [zero_add,add_zero,p0,p2 (y+2) (by linarith)]
      unfold γ
      linarith only [mul_pos hq hy,mul_le_mul_of_nonneg_left (pl y hy.le) (show 0 ≤ 1-q by linarith)]
    refine identify g 0 le_rfl ?_ dec
    intro y hy
    rcases hy.eq_or_lt with rfl|h'
    · exact le_rfl
    exact (dec _ h').le
  refine ⟨p,γ,0,q,hγ,model,iara,le_rfl,hq,by linarith,0,2,le_rfl,by norm_num,zero_lt_one.trans_le low,?_⟩
  unfold pstar
  rw [high]
  simp only [h,zero_add,p0,mul_zero,add_zero]
  have hl := mul_le_mul_of_nonneg_left low hε.le
  unfold pstar at hl
  simp only [h,zero_add,add_zero] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left (pl 2 (by norm_num)) hq.le,show q ≤ ε/2 from min_le_right _ _]
