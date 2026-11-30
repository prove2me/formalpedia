-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_capped_exponential_remainder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:20:11.363229+00:00
-- url     : https://prove2.me/submissions/283566ad-c9c1-44da-a0ce-24faeb3770d0

import Mathlib
import Theorems.hex_03.hex_f1.Thm_AvramDividend_Classical_avram_locmoll_capped_test_global_bounds
open Set Filter AvramDividend.Classical
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Capped smooth tests have a uniform exponential Taylor remainder. -/
theorem solution
    (δ R : ℝ) (hδ : 0 < δ) (hδR : δ < R)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0) :
    ∃ (H : ℝ → ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
      (∀ y ∈ Icc δ R, Continuous (H y)) ∧
      (∀ y ∈ Icc δ R, ∀ z ≥ 0, |H y z| ≤ M) ∧
      (∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ y ∈ Icc δ R,
        ∀ x ∈ Icc δ R, dist y x < d →
          ∀ z ≥ 0, |H y z - H x z| ≤ ε) ∧
      (∀ y ∈ Icc δ R, H y 1 = (iteratedDeriv 2 g y - deriv g y)/2) ∧
      (∀ y ∈ Icc δ R, ∀ v : ℝ,
        g (min (y+v) (R+1)) = g y + deriv g y * (Real.exp v-1) +
          (Real.exp v-1)^2 * H y (Real.exp v)) := by
  classical
  let T (k : ℝ → ℝ) (p : ℝ × ℝ) :=
    if p.2 = 0 then iteratedDeriv 2 k p.1/2 else
      (k (p.1+p.2)-k p.1-deriv k p.1*p.2)/p.2^2
  have hTlag (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) (x v : ℝ) (hv : v ≠ 0) :
      ∃ ξ, |ξ-x| ≤ |v| ∧ T k (x,v) = iteratedDeriv 2 k ξ/2 := by
    have hne : x ≠ x+v := by intro h; apply hv; linarith
    have hks : ContDiffOn ℝ (1+1) k (uIcc x (x+v)) := by
      simpa only [one_add_one_eq_two] using hk.contDiffOn
    obtain ⟨ξ,hξ,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne hks
    have hd := ((hk.differentiable (by norm_num)) x).derivWithin
      (uniqueDiffOn_uIcc hne x left_mem_uIcc)
    norm_num [taylorWithinEval_succ,iteratedDerivWithin_one,hd,smul_eq_mul] at he
    refine ⟨ξ,?_,?_⟩
    · rw [uIoo,mem_Ioo] at hξ
      rcases le_total x (x+v) with h | h
      · rw [min_eq_left h,max_eq_right h] at hξ
        rw [abs_of_nonneg (by linarith : 0 ≤ ξ-x),abs_of_nonneg (by linarith : 0 ≤ v)]
        linarith
      · rw [min_eq_right h,max_eq_left h] at hξ
        rw [abs_of_nonpos (by linarith : ξ-x ≤ 0),abs_of_nonpos (by linarith : v ≤ 0)]
        linarith
    · simp only [T,if_neg hv]
      apply (div_eq_iff (pow_ne_zero 2 hv)).2
      convert he using 1 <;> ring
  have hTc (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) : Continuous (T k) := by
    have hk2 := ContDiff.continuous_iteratedDeriv 2 hk (by norm_num)
    have hk1 := hk.continuous_deriv (by norm_num)
    rw [continuous_iff_continuousAt]
    rintro ⟨x,v⟩
    by_cases hv : v = 0
    · subst v
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨d,hd,hdp⟩ := Metric.continuousAt_iff.mp
        (hk2.div_const 2).continuousAt ε hε
      refine ⟨d/3,by positivity,?_⟩
      rintro ⟨y,w⟩ hdist
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero] at hdist
      simp only [T,if_pos rfl]
      by_cases hw : w = 0
      · subst w
        simpa [T] using hdp (show dist y x < d by rw [Real.dist_eq]; linarith [hdist.1])
      · obtain ⟨ξ,hξ,he⟩ := hTlag k hk y w hw
        have hξx : dist ξ x < d := by
          rw [Real.dist_eq]
          calc
            |ξ-x| ≤ |ξ-y|+|y-x| := by
              rw [show ξ-x = (ξ-y)+(y-x) by ring]
              exact abs_add_le _ _
            _ < d := by linarith [hdist.1,hdist.2]
        have hh := hdp hξx
        change dist (T k (y,w)) (iteratedDeriv 2 k x/2) < ε
        rw [he]
        exact hh
    · have hc : ContinuousAt (fun p : ℝ×ℝ =>
          (k (p.1+p.2)-k p.1-deriv k p.1*p.2)/p.2^2) (x,v) := by
        apply ContinuousAt.div
        · exact ((hk.continuous.comp (continuous_fst.add continuous_snd)).sub
            (hk.continuous.comp continuous_fst) |>.sub
              ((hk1.comp continuous_fst).mul continuous_snd)).continuousAt
        · exact (continuous_snd.pow 2).continuousAt
        · exact pow_ne_zero 2 hv
      apply hc.congr
      filter_upwards [(continuous_snd.continuousAt (x := (x,v))).eventually_ne hv] with p hp
      simp [T,hp]
  have hTid (k : ℝ → ℝ) (y v : ℝ) :
      k (y+v) = k y+deriv k y*v+v^2*T k (y,v) := by
    by_cases hv : v=0
    · simp [hv]
    · simp [T,hv]
      field_simp
      <;> ring
  have hexp : ContDiff ℝ 2 Real.exp := Real.contDiff_exp
  have hgT := hTc g hg
  have heT := hTc Real.exp hexp
  have hg1 := hg.continuous_deriv (by norm_num)
  let a := Real.exp (-(R+1))
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let L (z : ℝ) := Real.log (max z a)
  have hL : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro z
    have hc : Continuous (fun z : ℝ => max z a) := continuous_id.max continuous_const
    have hlog : ContinuousAt Real.log (max z a) :=
      Real.continuousAt_log (ne_of_gt (lt_of_lt_of_le ha (le_max_right z a)))
    change ContinuousAt (Real.log ∘ fun z : ℝ => max z a) z
    exact ContinuousAt.comp (f := fun t : ℝ => max t a) (x := z) hlog hc.continuousAt
  let f (x : ℝ) := g (min x (R+1))
  let H (y z : ℝ) := if z=1 then (iteratedDeriv 2 g y-deriv g y)/2 else
    (f (y+L z)-g y-deriv g y*(z-1))/(z-1)^2
  have hFc : Continuous f := hg.continuous.comp (continuous_id.min continuous_const)
  have hFexp (y : ℝ) (hy : y ∈ Icc δ R) (v : ℝ) :
      f (y+L (Real.exp v)) = f (y+v) := by
    by_cases hv : -(R+1) ≤ v
    · simp only [L,a,max_eq_left (Real.exp_le_exp.mpr hv),Real.log_exp]
    · have hv' : v < -(R+1) := lt_of_not_ge hv
      have h1 : y+v ≤ 0 := by linarith [hy.2]
      have h2 : y+(-(R+1)) ≤ 0 := by linarith [hy.2]
      simp only [L,a,max_eq_right (Real.exp_le_exp.mpr hv'.le),Real.log_exp,f]
      rw [hZero _ ((min_le_left _ _).trans h2),hZero _ ((min_le_left _ _).trans h1)]
  have hHcont (p : ℝ×ℝ) (hp : p.1 ∈ Icc δ R) :
      ContinuousAt (fun p : ℝ×ℝ => H p.1 p.2) p := by
    by_cases h : p.2=1
    · let Q (r : ℝ×ℝ) :=
        (T g (r.1,Real.log r.2)-deriv g r.1*T Real.exp (0,Real.log r.2)) /
          (1+Real.log r.2*T Real.exp (0,Real.log r.2))^2
      have hlc : ContinuousAt (fun r : ℝ×ℝ => Real.log r.2) p :=
        (Real.continuousAt_log (by rw [h]; norm_num)).comp continuous_snd.continuousAt
      have hgq := hgT.continuousAt.comp (continuous_fst.continuousAt.prodMk hlc)
      have heq : ContinuousAt (fun r : ℝ×ℝ => T Real.exp (0,Real.log r.2)) p :=
        heT.continuousAt.comp' ((continuousAt_const :
          ContinuousAt (fun _ : ℝ×ℝ => (0:ℝ)) p).prodMk hlc)
      have hQ : ContinuousAt Q p := by
        apply (hgq.sub (hg1.continuousAt.comp continuous_fst.continuousAt |>.mul heq)).div
          ((continuousAt_const.add (hlc.mul heq)).pow 2)
        simp [h]
      apply hQ.congr
      have hpa : a < p.2 := by rw [h]; exact ha1
      have hpb : p.1+Real.log p.2 < R+1 := by simp [h]; linarith [hp.2]
      have hsc : ContinuousAt (fun r : ℝ×ℝ => r.2) p := continuous_snd.continuousAt
      have ha' : ∀ᶠ r : ℝ×ℝ in 𝓝 p, a < r.2 := hsc.eventually (lt_mem_nhds hpa)
      have hb' : ∀ᶠ r : ℝ×ℝ in 𝓝 p, r.1+Real.log r.2 < R+1 :=
        (continuous_fst.continuousAt.add hlc).eventually (gt_mem_nhds hpb)
      filter_upwards [ha',hb'] with r hr hr'
      have hr0 : 0 < r.2 := ha.trans hr
      by_cases hr1 : r.2=1
      · have hExp2 : iteratedDeriv 2 Real.exp 0 = 1 := by
          simpa using congrFun (iteratedDeriv_exp_const_mul 2 (1:ℝ)) (0:ℝ)
        simp [Q,H,T,hr1,hExp2]
        ring
      · have hv : Real.log r.2 ≠ 0 := by
          intro hv; apply hr1; rw [← Real.exp_log hr0,hv,Real.exp_zero]
        have he := hTid Real.exp 0 (Real.log r.2)
        simp only [zero_add,Real.exp_log hr0,Real.exp_zero,Real.deriv_exp] at he
        have he' : r.2-1 = Real.log r.2*(1+Real.log r.2*T Real.exp (0,Real.log r.2)) := by
          linarith [he]
        have hn : 1+Real.log r.2*T Real.exp (0,Real.log r.2) ≠ 0 := by
          intro hn; apply hr1; rw [hn,mul_zero,sub_eq_zero] at he'; exact he'
        have hg' := hTid g r.1 (Real.log r.2)
        simp only [Q,H,if_neg hr1,L,max_eq_left hr.le,f,min_eq_left hr'.le]
        rw [he',hg']
        field_simp
        <;> ring
    · have hcont : ContinuousAt (fun r : ℝ×ℝ =>
          (f (r.1+L r.2)-g r.1-deriv g r.1*(r.2-1))/(r.2-1)^2) p := by
        apply ContinuousAt.div
        · exact (((hFc.comp (continuous_fst.add (hL.comp continuous_snd))).sub
            (hg.continuous.comp continuous_fst)).sub ((hg1.comp continuous_fst).mul
              (continuous_snd.sub continuous_const))).continuousAt
        · exact ((continuous_snd.sub continuous_const).pow 2).continuousAt
        · exact pow_ne_zero 2 (sub_ne_zero.mpr h)
      apply hcont.congr
      filter_upwards [continuous_snd.continuousAt.eventually_ne h] with r hr
      simp [H,hr]
  obtain ⟨_,B,K,hB,hK,hFb,_⟩ :=
    avram_locmoll_capped_test_global_bounds g hg hZero (R+1) (by linarith)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hg1.continuousOn
    (s := Icc δ R)
  let N := B+|D|+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hGb (y : ℝ) (hy : y ∈ Icc δ R) : |g y| ≤ B := by
    simpa [min_eq_left (by linarith [hy.2] : y ≤ R+1)] using hFb y
  have hDb (y : ℝ) (hy : y ∈ Icc δ R) : |deriv g y| ≤ |D| :=
    (by simpa only [Real.norm_eq_abs] using hD y hy : |deriv g y| ≤ D).trans (le_abs_self D)
  have hTail (y : ℝ) (hy : y ∈ Icc δ R) (z : ℝ) (hz : 2 ≤ z) :
      |H y z| ≤ 3*N/(z-1) := by
    have hz1 : 0 < z-1 := by linarith
    simp only [H,if_neg (by linarith : z ≠ 1),abs_div,abs_of_nonneg (sq_nonneg (z-1))]
    apply (div_le_iff₀ (sq_pos_of_ne_zero hz1.ne')).2
    have hsub (u v : ℝ) : |u-v| ≤ |u|+|v| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le u (-v)
    have ht : |f (y+L z)-g y-deriv g y*(z-1)| ≤ B+B+|D| * (z-1) := by
      calc
        _ ≤ |f (y+L z)-g y| + |deriv g y*(z-1)| := hsub _ _
        _ ≤ _ := by
          rw [abs_mul,abs_of_pos hz1]
          exact add_le_add ((hsub _ _).trans (add_le_add (hFb _) (hGb y hy)))
            (mul_le_mul_of_nonneg_right (hDb y hy) hz1.le)
    have hprod : (3*N/(z-1))*(z-1)^2 = 3*N*(z-1) := by
      field_simp
      <;> ring
    rw [hprod]
    dsimp [N]
    nlinarith [mul_nonneg hB (show 0 ≤ z-2 by linarith),
      mul_nonneg (abs_nonneg D) hz1.le]
  have hComp (L' : ℝ) :
      ContinuousOn (fun p : ℝ×ℝ => H p.1 p.2) (Icc δ R ×ˢ Icc 0 L') :=
    fun p hp => (hHcont p hp.1).continuousWithinAt
  obtain ⟨M,hMb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hComp 2)
  refine ⟨H,|M|+3*N,by positivity,?_,?_,?_,?_,?_⟩
  · intro y hy
    rw [continuous_iff_continuousAt]
    intro z
    exact (hHcont (y,z) hy).comp (continuous_const.prodMk continuous_id).continuousAt
  · intro y hy z hz
    by_cases hz' : z ≤ 2
    · have hh := hMb (y,z) ⟨hy,hz,hz'⟩
      rw [Real.norm_eq_abs] at hh
      linarith [le_abs_self M]
    · have hh := hTail y hy z (le_of_not_ge hz')
      have hh' : 3*N/(z-1) ≤ 3*N := (div_le_iff₀ (by linarith)).2
        (by nlinarith [mul_nonneg hN.le (show 0 ≤ z-2 by linarith)])
      linarith [hh.trans hh',abs_nonneg M]
  · intro ε hε
    let L' := 2+6*N/ε
    have hL' : 2 ≤ L' := le_add_of_nonneg_right (div_nonneg (by positivity) hε.le)
    have hU := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hComp L')
    obtain ⟨d,hd,hdp⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
    refine ⟨d,hd,?_⟩
    intro y hy x hx hdist z hz
    by_cases hz' : z ≤ L'
    · have hh := hdp (y,z) ⟨hy,hz,hz'⟩ (x,z) ⟨hx,hz,hz'⟩
        (by simpa [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0 ≤ dist y x)] using hdist)
      exact (by simpa [Real.dist_eq] using hh : |H y z-H x z| < ε).le
    · have hz2 : 2 ≤ z := hL'.trans (le_of_not_ge hz')
      have hsmall : 3*N/(z-1) ≤ ε/2 := by
        apply (div_le_iff₀ (by linarith)).2
        have hh : 6*N ≤ (z-2)*ε := by
          have hh' : 6*N/ε ≤ z-2 := by dsimp [L'] at hz'; linarith
          exact (div_le_iff₀ hε).1 hh'
        nlinarith
      have hsub : |H y z-H x z| ≤ |H y z|+|H x z| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (H y z) (-H x z)
      exact hsub.trans (by linarith [hTail y hy z hz2,hTail x hx z hz2])
  · intro y hy
    simp [H]
  · intro y hy v
    by_cases hv : v=0
    · simp [hv,min_eq_left (by linarith [hy.2] : y ≤ R+1)]
    · have he : Real.exp v ≠ 1 := by
        intro he; apply hv; exact Real.exp_injective (by simpa using he)
      simp only [H,if_neg he,hFexp y hy v]
      change f (y+v) = _
      field_simp
      <;> ring
