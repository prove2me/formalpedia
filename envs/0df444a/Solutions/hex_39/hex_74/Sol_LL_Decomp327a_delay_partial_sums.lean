-- Prove2me | solution 1 for LL_Decomp327a.delay_partial_sums
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T03:40:02.494641+00:00
-- url     : https://prove2.me/submissions/da6a5cfd-7b59-4925-a0b3-93d334119c52

import Mathlib
import Definitions.hex_19.hex_af.Def_LL_Decomp327a_delayTerm

open Real Finset Classical

open LL_Decomp327a

open MeasureTheory Filter Topology
open Set (Ioi Ici Icc Ioc)

noncomputable section

private def tail (f : ℝ → ℝ) (x : ℝ) := ∫ t in Ioi x, f t

private lemma tail_deriv {f : ℝ → ℝ} {a x : ℝ} (hi : IntegrableOn f (Ioi a))
    (hc : ContinuousOn f (Ioi a)) (hx : a < x) : HasDerivAt (tail f) (-f x) x := by
  have hd := intervalIntegral.integral_hasDerivAt_left (a := x) (b := x)
    (IntervalIntegrable.refl (f := f)) (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hc.continuousAt (isOpen_Ioi.mem_nhds hx))
  apply (hd.add_const (tail f x)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (intervalIntegral.integral_interval_add_Ioi
    (hi.mono_set (Set.Ioi_subset_Ioi hy.le)) (hi.mono_set (Set.Ioi_subset_Ioi hx.le))).symm

-- Normalization of the adjoint kernel at zero, from Γ'(1).
private lemma log_exp_integral :
    (∫ t : ℝ in Ioi 0, log t * exp (-t)) = -eulerMascheroniConstant := by
  have he : Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] Complex.GammaIntegral := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show 0 < (1 : ℂ).re by simp))] with z hz
    exact Complex.Gamma_eq_integral hz
  have hd := ((Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)).congr_of_eventuallyEq
    he).unique Complex.hasDerivAt_Gamma_one
  apply Complex.ofReal_inj.mp
  simpa only [sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.ofReal_neg] using hd

private def density (t : ℝ) := exp (-t) / t

private lemma density_int {a : ℝ} (ha : 0 < a) : IntegrableOn density (Ioi a) := by
  apply ((integrableOn_exp_neg_Ioi a).div_const a).mono'
  · unfold density
    exact (by fun_prop : Measurable (fun t : ℝ => exp (-t) / t)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h : a < t := ht
  have ht' := ha.trans h
  rw [Real.norm_of_nonneg (show 0 ≤ density t by unfold density; positivity)]
  exact div_le_div_of_nonneg_left (exp_pos _).le ha h.le

private lemma kernel_limit :
    Tendsto (fun x => -tail density x - log x) (𝓝[>] 0) (𝓝 eulerMascheroniConstant) := by
  let f := fun t : ℝ => log t * exp (-t)
  have hf : IntegrableOn f (Ioi 0) := by
    by_contra hn
    have h : tail f 0 = 0 := integral_undef hn
    change (∫ t : ℝ in Ioi 0, log t * exp (-t)) = 0 at h
    linarith [log_exp_integral, one_half_lt_eulerMascheroniConstant]
  have htop : Tendsto f atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    · filter_upwards [eventually_ge_atTop 1] with t ht
      exact mul_nonneg (log_nonneg ht) (exp_pos _).le
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [pow_one]
    have hl := log_le_sub_one_of_pos (show 0 < t by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  have hparts (x : ℝ) (hx : 0 < x) : tail density x - tail f x = -f x := by
    have hd (t : ℝ) (ht : t ∈ Ici x) : HasDerivAt f (density t - f t) t := by
      have ht' : 0 < t := hx.trans_le ht
      apply ((hasDerivAt_log ht'.ne').mul (hasDerivAt_id' t).neg.exp).congr_deriv
      unfold density f
      simp only [Pi.neg_apply]
      ring
    have hi := hf.mono_set (Set.Ioi_subset_Ioi hx.le)
    simpa only [integral_sub (density_int hx) hi, zero_sub, tail] using
      integral_Ioi_of_hasDerivAt_of_tendsto' hd ((density_int hx).sub hi) htop
  have h0 : Tendsto (tail f) (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant)) := by
    rw [← log_exp_integral]
    exact (hf.continuousWithinAt_Ici_primitive_Ioi.mono Set.Ioi_subset_Ici_self).tendsto
  have h1 : Tendsto (fun x : ℝ => x * log x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_mul_log.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have h2 : Tendsto (fun x : ℝ => x⁻¹ * (exp (-x) - 1)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [smul_eq_mul] using ((hasDerivAt_id' (0 : ℝ)).neg.exp.tendsto_slope_zero.mono_left
      (nhdsGT_le_nhdsNE 0))
  have h := h0.neg.add (h1.mul h2)
  rw [neg_neg, zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have he := hparts x hx'
  simp only [f] at he ⊢
  rw [show x * log x * (x⁻¹ * (exp (-x) - 1)) = log x * (exp (-x) - 1) by
    field_simp]
  linarith

private def kernel (x : ℝ) :=
  if x = 0 then exp eulerMascheroniConstant else exp (-tail density x - log x)

private lemma kernel_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt kernel (-(1 - exp (-x)) / x * kernel x) x := by
  have hc : ContinuousOn density (Ioi (x / 2)) := by
    unfold density
    exact (continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun _ ht => (lt_trans (half_pos hx) ht).ne')
  have hd := tail_deriv (density_int (half_pos hx)) hc (half_lt_self hx)
  apply ((hd.neg.sub (hasDerivAt_log hx.ne')).exp.congr_of_eventuallyEq
    (f₁ := kernel) ?_).congr_deriv
  · rw [kernel, if_neg hx.ne']
    simp only [Pi.sub_apply, Pi.neg_apply]
    unfold density
    ring
  filter_upwards [lt_mem_nhds hx] with t ht
  simp [kernel, ht.ne']

private lemma kernel_zero : kernel 0 = exp eulerMascheroniConstant := by simp [kernel]

private lemma kernel_pos (x : ℝ) : 0 < kernel x := by
  unfold kernel
  split <;> exact exp_pos _

private lemma kernel_cont : ContinuousOn kernel (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | hx
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, kernel_zero]
    apply kernel_limit.rexp.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [kernel, (show 0 < x from hx).ne']
  exact (kernel_deriv hx).continuousAt.continuousWithinAt

private lemma kernel_bound {x : ℝ} (hx : 0 ≤ x) : kernel x ≤ exp eulerMascheroniConstant := by
  have hanti : AntitoneOn kernel (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) kernel_cont
    · rw [interior_Ici]
      exact fun t ht => (kernel_deriv ht).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro t ht
    have ht' : 0 < t := ht
    rw [(kernel_deriv ht').deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))) ht'.le)
      (kernel_pos _).le
  rw [← kernel_zero]
  exact hanti (Set.mem_Ici.mpr le_rfl) hx hx

-- Laplace transform of the kernel. Its unit-interval identity supplies
-- both the adjoint differential equation and the exact initial moment.
private def lap (s x : ℝ) := exp (-s * x) * kernel x
private def Q (s : ℝ) := ∫ x in Ioi 0, lap s x

private lemma lap_cont (s : ℝ) : ContinuousOn (lap s) (Ici 0) :=
  (show Continuous (fun x => exp (-s * x)) by fun_prop).continuousOn.mul kernel_cont

private lemma lap_anti {s u x : ℝ} (hs : s ≤ u) (hx : 0 ≤ x) : lap u x ≤ lap s x :=
  mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hs) hx)) (kernel_pos _).le

private lemma lap_pos (s x : ℝ) : 0 < lap s x := mul_pos (exp_pos _) (kernel_pos _)

private lemma lap_int {s : ℝ} (hs : 0 < s) : IntegrableOn (lap s) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mul_const
    (exp eulerMascheroniConstant)).mono'
  · exact ((lap_cont s).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (lap_pos _ _).le]
  exact mul_le_mul_of_nonneg_left (kernel_bound (Set.mem_Ioi.mp ht).le) (exp_pos _).le

private lemma Q_nonneg (s : ℝ) : 0 ≤ Q s :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => (lap_pos _ _).le

private lemma Q_anti : AntitoneOn Q (Ioi 0) := by
  intro s hs t ht h
  exact setIntegral_mono_on (lap_int ht) (lap_int hs) measurableSet_Ioi
    fun _ hx => lap_anti h (Set.mem_Ioi.mp hx).le

private lemma Q_cont : ContinuousOn Q (Ioi 0) := by
  intro s hs
  have h : 0 < s := hs
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated (F := lap) ?_ ?_ (lap_int (half_pos h)) ?_
  · filter_upwards [lt_mem_nhds h] with t ht using (lap_int ht).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (half_lt_self h)] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (lap_pos _ _).le]
    exact lap_anti ht.le (Set.mem_Ioi.mp hx).le
  filter_upwards with x
  unfold lap
  fun_prop

private lemma Q_one : Q 1 = 1 := by
  have hd (x : ℝ) (hx : x ∈ Set.Ioi 0) :
      HasDerivAt (fun t => t * kernel t) (lap 1 x) x := by
    have hx' : 0 < x := hx
    apply ((hasDerivAt_id' x).mul (kernel_deriv hx')).congr_deriv
    simp only [lap, neg_one_mul]
    field_simp
    ring
  have ht : Tendsto (fun t => t * kernel t) atTop (𝓝 1) := by
    have he : Tendsto (tail density) atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
    have he' := he.neg.rexp
    rw [neg_zero, exp_zero] at he'
    apply he'.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [kernel, if_neg ht.ne', exp_sub, exp_log ht]
    field_simp
  simpa [Q] using integral_Ioi_of_hasDerivAt_of_tendsto
    ((continuousWithinAt_id (x := (0 : ℝ))).mul (kernel_cont 0 (by simp)))
    hd (lap_int one_pos) ht

private lemma Q_identity {s : ℝ} (hs : 0 < s) :
    s * Q s + (∫ u in s..s + 1, Q u) = exp eulerMascheroniConstant := by
  have hle : s ≤ s + 1 := by linarith
  have hi : Integrable (Function.uncurry lap)
      ((volume.restrict (Ioc s (s + 1))).prod (volume.restrict (Ioi 0))) := by
    have hc : IntegrableOn (fun _ => (1 : ℝ)) (Ioc s (s + 1)) :=
      integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
    apply (hc.integrable.mul_prod (lap_int hs).integrable).mono'
    · rw [Measure.prod_restrict]
      have hm : ContinuousOn (Function.uncurry lap) (Set.Ioc s (s + 1) ×ˢ Set.Ioi 0) :=
        (show Continuous (fun p : ℝ × ℝ => exp (-p.1 * p.2)) by fun_prop).continuousOn.mul
          (kernel_cont.comp continuous_snd.continuousOn fun _ hp =>
            Set.Ioi_subset_Ici_self hp.2)
      exact hm.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
    change ‖lap p.1 p.2‖ ≤ 1 * lap s p.2
    rw [Real.norm_of_nonneg (lap_pos _ _).le, one_mul]
    exact lap_anti hp.1.1.le (Set.mem_Ioi.mp hp.2).le
  have he (x : ℝ) (hx : 0 < x) :
      (∫ u in Ioc s (s + 1), lap u x) = (1 - exp (-x)) / x * lap s x := by
    have hd (u : ℝ) (_ : u ∈ Set.uIcc s (s + 1)) :
        HasDerivAt (fun v => lap v x / (-x)) (lap u x) u := by
      unfold lap
      apply (((((hasDerivAt_id' u).neg.mul_const x).exp).mul_const (kernel x)).div_const
        (-x)).congr_deriv
      simp only [Pi.neg_apply]
      field_simp
    rw [← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((show Continuous (fun u => lap u x) by unfold lap; fun_prop).intervalIntegrable _ _)]
    unfold lap
    rw [show -(s + 1) * x = -s * x + -x by ring, exp_add]
    ring
  have hd (x : ℝ) (hx : x ∈ Set.Ioi 0) : HasDerivAt (lap s)
      (-(s * lap s x + ∫ u in Ioc s (s + 1), lap u x)) x := by
    rw [he x hx]
    apply ((((hasDerivAt_id' x).const_mul (-s)).exp).mul (kernel_deriv hx)).congr_deriv
    unfold lap
    ring
  have ht : Tendsto (lap s) atTop (𝓝 0) := by
    have hl := (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hs))).mul_const
        (exp eulerMascheroniConstant)
    rw [zero_mul] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun t => (lap_pos _ _).le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact mul_le_mul_of_nonneg_left (kernel_bound ht) (exp_pos _).le
  have hi' : IntegrableOn (fun x => ∫ u in Ioc s (s + 1), lap u x) (Ioi 0) :=
    hi.integral_prod_right
  have h := integral_Ioi_of_hasDerivAt_of_tendsto ((lap_cont s) 0 (by simp)) hd
    (((lap_int hs).const_mul s).add hi').neg ht
  rw [integral_neg, integral_add ((lap_int hs).const_mul s) hi', integral_const_mul,
    ← integral_integral_swap hi, zero_sub, neg_inj] at h
  rw [show lap s 0 = exp eulerMascheroniConstant by simp [lap, kernel_zero]] at h
  rw [intervalIntegral.integral_of_le hle]
  exact h

private lemma Q_interval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable Q volume a b :=
  (Q_cont.mono (show Set.uIcc a b ⊆ Ioi 0 from
    fun _ hx => lt_of_lt_of_le (lt_min ha hb) hx.1)).intervalIntegrable

private lemma Q_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt Q (-Q (s + 1) / s) s := by
  have hs' : 0 < s + 1 := by positivity
  have hd := intervalIntegral.integral_hasFDerivAt (Q_interval hs hs')
    (Q_cont.stronglyMeasurableAtFilter isOpen_Ioi _ hs)
    (Q_cont.stronglyMeasurableAtFilter isOpen_Ioi _ hs')
    (Q_cont.continuousAt (isOpen_Ioi.mem_nhds hs))
    (Q_cont.continuousAt (isOpen_Ioi.mem_nhds hs'))
  have hslide : HasDerivAt (fun x => ∫ t in x..x + 1, Q t) (Q (s + 1) - Q s) s := by
    simpa [Function.comp_def] using hd.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk ((hasDerivAt_id' s).add_const 1))
  apply (((hslide.const_sub (exp eulerMascheroniConstant)).div (hasDerivAt_id' s)
    hs.ne').congr_of_eventuallyEq (f₁ := Q) ?_).congr_deriv
  · field_simp
    linarith [Q_identity hs]
  filter_upwards [lt_mem_nhds hs] with x hx
  apply (eq_div_iff hx.ne').mpr
  linarith [Q_identity hx]

private lemma numeric : exp eulerMascheroniConstant * log 3 ≤ 2 := by
  have hg := eulerMascheroniConstant_lt_eulerMascheroniSeq' 32
  norm_num [eulerMascheroniSeq'] at hg
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow] at hg
  have he : exp eulerMascheroniConstant ≤ 20 / 11 := by
    apply (exp_le_exp.mpr (show eulerMascheroniConstant ≤ 0.595 by linarith [log_two_gt_d9])).trans
    apply (exp_bound' (by norm_num) (by norm_num) (n := 6) (by decide)).trans
    norm_num [sum_range_succ, Nat.factorial]
  nlinarith [log_three_lt_d9, exp_pos eulerMascheroniConstant]

-- Only values on the half-lines starting at 1 (odd) and 2 (even) are used.
private structure DelayData (a : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ici a)
  nonneg : ∀ x, a ≤ x → 0 ≤ f x
  vanishes : ∃ r, ∀ x, r ≤ x → f x = 0

private def step (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := tail f (max (x - 1) b) / x

private lemma shift_integral (f : ℝ → ℝ) (x : ℝ) :
    (∫ t in Ioi x, f (t - 1)) = tail f (x - 1) := by
  unfold tail
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self ((Set.Ioi (x - 1)).indicator f) 1]
  simp only [Set.indicator_apply, Set.mem_Ioi, sub_lt_sub_iff_right]

private lemma compact_int {a : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Ici a))
    (hz : ∃ r, ∀ x, r ≤ x → f x = 0) : IntegrableOn f (Ioi a) := by
  obtain ⟨r, hr⟩ := hz
  have h₁ : IntegrableOn f (Ioc a r) :=
    (hc.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h₂ : IntegrableOn f (Ioi r) :=
    integrableOn_zero.congr_fun (fun _ hx => (hr _ (Set.mem_Ioi.mp hx).le).symm) measurableSet_Ioi
  exact (h₁.union h₂).mono_set Set.Ioi_subset_Ioc_union_Ioi

private lemma DelayData.int {a : ℝ} {f : ℝ → ℝ} (hf : DelayData a f) :
    IntegrableOn f (Ioi a) := compact_int hf.cont hf.vanishes

private lemma DelayData.weight {a : ℝ} {f w : ℝ → ℝ} (hf : DelayData a f)
    (hw : ContinuousOn w (Ici a)) : IntegrableOn (fun x => f x * w x) (Ioi a) := by
  apply compact_int (hf.cont.mul hw)
  obtain ⟨r, hr⟩ := hf.vanishes
  exact ⟨r, fun x hx => by rw [Pi.mul_apply, hr x hx, zero_mul]⟩

private lemma DelayData.tailData {a : ℝ} {f : ℝ → ℝ} (hf : DelayData a f) :
    DelayData a (tail f) := by
  refine ⟨hf.int.continuousOn_Ici_primitive_Ioi, ?_, ?_⟩
  · intro x hx
    exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      hf.nonneg t (hx.trans (Set.mem_Ioi.mp ht).le)
  obtain ⟨r, hr⟩ := hf.vanishes
  refine ⟨r, fun x hx => ?_⟩
  unfold tail
  exact (setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))
    (fun t ht => hr t (hx.trans (Set.mem_Ioi.mp ht).le))).trans (by simp)

private lemma DelayData.next {a b : ℝ} {f : ℝ → ℝ} (hf : DelayData b f) (ha : 0 < a) :
    DelayData a (step b f) := by
  have ht := hf.tailData
  constructor
  · exact (ht.cont.comp (show Continuous (fun x => max (x - 1) b) by fun_prop).continuousOn
      (fun _ _ => Set.mem_Ici.mpr (le_max_right _ _))).div continuousOn_id
        (fun _ hx => (ha.trans_le hx).ne')
  · exact fun x hx => div_nonneg (ht.nonneg _ (le_max_right _ _)) (ha.le.trans hx)
  obtain ⟨r, hr⟩ := ht.vanishes
  refine ⟨r + 1, fun x hx => ?_⟩
  rw [step, hr _ (le_max_of_le_left (by linarith)), zero_div]

-- Integration by parts transfers a moment of a new term to its predecessor.
private lemma transfer {a b : ℝ} {f v w : ℝ → ℝ} (hf : DelayData b f)
    (ha : 0 < a) (hab : a ≤ b + 1) (hw : ContinuousOn w (Ici a))
    (hd : ∀ x, a ≤ x → HasDerivAt v (w x / x) x) :
    (∫ x in Ioi a, step b f x * w x) =
      (∫ x in Ioi b, f x * v (x + 1)) - tail f b * v a := by
  have hv : ContinuousOn v (Ici a) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hw' : ContinuousOn (fun x => w x / x) (Ici a) :=
    hw.div continuousOn_id fun _ hx => (ha.trans_le hx).ne'
  have hm : Set.MapsTo (fun x => x + 1) (Ici b) (Ici a) :=
    fun _ hx => hab.trans (add_le_add_left (Set.mem_Ici.mp hx) _)
  have hi := (hf.next ha).weight hw
  rw [← intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Set.Ioi_subset_Ioi hab))]
  have hlow : (∫ x in a..b + 1, step b f x * w x) = tail f b * (v (b + 1) - v a) := by
    have hs : Set.uIcc a (b + 1) ⊆ Ici a := by
      rw [Set.uIcc_of_le hab]
      exact Set.Icc_subset_Ici_self
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (hs hx)) (hw'.mono hs).intervalIntegrable,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    intro x hx
    simp only [step, max_eq_right (by linarith [hx.2] : x - 1 ≤ b)]
    ring
  have hhigh : (∫ x in Ioi (b + 1), step b f x * w x) =
      ∫ t in Ioi b, tail f t * (w (t + 1) / (t + 1)) := by
    have he := shift_integral (fun t => tail f t * (w (t + 1) / (t + 1))) (b + 1)
    rw [add_sub_cancel_right] at he
    rw [show (∫ t in Ioi b, tail f t * (w (t + 1) / (t + 1))) = _ from he.symm]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [step, max_eq_left (by linarith [Set.mem_Ioi.mp hx] : b ≤ x - 1), sub_add_cancel]
    ring
  have ht := hf.tailData
  have hi₁ := ht.weight (hw'.comp (continuous_add_const 1).continuousOn hm)
  have hi₂ := hf.weight (hv.comp (continuous_add_const 1).continuousOn hm)
  have hd₁ (x : ℝ) (hx : x ∈ Set.Ioi b) : HasDerivAt (tail f) (-f x) x :=
    tail_deriv hf.int (hf.cont.mono Set.Ioi_subset_Ici_self) hx
  have hd₂ (x : ℝ) (hx : x ∈ Set.Ioi b) :
      HasDerivAt (fun t => v (t + 1)) (w (x + 1) / (x + 1)) x :=
    (hd (x + 1) (hm (Set.Ioi_subset_Ici_self hx))).comp_add_const x 1
  have hzero : Tendsto (fun t => tail f t * v (t + 1)) (𝓝[>] b)
      (𝓝 (tail f b * v (b + 1))) :=
    (((ht.cont.mul (hv.comp (continuous_add_const 1).continuousOn hm)) b
      (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self).tendsto
  have hinf : Tendsto (fun t => tail f t * v (t + 1)) atTop (𝓝 0) := by
    obtain ⟨r, hr⟩ := ht.vanishes
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop r] with t ht'
    rw [hr t ht', zero_mul]
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul hd₁ hd₂ hi₁
    (show IntegrableOn (fun t => -f t * v (t + 1)) (Ioi b) by
      simp only [neg_mul]; exact hi₂.neg) hzero hinf
  simp only [neg_mul, integral_neg] at hparts
  rw [hlow, hhigh, hparts]
  ring

private def A (k : ℕ) := delayTerm (2*k + 1)
private def B (k : ℕ) := delayTerm (2*k + 2)

private lemma A_zero (x : ℝ) : A 0 x = max (3 - x) 0 / x := by
  simp [A, delayTerm]

private lemma B_step (k : ℕ) {x : ℝ} (hx : 2 ≤ x) : B k x = step 1 (A k) x := by
  rw [B, delayTerm, if_neg (by omega), shift_integral, step, max_eq_left (by linarith)]
  rfl

private lemma A_step (k : ℕ) : A (k+1) = step 2 (B k) := by
  funext x
  rw [A, show 2 * (k+1) + 1 = (2*k+1)+2 by omega, delayTerm, if_pos (by omega),
    shift_integral, step, ← max_sub_sub_right]
  norm_num [B, Nat.add_assoc]

private lemma B_of_A {k : ℕ} (ha : DelayData 1 (A k)) : DelayData 2 (B k) := by
  have he : Set.EqOn (B k) (step 1 (A k)) (Ici 2) := fun _ hx => B_step k hx
  have hb := ha.next (a := 2) two_pos
  refine ⟨hb.cont.congr he, fun x hx => (he hx).symm ▸ hb.nonneg x hx, ?_⟩
  obtain ⟨r, hr⟩ := hb.vanishes
  exact ⟨max r 2, fun x hx => (he (le_of_max_le_right hx)).trans (hr x (le_of_max_le_left hx))⟩

private lemma A_data (k : ℕ) : DelayData 1 (A k) := by
  induction k with
  | zero =>
    simp_rw [funext A_zero]
    constructor
    · exact (show Continuous (fun x : ℝ => max (3 - x) 0) by fun_prop).continuousOn.div
        continuousOn_id (fun _ hx => (lt_of_lt_of_le one_pos hx).ne')
    · exact fun _ hx => div_nonneg (le_max_right _ _) (one_pos.le.trans hx)
    exact ⟨3, fun x hx => by rw [max_eq_right (by linarith : 3 - x ≤ 0), zero_div]⟩
  | succ k ih =>
    rw [A_step]
    exact (B_of_A ih).next one_pos

private lemma B_data (k : ℕ) : DelayData 2 (B k) := B_of_A (A_data k)

private def M (a : ℝ) (f : ℝ → ℝ) := ∫ x in Ioi a, f x * x
private def J (a : ℝ) (f : ℝ → ℝ) := ∫ x in Ioi a, f x * Q (x + 1)

private lemma Q_shift_cont {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x => Q (x + 1)) (Ici a) :=
  Q_cont.comp (continuous_add_const 1).continuousOn fun _ hx =>
    Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx])

private lemma moments {a b : ℝ} {f g : ℝ → ℝ} (hf : DelayData b f)
    (ha : 0 < a) (hab : a ≤ b + 1) (hg : ∀ x, a ≤ x → g x = step b f x) :
    M a g = M b f + (1 - a) * tail f b ∧ J a g = Q a * tail f b - J b f := by
  constructor
  · have hd (x : ℝ) (hx : a ≤ x) : HasDerivAt (fun t => t) (x / x) x := by
      rw [div_self (ha.trans_le hx).ne']
      exact hasDerivAt_id' x
    have h := transfer (w := fun t => t) hf ha hab continuousOn_id hd
    unfold M
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun x => step b f x * x) (fun x hx => by simp only [hg x (Set.mem_Ioi.mp hx).le]), h]
    simp only [mul_add, mul_one, tail]
    rw [integral_add (hf.weight (w := fun x => x) continuousOn_id) hf.int]
    ring
  have hd (x : ℝ) (hx : a ≤ x) : HasDerivAt (fun t => -Q t) (Q (x + 1) / x) x := by
    simpa only [neg_div, neg_neg] using! (Q_deriv (ha.trans_le hx)).neg
  have h := transfer hf ha hab (Q_shift_cont ha) hd
  unfold J
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun x => step b f x * Q (x + 1)) (fun x hx => by simp only [hg x (Set.mem_Ioi.mp hx).le]), h]
  simp only [mul_neg, integral_neg]
  ring

private lemma B_moments (k : ℕ) :
    M 2 (B k) = M 1 (A k) - tail (A k) 1 ∧
    J 2 (B k) = Q 2 * tail (A k) 1 - J 1 (A k) := by
  have h := moments (A_data k) two_pos (by norm_num) (g := B k) (fun _ => B_step k)
  exact ⟨by linarith [h.1], h.2⟩

private lemma A_moments (k : ℕ) :
    M 1 (A (k+1)) = M 2 (B k) ∧ J 1 (A (k+1)) = tail (B k) 2 - J 2 (B k) := by
  rw [A_step]
  simpa [Q_one] using moments (B_data k) one_pos (by norm_num)
    (g := step 2 (B k)) (fun _ _ => rfl)

private lemma initial_moment (w : ℝ → ℝ) :
    (∫ x in Ioi 1, A 0 x * w x) = ∫ x in (1 : ℝ)..3, (3 - x) * (w x / x) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 1 3)
    measurableSet_Ioi Set.Ioc_subset_Ioi_self, intervalIntegral.integral_of_le (by norm_num)]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [A_zero, max_eq_left (sub_nonneg.mpr hx.2)]
    ring
  intro x hx
  have h : 3 ≤ x := le_of_not_ge fun h => hx.2 ⟨hx.1, h⟩
  simp [A_zero, max_eq_right (sub_nonpos.mpr h)]

private lemma M_initial : M 1 (A 0) = 2 := by
  rw [M, initial_moment (fun x => x)]
  calc
    _ = ∫ x in (1 : ℝ)..3, 3 - x := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)]
      intro x hx
      simp [div_self (show x ≠ 0 by linarith [hx.1])]
    _ = 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
        integral_id, intervalIntegral.integral_const]
      norm_num

private lemma J_initial :
    J 1 (A 0) = 3 + 2 * Q 2 - 2 * exp eulerMascheroniConstant := by
  rw [J, initial_moment (fun x => Q (x + 1))]
  have hs : Set.uIcc (1 : ℝ) 3 ⊆ Ici 1 := by
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)]
    exact Set.Icc_subset_Ici_self
  have hd (x : ℝ) (hx : x ∈ Set.uIcc (1 : ℝ) 3) :
      HasDerivAt (fun t => -Q t) (Q (x + 1) / x) x := by
    simpa only [neg_div, neg_neg] using! (Q_deriv (lt_of_lt_of_le one_pos (hs hx))).neg
  have hi : IntervalIntegrable (fun x => Q (x + 1) / x) volume 1 3 :=
    ((Q_shift_cont one_pos).mono hs |>.div continuousOn_id fun _ hx =>
      (lt_of_lt_of_le one_pos (hs hx)).ne').intervalIntegrable
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t => 3 - t) (u' := fun _ => -1)
    (fun x _ => (hasDerivAt_id' x).const_sub 3) hd intervalIntegrable_const hi]
  have h₁ := Q_identity one_pos
  have h₂ := Q_identity two_pos
  norm_num [Q_one] at h₁ h₂ ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (Q_interval one_pos two_pos)
    (Q_interval two_pos (by norm_num : (0 : ℝ) < 3))]
  linarith

-- Exact remainders after the pair A k, B k. Both are nonnegative,
-- and the second dominates the logarithmic correction from the first.
private def R (k : ℕ) := Q 2 * M 2 (B k) + J 2 (B k)

private lemma remainder_eq (k : ℕ) :
    R k = Q 2 * M 1 (A k) - J 1 (A k) := by
  rw [R, (B_moments k).1, (B_moments k).2]
  ring

private lemma remainder_zero : R 0 = 2 * exp eulerMascheroniConstant - 3 := by
  rw [remainder_eq, M_initial, J_initial]
  ring

private lemma remainder_step (k : ℕ) : R (k+1) = R k - tail (B k) 2 := by
  rw [remainder_eq, (A_moments k).1, (A_moments k).2, R]
  ring

private lemma M_nonneg (k : ℕ) : 0 ≤ M 2 (B k) := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro x hx
  have hx' := (Set.mem_Ioi.mp hx).le
  exact mul_nonneg ((B_data k).nonneg x hx') (two_pos.le.trans hx')

private lemma R_nonneg (k : ℕ) : 0 ≤ R k := by
  apply add_nonneg (mul_nonneg (Q_nonneg _) (M_nonneg _))
  exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg ((B_data k).nonneg x (Set.mem_Ioi.mp hx).le) (Q_nonneg _)

private lemma R_bound (k : ℕ) : R k * log 3 ≤ M 2 (B k) := by
  have hQ : 2 * Q 2 + Q 3 ≤ exp eulerMascheroniConstant := by
    have h := Q_identity two_pos
    norm_num at h
    have hi := intervalIntegral.integral_mono_on (a := 2) (b := 3) (by norm_num)
      (intervalIntegrable_const (c := Q 3)) (Q_interval two_pos (by norm_num))
      (fun x hx => Q_anti (two_pos.trans_le hx.1) (by norm_num : (0 : ℝ) < 3) hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    linarith
  have hj : J 2 (B k) ≤ M 2 (B k) * (Q 3 / 2) := by
    unfold M J
    rw [← integral_mul_const]
    apply setIntegral_mono_on ((B_data k).weight (Q_shift_cont two_pos))
      (((B_data k).weight continuousOn_id).mul_const _) measurableSet_Ioi
    intro x hx
    have hx' : 2 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ((B_data k).nonneg x hx')
    have he : Q (x + 1) ≤ Q 3 := Q_anti (by norm_num : (0 : ℝ) < 3)
      (show 0 < x + 1 by linarith) (by linarith)
    change Q (x + 1) ≤ x * (Q 3 / 2)
    nlinarith [Q_nonneg 3]
  have hr : R k ≤ M 2 (B k) * (exp eulerMascheroniConstant / 2) := by
    unfold R
    nlinarith [mul_le_mul_of_nonneg_left hQ (M_nonneg k)]
  have hl : 0 ≤ log 3 := log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hr hl, mul_le_mul_of_nonneg_left numeric (M_nonneg k)]

private lemma odd_sum (k : ℕ) {s : ℝ} (h₁ : 1 ≤ s) (h₃ : s ≤ 3) :
    s * (∑ i ∈ range (k+1), A i s) = 2 * exp eulerMascheroniConstant - R k - s := by
  have hs : s ≠ 0 := by linarith
  induction k with
  | zero =>
    rw [remainder_zero, sum_range_one, A_zero, max_eq_left (sub_nonneg.mpr h₃),
      mul_div_cancel₀ _ hs]
    ring
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, A_step, step,
      max_eq_right (by linarith : s - 1 ≤ 2), mul_div_cancel₀ _ hs, remainder_step]
    ring

private lemma mass_sum (k : ℕ) :
    (∑ i ∈ range (k+1), tail (A i) 1) = 2 - M 2 (B k) := by
  induction k with
  | zero =>
    rw [sum_range_one, (B_moments 0).1, M_initial]
    ring
  | succ k ih =>
    rw [sum_range_succ, ih, (B_moments (k+1)).1, (A_moments k).1]
    ring

private lemma odd_integral (k : ℕ) {y : ℝ} (h₁ : 1 ≤ y) (h₃ : y ≤ 3) :
    (∑ i ∈ range (k+1), ∫ x in (1 : ℝ)..y, A i x) =
      (2 * exp eulerMascheroniConstant - R k) * log y - (y - 1) := by
  have hsub : Set.uIcc 1 y ⊆ Ici 1 := by
    rw [Set.uIcc_of_le h₁]
    exact Set.Icc_subset_Ici_self
  have hne (x : ℝ) (hx : x ∈ Set.uIcc 1 y) : x ≠ 0 :=
    (lt_of_lt_of_le one_pos (hsub hx)).ne'
  have hint (i : ℕ) (_ : i ∈ range (k+1)) : IntervalIntegrable (A i) volume 1 y :=
    ((A_data i).cont.mono hsub).intervalIntegrable
  rw [← intervalIntegral.integral_finsetSum hint]
  let c := 2 * exp eulerMascheroniConstant - R k
  calc
    _ = ∫ x in (1 : ℝ)..y, c * (1 / x) - 1 := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx₁ : 1 ≤ x := hsub hx
      have hx₃ : x ≤ 3 := ((Set.uIcc_of_le h₁ ▸ hx : x ∈ Set.Icc 1 y).2).trans h₃
      have hx₀ := hne x hx
      dsimp [c]
      field_simp
      linarith [odd_sum k hx₁ hx₃]
    _ = _ := by
      have hc : ContinuousOn (fun x => c * (1 / x)) (Set.uIcc 1 y) :=
        continuousOn_const.mul (continuousOn_const.div continuousOn_id hne)
      rw [intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_one_div (fun h => hne 0 h rfl),
        div_one, intervalIntegral.integral_const, smul_eq_mul, mul_one]

private lemma even_sum (k : ℕ) {s : ℝ} (h₂ : 2 ≤ s) (h₄ : s ≤ 4) :
    s * (∑ i ∈ range (k+1), B i s) = s - M 2 (B k) -
      (2 * exp eulerMascheroniConstant - R k) * log (s - 1) := by
  have hlo : 1 ≤ s - 1 := by linarith
  have he (i : ℕ) : s * B i s =
      tail (A i) 1 - ∫ x in (1 : ℝ)..s - 1, A i x := by
    rw [B_step i h₂, step, max_eq_left hlo, mul_div_cancel₀ _ (by linarith : s ≠ 0)]
    unfold tail
    linarith [intervalIntegral.integral_Ioi_sub_Ioi (A_data i).int hlo]
  rw [mul_sum]
  simp_rw [he]
  rw [sum_sub_distrib, mass_sum, odd_integral k hlo (by linarith)]
  ring

private lemma sum_pairs (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (2*n+1), f i) =
      f 0 + ∑ i ∈ range n, (f (2*i+1) + f (2*i+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) + 1 = 2*n + 1 + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

private lemma extend_pairs (f : ℕ → ℝ) (N : ℕ) (h₀ : f 0 = 0)
    (h₁ : ∀ k, 0 ≤ f (2*k+1)) (h₂ : ∀ k, 0 ≤ f (2*k+2)) :
    (∑ i ∈ range N, f i) ≤ ∑ i ∈ range (N+1), (f (2*i+1) + f (2*i+2)) := by
  rw [← zero_add (∑ i ∈ range (N+1), _), ← h₀, ← sum_pairs]
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  intro i _ _
  rcases show i = 0 ∨ i = 2*(i/2)+1 ∨ i = 2*(i/2-1)+2 by omega with h | h | h
  · rw [h, h₀]
  · exact h.symm ▸ h₁ (i/2)
  · exact h.symm ▸ h₂ (i/2-1)

theorem solution(s : ℝ) (N : ℕ) :
    (1 ≤ s → s ≤ 3 →
      (∑ n ∈ range N, if n % 2 = 1 then delayTerm n s else 0) ≤
        2 * exp eulerMascheroniConstant / s - 1) ∧
    (2 ≤ s → s ≤ 4 →
      (∑ n ∈ range N, if 0 < n ∧ n % 2 = 0 then delayTerm n s else 0) ≤
        1 - 2 * exp eulerMascheroniConstant * log (s - 1) / s) := by
  have ho (k : ℕ) : (2*k+1) % 2 = 1 := by omega
  have he (k : ℕ) : (2*k+2) % 2 = 0 := by omega
  constructor
  · intro h₁ h₃
    have h := extend_pairs (fun n => if n % 2 = 1 then delayTerm n s else 0) N
      (by simp) (fun k => by simpa only [A, ho, if_true] using (A_data k).nonneg s h₁)
      (fun k => by simp [he])
    simp only [ho, he, if_true, zero_ne_one, if_false, add_zero] at h
    apply h.trans
    have hs : 0 < s := by linarith
    rw [le_sub_iff_add_le, le_div_iff₀ hs]
    change ((∑ i ∈ range (N+1), A i s) + 1) * s ≤ _
    linarith [odd_sum N h₁ h₃, R_nonneg N]
  · intro h₂ h₄
    have hp (k : ℕ) : 0 < 2*k+2 := by omega
    have h := extend_pairs (fun n => if 0 < n ∧ n % 2 = 0 then delayTerm n s else 0) N
      (by simp) (fun k => by simp [ho])
      (fun k => by simpa only [B, he, hp, and_self, if_true] using (B_data k).nonneg s h₂)
    simp only [ho, he, hp, one_ne_zero, and_false, and_self, if_false, if_true, zero_add] at h
    apply h.trans
    have hs : 0 < s := by linarith
    have hl := log_le_log (by linarith : 0 < s - 1) (by linarith : s - 1 ≤ 3)
    have hr := (mul_le_mul_of_nonneg_left hl (R_nonneg N)).trans (R_bound N)
    rw [le_sub_comm, div_le_iff₀ hs]
    change _ ≤ (1 - ∑ i ∈ range (N+1), B i s) * s
    linarith [even_sum N h₂ h₄]