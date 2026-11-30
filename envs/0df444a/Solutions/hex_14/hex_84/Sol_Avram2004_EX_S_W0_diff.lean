-- Prove2me | solution 1 for Avram2004.EX.S_W0_diff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:15.837631+00:00
-- url     : https://prove2.me/submissions/d205cd69-3216-42e2-bb14-99cc962adccc

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
import Theorems.hex_24.hex_82.Thm_Avram2004_EX_S_W_diff
import Theorems.hex_df.hex_b8.Thm_Avram2004_EX_S_W_mono

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Avram2004.EX.ANALYTIC

def Good (f : ℝ → ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ (∀ x ≤ 0, f x = 0) ∧ Monotone f

noncomputable def cv (f g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, f (x - y) * g y

lemma Good.meas {f : ℝ → ℝ} (hf : Good f) : Measurable f := hf.2.2.measurable

lemma Good.le {f : ℝ → ℝ} (hf : Good f) {y b : ℝ} (h : y ≤ b) : f y ≤ f b := hf.2.2 h

lemma cv_integrand_meas {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) (x : ℝ) :
    Measurable fun y => f (x - y) * g y :=
  (hf.meas.comp (measurable_const.sub measurable_id)).mul hg.meas

lemma cv_ii {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) (x : ℝ) :
    IntervalIntegrable (fun y => f (x - y) * g y) volume 0 x := by
  refine (intervalIntegrable_const (c := f |x| * g |x|)).mono_fun'
    (cv_integrand_meas hf hg x).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun y hy => ?_)
  have hy' := uIoc_subset_uIcc hy
  show ‖f (x - y) * g y‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.1 _) (hg.1 _))]
  rcases le_total 0 x with h | h
  · rw [uIcc_of_le h] at hy'
    exact mul_le_mul (hf.le (by rw [abs_of_nonneg h]; linarith [hy'.1]))
      (hg.le (by rw [abs_of_nonneg h]; exact hy'.2)) (hg.1 _) (hf.1 _)
  · rw [uIcc_of_ge h] at hy'
    rw [hf.2.1 _ (by linarith [hy'.1])]
    simp only [zero_mul]
    exact mul_nonneg (hf.1 _) (hg.1 _)

lemma cv_nonpos {f g : ℝ → ℝ} (hg : Good g) {x : ℝ} (hx : x ≤ 0) : cv f g x = 0 := by
  unfold cv
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro y hy
    rw [uIcc_of_le hx] at hy
    simp [hg.2.1 y hy.2]

lemma cv_nonneg {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) (x : ℝ) : 0 ≤ cv f g x := by
  rcases le_total x 0 with h | h
  · rw [cv_nonpos hg h]
  · exact intervalIntegral.integral_nonneg h fun y _ => mul_nonneg (hf.1 _) (hg.1 _)

lemma cv_mono {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Monotone (cv f g) := by
  intro x x' hxx
  rcases le_total x 0 with h | h
  · rw [cv_nonpos hg h]; exact cv_nonneg hf hg x'
  unfold cv
  calc ∫ y in (0 : ℝ)..x, f (x - y) * g y ≤ ∫ y in (0 : ℝ)..x, f (x' - y) * g y := by
        refine intervalIntegral.integral_mono_on h (cv_ii hf hg x) ?_ ?_
        · exact (cv_ii hf hg x').mono_set (by
            rw [uIcc_of_le h, uIcc_of_le (h.trans hxx)]; exact Icc_subset_Icc le_rfl hxx)
        · intro y _
          exact mul_le_mul_of_nonneg_right (hf.le (by linarith)) (hg.1 _)
    _ ≤ ∫ y in (0 : ℝ)..x', f (x' - y) * g y := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := x) (c := x')
          ((cv_ii hf hg x').mono_set (by
            rw [uIcc_of_le h, uIcc_of_le (h.trans hxx)]; exact Icc_subset_Icc le_rfl hxx))
          ((cv_ii hf hg x').mono_set (by
            rw [uIcc_of_le hxx, uIcc_of_le (h.trans hxx)]; exact Icc_subset_Icc h le_rfl))]
        have : 0 ≤ ∫ y in x..x', f (x' - y) * g y :=
          intervalIntegral.integral_nonneg hxx fun y _ => mul_nonneg (hf.1 _) (hg.1 _)
        linarith

lemma cv_good {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (cv f g) :=
  ⟨cv_nonneg hf hg, fun _ hx => cv_nonpos hg hx, cv_mono hf hg⟩

lemma cv_comm (f g : ℝ → ℝ) : cv f g = cv g f := by
  funext x
  unfold cv
  have h := intervalIntegral.integral_comp_sub_left (fun y => f y * g (x - y)) x (a := 0) (b := x)
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  rw [h]
  refine intervalIntegral.integral_congr fun y _ => ?_
  ring

lemma cv_eq_long {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) :
    cv f g x = ∫ y in (0 : ℝ)..b, f (x - y) * g y := by
  unfold cv
  have hI : IntervalIntegrable (fun y => f (x - y) * g y) volume 0 b := by
    refine (intervalIntegrable_const (c := f b * g b)).mono_fun'
      (cv_integrand_meas hf hg x).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun y hy => ?_)
    rw [uIoc_of_le (hx.trans hxb)] at hy
    show ‖f (x - y) * g y‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.1 _) (hg.1 _))]
    exact mul_le_mul (hf.le (by linarith [hy.1])) (hg.le hy.2) (hg.1 _) (hf.1 _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := x) (c := b)
    (hI.mono_set (by rw [uIcc_of_le hx, uIcc_of_le (hx.trans hxb)]; exact Icc_subset_Icc le_rfl hxb))
    (hI.mono_set (by rw [uIcc_of_le hxb, uIcc_of_le (hx.trans hxb)]; exact Icc_subset_Icc hx le_rfl))]
  have : ∫ y in x..b, f (x - y) * g y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro y hy
      rw [uIcc_of_le hxb] at hy
      simp [hf.2.1 (x - y) (by linarith [hy.1])]
  rw [this, add_zero]

lemma cv_continuousOn {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) (hfc : ContinuousOn f (Ioi 0)) :
    ContinuousOn (cv f g) (Ioi 0) := by
  intro x0 hx0
  rw [mem_Ioi] at hx0
  set b := x0 + 1
  have heq : (fun x => cv f g x) =ᶠ[𝓝 x0] fun x => ∫ y in (0 : ℝ)..b, f (x - y) * g y := by
    filter_upwards [Ioo_mem_nhds hx0 (show x0 < b by linarith)] with x hx
    exact cv_eq_long hf hg hx.1.le hx.2.le
  refine (ContinuousAt.congr ?_ heq.symm).continuousWithinAt
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => f b * g b)
    (Eventually.of_forall fun x => (cv_integrand_meas hf hg x).aestronglyMeasurable) ?_
    intervalIntegrable_const ?_
  · filter_upwards [Ioo_mem_nhds hx0 (show x0 < b by linarith)] with x hx
    refine Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le (by linarith)] at hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.1 _) (hg.1 _))]
    exact mul_le_mul (hf.le (by linarith [hy.1, hx.2])) (hg.le hy.2) (hg.1 _) (hf.1 _)
  · have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x0 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with y hy _
    refine ContinuousAt.mul ?_ continuousAt_const
    rcases lt_or_gt_of_ne hy with h | h
    · exact ContinuousAt.comp (g := f) (f := fun x => x - y)
        (hfc.continuousAt (Ioi_mem_nhds (by linarith : (0 : ℝ) < x0 - y)))
        (continuousAt_id.sub continuousAt_const)
    · have : (fun x => f (x - y)) =ᶠ[𝓝 x0] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with x hx
        exact hf.2.1 _ (by rw [mem_Iio] at hx; linarith)
      exact (continuousAt_const).congr this.symm

noncomputable def Lp (f : ℝ → ℝ) (θ : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp (-θ * x) * f x)

lemma Lp_eq_Ioi {f : ℝ → ℝ} (hf0 : ∀ x ≤ 0, f x = 0) (θ : ℝ) :
    Lp f θ = ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (-θ * x) * f x) := by
  unfold Lp
  refine (setLIntegral_eq_of_support_subset ?_).symm
  intro x hx
  by_contra h
  rw [mem_Ioi, not_lt] at h
  exact hx (by simp [hf0 x h])

lemma lap_iff {f : ℝ → ℝ} (hfn : ∀ x, 0 ≤ f x) (hf0 : ∀ x ≤ 0, f x = 0) (hfm : Measurable f)
    {θ r : ℝ} (hr : 0 ≤ r) :
    (IntegrableOn (fun x => Real.exp (-θ * x) * f x) (Ioi 0) ∧
      ∫ x in Ioi 0, Real.exp (-θ * x) * f x = r) ↔ Lp f θ = ENNReal.ofReal r := by
  have hm : Measurable fun x => Real.exp (-θ * x) * f x :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hfm
  have hnn : ∀ x, 0 ≤ Real.exp (-θ * x) * f x := fun x => mul_nonneg (Real.exp_pos _).le (hfn x)
  rw [Lp_eq_Ioi hf0]
  constructor
  · rintro ⟨hi, he⟩
    rw [← he, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)]
  · intro h
    have hi : IntegrableOn (fun x => Real.exp (-θ * x) * f x) (Ioi 0) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have : ∀ x, ‖Real.exp (-θ * x) * f x‖ₑ = ENNReal.ofReal (Real.exp (-θ * x) * f x) :=
        fun x => Real.enorm_eq_ofReal (hnn x)
      simp_rw [this, h]
      exact ENNReal.ofReal_lt_top
    refine ⟨hi, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm.aestronglyMeasurable, h,
      ENNReal.toReal_ofReal hr]

lemma ofReal_cv {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) (θ x : ℝ) :
    ENNReal.ofReal (Real.exp (-θ * x) * cv f g x) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-θ * (x - y)) * f (x - y)) *
        ENNReal.ofReal (Real.exp (-θ * y) * g y) := by
  have hz : ∀ y, y ∉ Ioc 0 x → ENNReal.ofReal (Real.exp (-θ * (x - y)) * f (x - y)) *
        ENNReal.ofReal (Real.exp (-θ * y) * g y) = 0 := by
    intro y hy
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with hy | hy
    · simp [hg.2.1 y hy]
    · simp [hf.2.1 (x - y) (by linarith)]
  rcases le_or_gt x 0 with hx | hx
  · rw [cv_nonpos hg hx, mul_zero, ENNReal.ofReal_zero]
    symm
    refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.symm.symm
    · exact Eventually.of_forall fun y => hz y (fun h => by linarith [h.1, h.2])
  rw [← setLIntegral_eq_of_support_subset (s := Ioc 0 x) (fun y hy => by
    by_contra h; exact hy (hz y h))]
  unfold cv
  rw [intervalIntegral.integral_of_le hx.le, ← integral_const_mul]
  have hi : IntegrableOn (fun y => f (x - y) * g y) (Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1 (cv_ii hf hg x)
  have hnn : ∀ y, 0 ≤ Real.exp (-θ * x) * (f (x - y) * g y) := fun y =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (hf.1 _) (hg.1 _))
  rw [ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (Eventually.of_forall hnn)]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hf.1 _))]
  congr 1
  have : -θ * x = -θ * (x - y) + -θ * y := by ring
  rw [this, Real.exp_add]
  ring

lemma Lp_cv {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) (θ : ℝ) :
    Lp (cv f g) θ = Lp f θ * Lp g θ := by
  set F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-θ * z) * f z)
  set G : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-θ * z) * g z)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hf.meas)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hg.meas)
  unfold Lp
  simp_rw [ofReal_cv hf hg θ]
  change ∫⁻ x, ∫⁻ y, F (x - y) * G y = (∫⁻ x, F x) * ∫⁻ x, G x
  have hmeas : AEMeasurable (Function.uncurry fun x y => F (x - y) * G y)
      ((volume : Measure ℝ).prod volume) :=
    ((hF.comp (measurable_fst.sub measurable_snd)).mul (hG.comp measurable_snd)).aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  have : ∀ y, ∫⁻ x, F (x - y) * G y = (∫⁻ x, F x) * G y := fun y => by
    rw [lintegral_mul_const (G y) (show Measurable fun x => F (x - y) from
        hF.comp (measurable_id.sub measurable_const)),
      lintegral_sub_right_eq_self (fun x => F x) y]
  simp_rw [this]
  rw [lintegral_const_mul _ hG]

lemma cv_bound {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) {x A M : ℝ} (n : ℕ)
    (hfb : ∀ z ∈ Icc 0 x, f z ≤ A * z ^ n / n.factorial) (hgb : ∀ z ∈ Icc 0 x, g z ≤ M)
 : ∀ z ∈ Icc 0 x, cv f g z ≤ A * M * z ^ (n + 1) / (n + 1).factorial := by
  intro z hz
  unfold cv
  calc ∫ y in (0 : ℝ)..z, f (z - y) * g y
      ≤ ∫ y in (0 : ℝ)..z, A * M / n.factorial * (z - y) ^ n := by
        refine intervalIntegral.integral_mono_on hz.1 (cv_ii hf hg z) ?_ ?_
        · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
        · intro y hy
          have h1 := hfb (z - y) ⟨by linarith [hy.2], by linarith [hy.1, hz.2]⟩
          have h2 := hgb y ⟨hy.1, hy.2.trans hz.2⟩
          calc f (z - y) * g y ≤ (A * (z - y) ^ n / n.factorial) * M :=
                mul_le_mul h1 h2 (hg.1 _) ((hf.1 _).trans h1)
            _ = A * M / n.factorial * (z - y) ^ n := by ring
    _ = A * M * z ^ (n + 1) / (n + 1).factorial := by
        rw [intervalIntegral.integral_const_mul]
        have h := intervalIntegral.integral_comp_sub_left (fun y => y ^ n) z (a := 0) (b := z)
        simp only [sub_self, sub_zero] at h
        rw [h, integral_pow]
        simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
          zero_pow, sub_zero]
        rw [Nat.factorial_succ]
        push_cast
        field_simp

lemma cv_add {f h g : ℝ → ℝ} (hf : Good f) (hh : Good h) (hg : Good g) (a x : ℝ) :
    cv (fun z => f z + a * h z) g x = cv f g x + a * cv h g x := by
  unfold cv
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (cv_ii hf hg x)
    ((cv_ii hh hg x).const_mul a)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only
  ring

lemma cv_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f G g0 : ℝ → ℝ}
    {g : ι → ℝ → ℝ} (hf : Good f) (hG : Good G) (hg : ∀ i, Good (g i))
    (hle : ∀ i y, g i y ≤ G y) (hlim : ∀ y, Tendsto (fun i => g i y) l (𝓝 (g0 y))) (x : ℝ) :
    Tendsto (fun i => cv f (g i) x) l (𝓝 (cv f g0 x)) := by
  unfold cv
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun y => f (x - y) * G y)
    (Eventually.of_forall fun i => (cv_integrand_meas hf (hg i) x).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun y _ => ?_) (cv_ii hf hG x)
    (Eventually.of_forall fun y _ => (hlim y).const_mul _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.1 _) ((hg i).1 _))]
  exact mul_le_mul_of_nonneg_left (hle i y) (hf.1 _)

noncomputable def CP (W : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => W
  | k + 1 => cv (CP W k) W

lemma CP_good {W : ℝ → ℝ} (hW : Good W) (k : ℕ) : Good (CP W k) := by
  induction k with
  | zero => exact hW
  | succ k ih => exact cv_good ih hW

lemma neumann {Wc Wu : ℝ → ℝ} (hc : Good Wc) (hu : Good Wu) (p : ℝ)
    (hres : ∀ z, Wu z = Wc z + p * cv Wu Wc z) (x : ℝ) :
    HasSum (fun k => p ^ k * CP Wc k x) (Wu x) := by
  rcases le_or_gt x 0 with hx | hx
  · have : (fun k => p ^ k * CP Wc k x) = fun _ => 0 := funext fun k => by
      rw [(CP_good hc k).2.1 x hx, mul_zero]
    rw [this, hu.2.1 x hx]; exact hasSum_zero
  set R : ℕ → ℝ → ℝ := fun N => (fun f => cv f Wc)^[N] Wu with hRdef
  have hRs : ∀ N, R (N + 1) = cv (R N) Wc := fun N => by
    simp only [hRdef]; rw [Function.iterate_succ_apply']
  have hRg : ∀ N, Good (R N) := by
    intro N; induction N with
    | zero => exact hu
    | succ N ih => rw [hRs]; exact cv_good ih hc
  have h2 : ∀ N z, R N z = CP Wc N z + p * R (N + 1) z := by
    intro N; induction N with
    | zero => intro z; rw [hRs]; exact hres z
    | succ N ih =>
      intro z
      have hfun : R N = fun z => CP Wc N z + p * R (N + 1) z := funext ih
      rw [hRs N, hfun, cv_add (CP_good hc N) (hRg (N + 1)) hc, ← hRs (N + 1)]
      rfl
  have h3 : ∀ N, Wu x = ∑ k ∈ Finset.range N, p ^ k * CP Wc k x + p ^ N * R N x := by
    intro N; induction N with
    | zero => simp [hRdef]
    | succ N ih =>
      rw [ih, h2 N x, Finset.sum_range_succ, pow_succ]; ring
  set M := Wc x
  have hM : 0 ≤ M := hc.1 x
  have hCb : ∀ k, ∀ z ∈ Icc 0 x, CP Wc k z ≤ M * M ^ k * z ^ k / k.factorial := by
    intro k; induction k with
    | zero => intro z hz; simp only [CP, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one]; exact hc.le hz.2
    | succ k ih =>
      intro z hz
      have := cv_bound (CP_good hc k) hc k ih (fun z hz => hc.le hz.2) z hz
      calc CP Wc (k + 1) z ≤ M * M ^ k * M * z ^ (k + 1) / (k + 1).factorial := this
        _ = M * M ^ (k + 1) * z ^ (k + 1) / (k + 1).factorial := by rw [pow_succ]; ring
  have hRb : ∀ N, ∀ z ∈ Icc 0 x, R N z ≤ Wu x * M ^ N * z ^ N / N.factorial := by
    intro N; induction N with
    | zero => intro z hz; simp only [hRdef, Function.iterate_zero, id, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]; exact hu.le hz.2
    | succ N ih =>
      intro z hz
      rw [hRs]
      have := cv_bound (hRg N) hc N ih (fun z hz => hc.le hz.2) z hz
      calc cv (R N) Wc z ≤ Wu x * M ^ N * M * z ^ (N + 1) / (N + 1).factorial := this
        _ = Wu x * M ^ (N + 1) * z ^ (N + 1) / (N + 1).factorial := by rw [pow_succ]; ring
  have hx' : x ∈ Icc 0 x := ⟨hx.le, le_rfl⟩
  have hsum0 := Real.summable_pow_div_factorial (|p| * M * x)
  have hnorm : ∀ k, ‖p ^ k * CP Wc k x‖ ≤ M * ((|p| * M * x) ^ k / k.factorial) := by
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ((CP_good hc k).1 x)]
    calc |p| ^ k * CP Wc k x ≤ |p| ^ k * (M * M ^ k * x ^ k / k.factorial) :=
          mul_le_mul_of_nonneg_left (hCb k x hx') (pow_nonneg (abs_nonneg _) _)
      _ = M * ((|p| * M * x) ^ k / k.factorial) := by rw [mul_pow, mul_pow]; ring
  have hS : Summable fun k => ‖p ^ k * CP Wc k x‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm (hsum0.mul_left M)
  refine (hasSum_iff_tendsto_nat_of_summable_norm hS).2 ?_
  have hrem : Tendsto (fun N => p ^ N * R N x) atTop (𝓝 0) := by
    have ht := (hsum0.tendsto_atTop_zero).const_mul (Wu x)
    rw [mul_zero] at ht
    refine squeeze_zero_norm (fun N => ?_) ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ((hRg N).1 x)]
    calc |p| ^ N * R N x ≤ |p| ^ N * (Wu x * M ^ N * x ^ N / N.factorial) :=
          mul_le_mul_of_nonneg_left (hRb N x hx') (pow_nonneg (abs_nonneg _) _)
      _ = Wu x * ((|p| * M * x) ^ N / N.factorial) := by rw [mul_pow, mul_pow]; ring
  have : (fun N => ∑ k ∈ Finset.range N, p ^ k * CP Wc k x) = fun N => Wu x - p ^ N * R N x :=
    funext fun N => by rw [h3 N]; ring
  rw [this]
  simpa using (tendsto_const_nhds (x := Wu x)).sub hrem

section Diff

variable {f g : ℝ → ℝ} (hf : Good f) (hg : Good g)

include hg in
lemma prim_lip {B z z' : ℝ} (hz : z ≤ B) (hz' : z' ≤ B) :
    |(∫ y in (0 : ℝ)..z, g y) - ∫ y in (0 : ℝ)..z', g y| ≤ g B * |z - z'| := by
  have hii : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.2.2.intervalIntegrable
  rw [intervalIntegral.integral_interval_sub_left (hii 0 z) (hii 0 z')]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := z') (b := z) (C := g B)
    (f := g) (fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg.1 y)]
      exact hg.le ((uIoc_subset_uIcc hy).2.trans (max_le hz' hz)))
  rw [Real.norm_eq_abs] at this
  exact this

include hg in
lemma prim_zero {z : ℝ} (hz : z ≤ 0) : ∫ y in (0 : ℝ)..z, g y = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun y hy => by
    rw [uIcc_of_ge hz] at hy; exact hg.2.1 y hy.2)]
  simp

include hg in
lemma prim_deriv (hgc : ContinuousOn g (Ioi 0)) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun z => ∫ y in (0 : ℝ)..z, g y) (g z) z := by
  rcases lt_or_gt_of_ne hz with hz | hz
  · have heq : (fun z => ∫ y in (0 : ℝ)..z, g y) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hz] with w hw
      exact prim_zero hg (le_of_lt hw)
    rw [hg.2.1 z hz.le]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq heq
  · exact intervalIntegral.integral_hasDerivAt_right hg.2.2.intervalIntegrable
      hg.meas.stronglyMeasurable.stronglyMeasurableAtFilter (hgc.continuousAt (Ioi_mem_nhds hz))

include hf hg in
lemma cv_diff (hfc : ContinuousOn f (Ioi 0)) (hgc : ContinuousOn g (Ioi 0)) {x0 : ℝ}
    (hx0 : 0 < x0) : DifferentiableAt ℝ (cv f g) x0 := by
  set B := x0 + 1 with hB
  set F := hf.2.2.stieltjesFunction
  set μ' : Measure ℝ := F.measure.restrict (Ioc 0 B)
  have : IsFiniteMeasure μ' := isFiniteMeasure_restrict.2 (by
    rw [F.measure_Ioc]; exact ENNReal.ofReal_ne_top)
  set a := F 0
  set H : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, g y with hH
  have hHc : Continuous H := intervalIntegral.continuous_primitive
    (fun _ _ => hg.2.2.intervalIntegrable) 0
  have hFf : ∀ z, 0 < z → F z = f z := fun z hz =>
    (hf.2.2.stieltjesFunction_eq z).trans (rightLim_eq_of_tendsto
      ((hfc.continuousAt (Ioi_mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds))
  have hμI : ∀ z, 0 ≤ z → z ≤ B → μ' (Iic z) = ENNReal.ofReal (F z - F 0) := by
    intro z hz hzB
    rw [Measure.restrict_apply measurableSet_Iic,
      show Iic z ∩ Ioc 0 B = Ioc 0 z from by
        ext w; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hzB⟩,
      F.measure_Ioc]

  have hrep : ∀ x, 0 < x → x ≤ B → cv f g x = a * H x + ∫ r, H (x - r) ∂μ' := by
    intro x hx hxB
    have hgi : IntegrableOn g (Ioc 0 x) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1 hg.2.2.intervalIntegrable
    set k : ℝ → ℝ := fun y => (μ' (Iic (x - y))).toReal
    have hkm : Measurable k := by
      refine Antitone.measurable fun y y' hyy => ?_
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 (by linarith)))
    have hk_le : ∀ y, k y ≤ (μ' univ).toReal := fun y =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
    have hk0 : ∀ y, 0 ≤ k y := fun y => ENNReal.toReal_nonneg
    have step1 : cv f g x = ∫ y in Ioc 0 x, (a * g y + k y * g y) := by
      unfold cv
      rw [intervalIntegral.integral_of_le hx.le]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with y hyx hy
      have hlt : 0 < x - y := by
        rcases hy.2.lt_or_eq with h | h
        · linarith
        · exact absurd h hyx
      have : k y = F (x - y) - F 0 := by
        simp only [k]
        rw [hμI (x - y) hlt.le (by linarith [hy.1]), ENNReal.toReal_ofReal
          (sub_nonneg.2 (F.mono hlt.le))]
      rw [this, ← hFf _ hlt]
      ring
    have hki : IntegrableOn (fun y => k y * g y) (Ioc 0 x) := by
      refine (hgi.const_mul (μ' univ).toReal).mono' (hkm.mul hg.meas).aestronglyMeasurable ?_
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 y) (hg.1 y))]
      exact mul_le_mul_of_nonneg_right (hk_le y) (hg.1 y)
    rw [step1, integral_add (hgi.const_mul a) hki, integral_const_mul,
      ← intervalIntegral.integral_of_le hx.le]
    congr 1

    set Φ : ℝ → ℝ → ℝ := fun y r => if r ≤ x - y then g y else 0 with hΦ
    have hΦm : Measurable (Function.uncurry Φ) := by
      refine Measurable.ite (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
        (hg.meas.comp measurable_fst) measurable_const
    have hin1 : ∀ y, ∫ r, Φ y r ∂μ' = k y * g y := by
      intro y
      have : (fun r => Φ y r) = (Iic (x - y)).indicator (fun _ => g y) := by
        funext r; simp [hΦ, Set.indicator_apply]
      rw [this, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, measureReal_def]
    have hin2 : ∀ r ∈ Ioc 0 B, ∫ y in Ioc 0 x, Φ y r = H (x - r) := by
      intro r hr
      have : (fun y => Φ y r) = (Iic (x - r)).indicator g := by
        funext y; simp only [hΦ, Set.indicator_apply, mem_Iic]
        congr 1; apply propext; constructor <;> intro h <;> linarith
      rw [this, setIntegral_indicator measurableSet_Iic,
        show Ioc 0 x ∩ Iic (x - r) = Ioc 0 (x - r) from by
          ext w; simp only [mem_inter_iff, mem_Ioc, mem_Iic]; constructor
          · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith [hr.1]⟩, h3⟩]
      rcases le_or_gt 0 (x - r) with h | h
      · rw [hH]; simp only; rw [intervalIntegral.integral_of_le h]
      · rw [Ioc_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure]
        exact (prim_zero hg h.le).symm
    have hint : Integrable (Function.uncurry Φ) ((volume.restrict (Ioc 0 x)).prod μ') := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) x)) :=
        isFiniteMeasure_restrict.2 (by simp)
      refine Integrable.of_bound hΦm.aestronglyMeasurable (g x) ?_
      have hmem : ∀ᵐ p ∂((volume.restrict (Ioc 0 x)).prod μ'), p.1 ∈ Ioc 0 x :=
        (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod MeasurableSet.univ) |>.2
          ?_) |>.mono fun p hp => hp.1
      · filter_upwards [hmem] with p hp
        simp only [Function.uncurry, hΦ]
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (hg.1 _)]; exact hg.le hp.2
        · simp [(hg.1 x)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact Eventually.of_forall fun r => ⟨hy, mem_univ _⟩
    simp_rw [← hin1]
    rw [integral_integral_swap hint]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hin2 r hr

  have hHlip : ∀ z z', z ≤ B → z' ≤ B → dist (H z) (H z') ≤ g B * dist z z' := by
    intro z z' hz hz'
    rw [Real.dist_eq, Real.dist_eq]; exact prim_lip hg hz hz'
  have hatom : μ' {x0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton x0)]
    refine measure_mono_null inter_subset_left ?_
    rw [F.measure_singleton]
    have hFc : ContinuousAt F x0 := by
      have heq : (F : ℝ → ℝ) =ᶠ[𝓝 x0] f := by
        filter_upwards [Ioi_mem_nhds hx0] with z hz; exact hFf z hz
      exact ((hfc.continuousAt (Ioi_mem_nhds hx0)).congr heq.symm)
    rw [leftLim_eq_of_tendsto
      (hFc.tendsto.mono_left nhdsWithin_le_nhds), sub_self, ENNReal.ofReal_zero]
  have hD : HasDerivAt (fun x => ∫ r, H (x - r) ∂μ') (∫ r, g (x0 - r) ∂μ') x0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => g B)
      (F := fun x r => H (x - r)) (F' := fun r => g (x0 - r)) (s := Ioo 0 B)
      (Ioo_mem_nhds hx0 (by linarith))
      (Eventually.of_forall fun x => (hHc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      ?_ (hg.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
      (integrable_const _) ?_).2
    · refine Integrable.of_bound (hHc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (g B * B) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have := hHlip (x0 - r) 0 (by linarith [hr.1]) (by linarith)
      rw [Real.dist_eq, Real.dist_eq, show H 0 = 0 from prim_zero hg le_rfl, sub_zero,
        sub_zero] at this
      rw [Real.norm_eq_abs]
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (hg.1 B))
      rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_
      rw [Real.coe_nnabs, abs_of_nonneg (hg.1 B)]
      have := hHlip (x - r) (x' - r) (by linarith [hx.2, hr.1]) (by linarith [hx'.2, hr.1])
      rw [Real.dist_eq (x - r), show x - r - (x' - r) = x - x' by ring, ← Real.dist_eq] at this
      exact this
    · have hne : ∀ᵐ r ∂μ', r ≠ x0 := by
        rw [ae_iff]; simpa using hatom
      filter_upwards [hne] with r hr
      exact (prim_deriv hg hgc (sub_ne_zero.2 (Ne.symm hr))).comp_sub_const x0 r
  have hall : HasDerivAt (fun x => a * H x + ∫ r, H (x - r) ∂μ')
      (a * g x0 + ∫ r, g (x0 - r) ∂μ') x0 :=
    ((prim_deriv hg hgc hx0.ne').const_mul a).add hD
  refine (hall.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [Ioo_mem_nhds hx0 (show x0 < B by linarith)] with x hx
  exact hrep x hx.1 hx.2.le

end Diff

open Avram2004.Markov92562e40 Avram2004.EX ProbabilityTheory
open scoped NNReal

lemma seq_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => a / (n + 2)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have := Tendsto.div_atTop (tendsto_const_nhds (x := a))
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    exact this
  · exact div_pos ha (by positivity)

lemma seq_le {a : ℝ} (ha : 0 < a) (n : ℕ) : a / (n + 2) ≤ a / 2 :=
  div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])

section Levy

variable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)

include hX

lemma isSF_pos {q : ℝ} (hq : 0 < q) : Shared.IsScaleFun (Shared.psi P X) q (WW P X q) := by
  have h := isScaleFun_Wq' 𝓕 P X hX hq
  rw [tilt_zero] at h
  rw [show WW P X q = Wq P X q from W_eq_Wq 𝓕 P X hX hq]
  exact h

lemma good_pos {q : ℝ} (hq : 0 < q) : Good (WW P X q) :=
  ⟨(isSF_pos 𝓕 P X hX hq).1, (isSF_pos 𝓕 P X hX hq).2.1, S_W_mono 𝓕 P X hX hq⟩

lemma Phi_pos {q : ℝ} (hq : 0 < q) :
    0 ≤ Shared.Phi (Shared.psi P X) q ∧ Shared.psi P X (Shared.Phi (Shared.psi P X) q) = q ∧
      ∀ θ > Shared.Phi (Shared.psi P X) q, q < Shared.psi P X θ := by
  rw [Phi_eq_kap 𝓕 P X hX hq]
  exact ⟨(kap_pos 𝓕 P X hX hq).le, psi_kap 𝓕 P X hX hq,
    fun θ hθ => psi_gt_of_kap_lt 𝓕 P X hX hq hθ⟩

omit hX in
lemma Lp_add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) {a : ℝ} (ha : 0 ≤ a) (θ : ℝ) :
    Lp (fun x => f x + a * g x) θ = Lp f θ + ENNReal.ofReal a * Lp g θ := by
  unfold Lp
  have hm : ∀ h : ℝ → ℝ, Measurable h → Measurable fun x => ENNReal.ofReal (Real.exp (-θ * x) * h x) :=
    fun h hh => ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hh)
  rw [← lintegral_const_mul _ (hm g hg.meas), ← lintegral_add_left (hm f hf.meas)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (hf.1 x))
    (mul_nonneg ha (mul_nonneg (Real.exp_pos _).le (hg.1 x)))]
  congr 1
  ring

lemma resolvent_pos_le {q c : ℝ} (hc : 0 < c) (hcq : c ≤ q) (x : ℝ) :
    WW P X q x - WW P X c x = (q - c) * cv (WW P X q) (WW P X c) x := by
  have hq : 0 < q := hc.trans_le hcq
  have hSq := isSF_pos 𝓕 P X hX hq
  have hSc := isSF_pos 𝓕 P X hX hc
  have hGq := good_pos 𝓕 P X hX hq
  have hGc := good_pos 𝓕 P X hX hc
  have hcv := cv_good hGq hGc
  set V : ℝ → ℝ := fun x => WW P X c x + (q - c) * cv (WW P X q) (WW P X c) x with hVdef
  have hPq := Phi_pos 𝓕 P X hX hq
  have hPc := Phi_pos 𝓕 P X hX hc
  have hPhi : Shared.Phi (Shared.psi P X) c ≤ Shared.Phi (Shared.psi P X) q := by
    by_contra h
    push Not at h
    have := hPq.2.2 _ h
    rw [hPc.2.1] at this
    linarith
  have hV : Shared.IsScaleFun (Shared.psi P X) q V := by
    refine ⟨fun x => add_nonneg (hGc.1 x) (mul_nonneg (by linarith) (hcv.1 x)),
      fun x hx => by simp [hVdef, hGc.2.1 x hx, hcv.2.1 x hx], ?_, fun θ hθ => ?_⟩
    · exact hSc.2.2.1.add (continuousOn_const.mul (cv_continuousOn hGq hGc hSq.2.2.1))
    · have hθc : θ > Shared.Phi (Shared.psi P X) c := lt_of_le_of_lt hPhi hθ
      have hψq := hPq.2.2 θ hθ
      have hLq := (lap_iff hGq.1 hGq.2.1 hGq.meas (inv_nonneg.2 (by linarith : (0:ℝ) ≤ Shared.psi P X θ - q))).1 (hSq.2.2.2 θ hθ)
      have hLc := (lap_iff hGc.1 hGc.2.1 hGc.meas (inv_nonneg.2 (by linarith : (0:ℝ) ≤ Shared.psi P X θ - c))).1 (hSc.2.2.2 θ hθc)
      have hVg : Good V := by
        refine ⟨fun x => add_nonneg (hGc.1 x) (mul_nonneg (by linarith) (hcv.1 x)),
          fun x hx => by simp [hVdef, hGc.2.1 x hx, hcv.2.1 x hx], ?_⟩
        intro a b hab
        exact add_le_add (hGc.2.2 hab) (mul_le_mul_of_nonneg_left (hcv.2.2 hab) (by linarith))
      refine (lap_iff hVg.1 hVg.2.1 hVg.meas (inv_nonneg.2 (by linarith : (0:ℝ) ≤ Shared.psi P X θ - q))).2 ?_
      have ha1 : 0 ≤ (Shared.psi P X θ - q)⁻¹ := inv_nonneg.2 (by linarith)
      have ha2 : 0 ≤ (Shared.psi P X θ - c)⁻¹ := inv_nonneg.2 (by linarith)
      have hqc : 0 ≤ q - c := by linarith
      rw [hVdef, Lp_add hGc hcv hqc, Lp_cv hGq hGc, hLq, hLc, ← ENNReal.ofReal_mul ha1,
        ← ENNReal.ofReal_mul hqc, ← ENNReal.ofReal_add ha2 (mul_nonneg hqc (mul_nonneg ha1 ha2))]
      congr 1
      have h1 : Shared.psi P X θ - q ≠ 0 := by linarith
      have h2 : Shared.psi P X θ - c ≠ 0 := by linarith
      field_simp
      ring
  have := congrFun (isScaleFun_unique hV hSq) x
  rw [hVdef] at this
  simp only at this
  linarith

lemma resolvent_pos {q c : ℝ} (hq : 0 < q) (hc : 0 < c) (x : ℝ) :
    WW P X q x - WW P X c x = (q - c) * cv (WW P X q) (WW P X c) x := by
  rcases le_total c q with h | h
  · exact resolvent_pos_le 𝓕 P X hX hc h x
  · have := resolvent_pos_le 𝓕 P X hX hq h x
    rw [cv_comm] at this
    linarith

lemma WW_mono_q {q c : ℝ} (hc : 0 < c) (hcq : c ≤ q) (x : ℝ) : WW P X c x ≤ WW P X q x := by
  have := resolvent_pos_le 𝓕 P X hX hc hcq x
  have h2 := cv_nonneg (good_pos 𝓕 P X hX (hc.trans_le hcq)) (good_pos 𝓕 P X hX hc) x
  nlinarith

omit hX in
lemma psi_zero' : Shared.psi P X 0 = 0 := by
  simp [Shared.psi]

lemma Phi_zero :
    0 ≤ Shared.Phi (Shared.psi P X) 0 ∧ Shared.psi P X (Shared.Phi (Shared.psi P X) 0) = 0 ∧
      ∀ θ > Shared.Phi (Shared.psi P X) 0, 0 < Shared.psi P X θ := by
  set S := {θ : ℝ | 0 ≤ θ ∧ Shared.psi P X θ = 0} with hS
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, psi_zero' P X⟩
  have hk1 := kap_pos 𝓕 P X hX one_pos
  have hbdd : BddAbove S := ⟨kap P X 1, fun θ hθ =>
    ((psi_lt_iff 𝓕 P X hX one_pos hθ.1).1 (by rw [hθ.2]; norm_num)).le⟩
  have hPhi : Shared.Phi (Shared.psi P X) 0 = sSup S := rfl
  have hnn : 0 ≤ sSup S := le_csSup hbdd h0
  have hcont := (psi_analytic 𝓕 P X hX).continuousOn
  refine ⟨hPhi ▸ hnn, ?_, ?_⟩
  · rw [hPhi]
    rcases hnn.lt_or_eq with hpos | hzero
    · obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup ⟨0, h0⟩ hbdd
      have ht := ((hcont.continuousAt (Ioi_mem_nhds hpos)).tendsto).comp hu
      have hc : (Shared.psi P X ∘ u) = fun _ => 0 := funext fun n => (huS n).2
      rw [hc] at ht
      exact (tendsto_nhds_unique ht tendsto_const_nhds)
    · rw [← hzero]; exact psi_zero' P X
  · intro θ hθ
    rw [hPhi] at hθ
    have hθ0 : 0 < θ := lt_of_le_of_lt hnn hθ
    by_contra hneg
    push Not at hneg
    have hθk : θ < kap P X 1 := (psi_lt_iff 𝓕 P X hX one_pos hθ0.le).1 (by linarith)
    have hIVT := intermediate_value_Icc hθk.le (hcont.mono fun z hz => lt_of_lt_of_le hθ0 hz.1)
    rw [psi_kap 𝓕 P X hX one_pos] at hIVT
    obtain ⟨θ', hθ', hψ⟩ := hIVT ⟨hneg, zero_le_one⟩
    have : θ' ≤ sSup S := le_csSup hbdd ⟨hθ0.le.trans hθ'.1, hψ⟩
    linarith [hθ'.1]

noncomputable def W0f (x : ℝ) : ℝ := sInf ((fun q => WW P X q x) '' Ioi 0)

lemma W0f_bdd (x : ℝ) : BddBelow ((fun q => WW P X q x) '' Ioi 0) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact (good_pos 𝓕 P X hX hq).1 x⟩

lemma W0f_le {q : ℝ} (hq : 0 < q) (x : ℝ) : W0f P X x ≤ WW P X q x :=
  csInf_le (W0f_bdd 𝓕 P X hX x) ⟨q, hq, rfl⟩

lemma W0f_tendsto (x : ℝ) : Tendsto (fun q => WW P X q x) (𝓝[>] 0) (𝓝 (W0f P X x)) :=
  MonotoneOn.tendsto_nhdsGT (fun _ hc _ _ hcq => WW_mono_q 𝓕 P X hX hc hcq x) (W0f_bdd 𝓕 P X hX x)

lemma W0f_good : Good (W0f P X) := by
  refine ⟨fun x => le_csInf ⟨_, ⟨1, (mem_Ioi.2 (one_pos : (0:ℝ) < 1)), rfl⟩⟩ ?_, fun x hx => ?_, fun x x' hxx => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact (good_pos 𝓕 P X hX hq).1 x
  · refine le_antisymm ?_ (le_csInf ⟨_, ⟨1, (mem_Ioi.2 (one_pos : (0:ℝ) < 1)), rfl⟩⟩ ?_)
    · exact (W0f_le 𝓕 P X hX one_pos x).trans ((good_pos 𝓕 P X hX one_pos).2.1 x hx).le
    · rintro _ ⟨q, hq, rfl⟩; exact ((good_pos 𝓕 P X hX hq).2.1 x hx).ge
  · refine le_csInf ⟨_, ⟨1, (mem_Ioi.2 (one_pos : (0:ℝ) < 1)), rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (W0f_le 𝓕 P X hX hq x).trans ((good_pos 𝓕 P X hX hq).2.2 hxx)

lemma resolvent_W0f {q : ℝ} (hq : 0 < q) (x : ℝ) :
    WW P X q x - W0f P X x = q * cv (WW P X q) (W0f P X) x := by
  set c : ℕ → ℝ := fun n => q / (n + 2)
  have hc : ∀ n, 0 < c n := fun n => div_pos hq (by positivity)
  have hcq : ∀ n, c n ≤ q := fun n => (seq_le hq n).trans (by linarith)
  have hlim := seq_tendsto hq
  have hL : Tendsto (fun n => WW P X q x - WW P X (c n) x) atTop (𝓝 (WW P X q x - W0f P X x)) :=
    tendsto_const_nhds.sub ((W0f_tendsto 𝓕 P X hX x).comp hlim)
  have hR : Tendsto (fun n => (q - c n) * cv (WW P X q) (WW P X (c n)) x) atTop
      (𝓝 (q * cv (WW P X q) (W0f P X) x)) := by
    have hc0 : Tendsto c atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hlim
    have := (tendsto_const_nhds (x := q)).sub hc0
    rw [sub_zero] at this
    refine this.mul (cv_tendsto (good_pos 𝓕 P X hX hq) (good_pos 𝓕 P X hX hq)
      (fun n => good_pos 𝓕 P X hX (hc n)) (fun n y => WW_mono_q 𝓕 P X hX (hc n) (hcq n) y)
      (fun y => (W0f_tendsto 𝓕 P X hX y).comp hlim) x)
  have heq : (fun n => WW P X q x - WW P X (c n) x) =
      fun n => (q - c n) * cv (WW P X q) (WW P X (c n)) x :=
    funext fun n => resolvent_pos_le 𝓕 P X hX (hc n) (hcq n) x
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

lemma W0f_cont : ContinuousOn (W0f P X) (Ioi 0) := by
  have h : W0f P X = fun x => WW P X 1 x - 1 * cv (WW P X 1) (W0f P X) x := by
    funext x; have := resolvent_W0f 𝓕 P X hX one_pos x; linarith
  rw [h]
  exact (isSF_pos 𝓕 P X hX one_pos).2.2.1.sub (continuousOn_const.mul
    (cv_continuousOn (good_pos 𝓕 P X hX one_pos) (W0f_good 𝓕 P X hX)
      (isSF_pos 𝓕 P X hX one_pos).2.2.1))

lemma isSF_W0f : Shared.IsScaleFun (Shared.psi P X) 0 (W0f P X) := by
  have hG := W0f_good 𝓕 P X hX
  refine ⟨hG.1, hG.2.1, W0f_cont 𝓕 P X hX, fun θ hθ => ?_⟩
  have hψ := (Phi_zero 𝓕 P X hX).2.2 θ hθ
  have hθ0 : 0 < θ := lt_of_le_of_lt (Phi_zero 𝓕 P X hX).1 hθ
  refine (lap_iff hG.1 hG.2.1 hG.meas (inv_nonneg.2 (by linarith : (0:ℝ) ≤ Shared.psi P X θ - 0))).2 ?_
  set a := Shared.psi P X θ
  set c : ℕ → ℝ := fun n => a / (n + 2)
  have hc : ∀ n, 0 < c n := fun n => div_pos hψ (by positivity)
  have hca : ∀ n, c n < a := fun n => (seq_le hψ n).trans_lt (by linarith)
  have hlim := seq_tendsto hψ
  have hc0 : Tendsto c atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hlim

  have hθc : ∀ n, θ > Shared.Phi (Shared.psi P X) (c n) := by
    intro n
    rw [Phi_eq_kap 𝓕 P X hX (hc n)]
    rcases lt_trichotomy θ (kap P X (c n)) with h | h | h
    · have := (psi_lt_iff 𝓕 P X hX (hc n) hθ0.le).2 h; linarith [hca n]
    · have := psi_kap 𝓕 P X hX (hc n); rw [← h] at this; linarith [hca n]
    · exact h
  have hLn : ∀ n, Lp (WW P X (c n)) θ = ENNReal.ofReal (a - c n)⁻¹ := fun n =>
    (lap_iff (good_pos 𝓕 P X hX (hc n)).1 (good_pos 𝓕 P X hX (hc n)).2.1
      (good_pos 𝓕 P X hX (hc n)).meas (inv_nonneg.2 (by linarith [hca n]))).1
      ((isSF_pos 𝓕 P X hX (hc n)).2.2.2 θ (hθc n))
  have hT1 : Tendsto (fun n => Lp (WW P X (c n)) θ) atTop (𝓝 (Lp (W0f P X) θ)) := by
    unfold Lp
    refine tendsto_lintegral_of_dominated_convergence
      (fun x => ENNReal.ofReal (Real.exp (-θ * x) * WW P X (c 0) x)) (fun n => ?_) (fun n => ?_)
      ?_ ?_
    · exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
        (measurable_const.mul measurable_id)).mul (good_pos 𝓕 P X hX (hc n)).meas)
    · refine Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_left (WW_mono_q 𝓕 P X hX (hc n)
        ((seq_le hψ n).trans (le_of_eq (by simp [c]))) x) (Real.exp_pos _).le
    · have := hLn 0
      unfold Lp at this
      rw [this]; exact ENNReal.ofReal_ne_top
    · exact Eventually.of_forall fun x => (ENNReal.continuous_ofReal.tendsto _).comp
        (((W0f_tendsto 𝓕 P X hX x).comp hlim).const_mul _)
  have hT2 : Tendsto (fun n => Lp (WW P X (c n)) θ) atTop (𝓝 (ENNReal.ofReal (a - 0)⁻¹)) := by
    simp_rw [hLn]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact ((tendsto_const_nhds.sub hc0).inv₀ (by simp only [sub_zero]; exact hψ.ne'))
  exact tendsto_nhds_unique hT1 hT2

lemma WW_zero_eq : WW P X 0 = W0f P X := by
  have h := isSF_W0f 𝓕 P X hX
  rw [← tilt_zero P X] at h
  have hex : ∃ W, Shared.IsScaleFun (Shared.tilt P X 0) 0 W := ⟨_, h⟩
  have hW : WW P X 0 = Shared.scaleFun (Shared.tilt P X 0) 0 := by
    funext x
    simp [WW, Shared.W, Shared.scaleFunExt]
  rw [hW]
  unfold Shared.scaleFun
  rw [dif_pos hex]
  exact isScaleFun_unique hex.choose_spec h

lemma resolvent_all {q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (x : ℝ) :
    WW P X q x - WW P X c x = (q - c) * cv (WW P X q) (WW P X c) x := by
  rcases hq.lt_or_eq with hq | hq <;> rcases hc.lt_or_eq with hc | hc
  · exact resolvent_pos 𝓕 P X hX hq hc x
  · subst hc
    rw [WW_zero_eq 𝓕 P X hX, sub_zero]
    exact resolvent_W0f 𝓕 P X hX hq x
  · subst hq
    rw [WW_zero_eq 𝓕 P X hX, cv_comm]
    have := resolvent_W0f 𝓕 P X hX hc x
    linarith
  · subst hq; subst hc; simp

lemma key {u : ℝ} (hu : 0 ≤ u) :
    Shared.IsScaleFun (Shared.psi P X) u (WW P X u) ∧ Good (WW P X u) ∧
      0 ≤ Shared.Phi (Shared.psi P X) u ∧ Shared.psi P X (Shared.Phi (Shared.psi P X) u) = u ∧
      ∀ θ > Shared.Phi (Shared.psi P X) u, u < Shared.psi P X θ := by
  rcases hu.lt_or_eq with hu | hu
  · exact ⟨isSF_pos 𝓕 P X hX hu, good_pos 𝓕 P X hX hu, Phi_pos 𝓕 P X hX hu⟩
  · subst hu
    rw [WW_zero_eq 𝓕 P X hX]
    exact ⟨isSF_W0f 𝓕 P X hX, W0f_good 𝓕 P X hX, Phi_zero 𝓕 P X hX⟩

lemma isSF_tilt {u v : ℝ} (hu : 0 ≤ u) (hvu : Shared.psi P X v ≤ u) :
    Shared.IsScaleFun (Shared.tilt P X v) (u - Shared.psi P X v)
      (fun x => Real.exp (-(v * x)) * WW P X u x) := by
  obtain ⟨hS, hG, hP0, hPk, hPgt⟩ := key 𝓕 P X hX hu
  set κ := Shared.Phi (Shared.psi P X) u
  have hvκ : v ≤ κ := by
    by_contra h; push Not at h; linarith [hPgt v h]
  have hmem : κ - v ∈ {θ : ℝ | 0 ≤ θ ∧ Shared.tilt P X v θ = u - Shared.psi P X v} :=
    ⟨by linarith, by simp [Shared.tilt, hPk]⟩
  have hbdd : BddAbove {θ : ℝ | 0 ≤ θ ∧ Shared.tilt P X v θ = u - Shared.psi P X v} := by
    refine ⟨κ - v, fun θ hθ => ?_⟩
    by_contra h; push Not at h
    have h1 := hPgt (θ + v) (by linarith)
    have h2 := hθ.2
    simp only [Shared.tilt] at h2
    linarith
  have hPhi : κ - v ≤ Shared.Phi (Shared.tilt P X v) (u - Shared.psi P X v) := le_csSup hbdd hmem
  have hmeas : Measurable fun x => Real.exp (-(v * x)) * WW P X u x :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul hG.meas
  refine ⟨fun x => mul_nonneg (Real.exp_pos _).le (hG.1 x), fun x hx => by simp [hG.2.1 x hx],
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul hS.2.2.1,
    fun θ hθ => ?_⟩
  have hθv : θ + v > κ := by linarith
  have hψ := hPgt _ hθv
  have hL := (lap_iff hG.1 hG.2.1 hG.meas (inv_nonneg.2 (by linarith :
    (0:ℝ) ≤ Shared.psi P X (θ + v) - u))).1 (hS.2.2.2 _ hθv)
  have heq : Shared.tilt P X v θ - (u - Shared.psi P X v) = Shared.psi P X (θ + v) - u := by
    simp only [Shared.tilt]; ring
  rw [heq]
  refine (lap_iff (fun x => mul_nonneg (Real.exp_pos _).le (hG.1 x)) (fun x hx => by
    simp [hG.2.1 x hx]) hmeas (inv_nonneg.2 (by linarith))).2 ?_
  rw [← hL]
  unfold Lp
  refine lintegral_congr fun x => ?_
  congr 1
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma scaleFun_tilt {u v : ℝ} (hu : 0 ≤ u) (hvu : Shared.psi P X v ≤ u) :
    Shared.scaleFun (Shared.tilt P X v) (u - Shared.psi P X v) =
      fun x => Real.exp (-(v * x)) * WW P X u x := by
  have h := isSF_tilt 𝓕 P X hX hu hvu
  have hex : ∃ W, Shared.IsScaleFun (Shared.tilt P X v) (u - Shared.psi P X v) W := ⟨_, h⟩
  unfold Shared.scaleFun
  rw [dif_pos hex]
  exact isScaleFun_unique hex.choose_spec h

omit [IsProbabilityMeasure P] hX in
lemma convPow_exp (W : ℝ → ℝ) (v : ℝ) (k : ℕ) (x : ℝ) :
    Shared.convPow (fun z => Real.exp (-(v * z)) * W z) k x =
      Real.exp (-(v * x)) * CP W k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    show (∫ y in (0 : ℝ)..x, Shared.convPow (fun z => Real.exp (-(v * z)) * W z) k (x - y) *
      (Real.exp (-(v * y)) * W y)) = Real.exp (-(v * x)) * cv (CP W k) W x
    unfold cv
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [ih]
    have : -(v * x) = -(v * (x - y)) + -(v * y) := by ring
    rw [this, Real.exp_add]
    ring

omit hX in
lemma Iic_eq_interval {g : ℝ → ℝ} (hg : ∀ z ≤ 0, g z = 0) (x : ℝ) :
    ∫ z in Iic x, g z = ∫ z in (0 : ℝ)..x, g z := by
  rcases le_or_gt 0 x with hx | hx
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
      (Ioc_subset_Iic_self : Ioc 0 x ⊆ Iic x), intervalIntegral.integral_of_le hx]
    intro z hz
    exact hg z (by
      by_contra h; push Not at h; exact hz.2 ⟨h, hz.1⟩)
  · rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ => (0 : ℝ))
      (fun z hz => hg z (le_trans hz hx.le)), intervalIntegral.integral_congr
      (g := fun _ => (0 : ℝ)) (fun z hz => by
        rw [uIcc_of_ge hx.le] at hz; exact hg z hz.2)]
    simp

lemma tilt_W {u v : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    Shared.W P X v (u - Shared.psi P X v) x = Real.exp (-(v * x)) * WW P X u x := by
  by_cases hvu : Shared.psi P X v ≤ u
  · have hp : 0 ≤ u - Shared.psi P X v := by linarith
    show Shared.scaleFunExt _ _ x = _
    simp only [Shared.scaleFunExt, if_pos hp]
    rw [scaleFun_tilt 𝓕 P X hX hu hvu]
  · push Not at hvu
    set c := Shared.psi P X v
    have hc : 0 < c := lt_of_le_of_lt hu hvu
    have hp : ¬ 0 ≤ u - c := by linarith
    show Shared.scaleFunExt _ _ x = _
    simp only [Shared.scaleFunExt, if_neg hp]
    have h0 := scaleFun_tilt 𝓕 P X hX hc.le le_rfl
    rw [sub_self] at h0
    rw [h0]
    simp_rw [convPow_exp]
    obtain ⟨-, hGu, -⟩ := key 𝓕 P X hX hu
    have hres : ∀ z, WW P X u z = WW P X c z + (u - c) * cv (WW P X u) (WW P X c) z := by
      intro z; have := resolvent_all 𝓕 P X hX hu hc.le z; linarith
    have hN := (neumann (good_pos 𝓕 P X hX hc) hGu (u - c) hres x).mul_left (Real.exp (-(v * x)))
    rw [← hN.tsum_eq]
    congr 1; funext k; ring

lemma tilt_Z {u v : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    Shared.Z P X v (u - Shared.psi P X v) x = Real.exp (-(v * x)) * ZZ P X u v x := by
  have hW : ∀ z, Shared.scaleFunExt (Shared.tilt P X v) (u - Shared.psi P X v) z =
      Real.exp (-(v * z)) * WW P X u z := fun z => tilt_W 𝓕 P X hX hu z
  obtain ⟨-, hGu, -⟩ := key 𝓕 P X hX hu
  show 1 + (u - Shared.psi P X v) * ∫ z in Iic x, Shared.scaleFunExt _ _ z = _
  simp_rw [hW]
  rw [Iic_eq_interval (fun z hz => by simp [hGu.2.1 z hz])]
  unfold ZZ
  rw [← mul_assoc, ← Real.exp_add, show -(v * x) + v * x = 0 by ring, Real.exp_zero, one_mul]

end Levy

theorem S_resolvent_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (x : ℝ) :
    WW P X q x - WW P X c x = (q - c) * ∫ y in (0 : ℝ)..x, WW P X q (x - y) * WW P X c y :=
  resolvent_all 𝓕 P X hX hq hc x

theorem S_W0_limit_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (x : ℝ) : Tendsto (fun q => WW P X q x) (𝓝[>] 0) (𝓝 (WW P X 0 x)) := by
  rw [WW_zero_eq 𝓕 P X hX]
  exact W0f_tendsto 𝓕 P X hX x

theorem S_tilt_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {u v : ℝ} (hu : 0 ≤ u) (hv : Integrable (fun ω => Real.exp (v * X 1 ω)) P) (x : ℝ) :
    Shared.W P X v (u - Shared.psi P X v) x = Real.exp (-(v * x)) * WW P X u x ∧
    Shared.Z P X v (u - Shared.psi P X v) x = Real.exp (-(v * x)) * ZZ P X u v x :=
  ⟨tilt_W 𝓕 P X hX hu x, tilt_Z 𝓕 P X hX hu x⟩

theorem S_W0_diff_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (WW P X 0) x := by
  rw [WW_zero_eq 𝓕 P X hX]
  have h : W0f P X = fun x => WW P X 1 x - 1 * cv (WW P X 1) (W0f P X) x := by
    funext x; have := resolvent_W0f 𝓕 P X hX one_pos x; linarith
  rw [h]
  exact (S_W_diff 𝓕 P X hX hS one_pos hx).sub ((cv_diff (good_pos 𝓕 P X hX one_pos)
    (W0f_good 𝓕 P X hX) (isSF_pos 𝓕 P X hX one_pos).2.2.1 (W0f_cont 𝓕 P X hX) hx).const_mul 1)


end Avram2004.EX.ANALYTIC

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (hS : Shared.Standing P X) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (WW P X 0) x :=
  @Avram2004.EX.ANALYTIC.S_W0_diff_pf Ω m 𝓕 P _ X hX hS x hx
