-- Prove2me | solution 1 for AvramDividend.BailOut.T1.db_integrable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:34.686757+00:00
-- url     : https://prove2.me/submissions/ba97bea6-921d-474e-a428-7294c62d690a

import Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
import Theorems.hex_56.hex_be.Thm_AvramDividend_Classical_avram_wave6_03_original_rightCont_stopped_full_future_conditional_strong_markov
import Theorems.hex_ec.hex_bf.Thm_AvramDividend_Classical_avram_ja18_standing_X_integrable_fixedtime
import Theorems.hex_b4.hex_fe.Thm_AvramDividend_Classical_tauceti_original_levy_stronglyProgressive
import Theorems.hex_72.hex_23.Thm_AvramDividend_Classical_levy_finiteStopping_stoppedFuturePath_measurable
import Theorems.hex_78.hex_51.Thm_AvramDividend_Classical_isStoppingTime_withTop_of_le_events
import Definitions.hex_4f.hex_55.Def_BailOutVFIface


/-!
# VF module Stieltjes: deterministic facts on `pathMeasure`, `rlim`, `discOn`

All statements are for a nondecreasing path `A : ℝ≥0 → ℝ` with `A 0 = 0`
(no continuity assumption: `pathMeasure` uses the right-continuous version `rlim A`).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VF

open AvramDividend.BailOut

/-- `pathExt` of a monotone path starting at `0` is monotone. -/
private lemma vfs_pathExt_monotone {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) :
    Monotone (pathExt A) := by
  intro s t hst
  unfold pathExt
  by_cases hs : s < 0
  · rw [if_pos hs]
    by_cases ht : t < 0
    · rw [if_pos ht]
    · rw [if_neg ht, ← h0]; exact hA bot_le
  · rw [if_neg hs, if_neg (by linarith)]
    exact hA (Real.toNNReal_le_toNNReal hst)

private lemma vfs_rightLim_pathExt_neg (A : ℝ≥0 → ℝ) {t : ℝ} (ht : t < 0) :
    Function.rightLim (pathExt A) t = 0 := by
  apply rightLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  simp [pathExt, hs.2]

private lemma vfs_rightLim_pathExt_of_rightCont {A : ℝ≥0 → ℝ}
    (hA : ∀ t : ℝ≥0, ContinuousWithinAt A (Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    Function.rightLim (pathExt A) t = A t.toNNReal := by
  apply rightLim_eq_of_tendsto
  have h1 : Tendsto (fun s : ℝ => s.toNNReal) (𝓝[>] t) (𝓝[≥] t.toNNReal) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.toNNReal_le_toNNReal (le_of_lt hs)
  have h2 := (hA t.toNNReal).tendsto.comp h1
  apply h2.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have : ¬ s < 0 := by simp only [mem_Ioi] at hs; linarith
  simp [pathExt, this]

/-- The pathMeasure of any path gives no mass to `(-∞, 0)`. -/
private lemma vfs_pathMeasure_Iio_zero (A : ℝ≥0 → ℝ) : pathMeasure A (Iio 0) = 0 := by
  unfold pathMeasure
  split_ifs with h
  · have hbot : Tendsto h.stieltjesFunction atBot (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
      rw [Monotone.stieltjesFunction_eq, vfs_rightLim_pathExt_neg A hs]
    rw [h.stieltjesFunction.measure_Iio hbot]
    have : Function.leftLim h.stieltjesFunction 0 = 0 := by
      apply leftLim_eq_of_tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Monotone.stieltjesFunction_eq, vfs_rightLim_pathExt_neg A hs]
    simp [this]
  · simp

/-- `e^{-qt} = ∫_t^∞ q e^{-qs} ds`, and the affine moments: `∫_0^∞ q e^{-qs}(a + b s) ds = a + b/q`. -/
private lemma vfs_integral_Ioi_affine_exp {q : ℝ} (hq : 0 < q) (a b t : ℝ) (ha : 0 ≤ a + b * t) (hb : 0 ≤ b) :
    IntegrableOn (fun s => q * Real.exp (-q * s) * (a + b * s)) (Ioi t) ∧
    ∫ s in Ioi t, q * Real.exp (-q * s) * (a + b * s) =
      Real.exp (-q * t) * (a + b * t + b / q) := by
  set g : ℝ → ℝ := fun s => -(Real.exp (-q * s) * (a + b * s + b / q)) with hg
  have hderiv : ∀ x ∈ Ici t, HasDerivAt g (q * Real.exp (-q * x) * (a + b * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s => Real.exp (-q * s)) (Real.exp (-q * x) * (-q)) x := by
      have := ((hasDerivAt_id x).const_mul (-q)).exp
      simpa using this
    have h2 : HasDerivAt (fun s => a + b * s + b / q) b x := by
      have := (((hasDerivAt_id x).const_mul b).const_add a).add_const (b / q)
      simpa using this
    have hqb : q * (b / q) = b := by field_simp
    refine (h1.mul h2).neg.congr_deriv ?_
    linear_combination (Real.exp (-q * x)) * hqb
  have hpos : ∀ x ∈ Ioi t, 0 ≤ q * Real.exp (-q * x) * (a + b * x) := by
    intro x hx
    have : a + b * x ≥ a + b * t := by
      have := mul_le_mul_of_nonneg_left (le_of_lt (mem_Ioi.mp hx)) hb; linarith
    exact mul_nonneg (mul_nonneg hq.le (Real.exp_pos _).le) (by linarith)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have e1 : Tendsto (fun s : ℝ => s * Real.exp (-q * s)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hq)
      have h2 := this.div_const q
      simp only [zero_div] at h2
      apply h2.congr'
      filter_upwards with s
      simp only [Function.comp, id, pow_one]
      rw [show -(q * s) = -q * s by ring]
      field_simp
    have e2 : Tendsto (fun s : ℝ => Real.exp (-q * s)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hq)
      apply this.congr'
      filter_upwards with s
      simp [Function.comp]
    have := ((e2.mul_const (a + b / q)).add (e1.const_mul b)).neg
    simp only [zero_mul, mul_zero, add_zero, neg_zero] at this
    apply this.congr'
    filter_upwards with s
    simp only [hg]; ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  simp [hg]

private lemma lvfs_integral_Ioi_affine_exp {q : ℝ} (hq : 0 < q) (a b t : ℝ) (ha : 0 ≤ a + b * t) (hb : 0 ≤ b) :
    ∫⁻ s in Ioi t, ENNReal.ofReal (q * Real.exp (-q * s) * (a + b * s)) =
      ENNReal.ofReal (Real.exp (-q * t) * (a + b * t + b / q)) := by
  obtain ⟨hi, he⟩ := vfs_integral_Ioi_affine_exp hq a b t ha hb
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have : a + b * x ≥ a + b * t := by
    have := mul_le_mul_of_nonneg_left (le_of_lt (mem_Ioi.mp hx)) hb; linarith
  show 0 ≤ q * Real.exp (-q * x) * (a + b * x)
  exact mul_nonneg (mul_nonneg hq.le (Real.exp_pos _).le) (by linarith)

/-- Discounted Stieltjes integral as a Lebesgue integral: if `F` vanishes on `(-∞,0)`, then
`∫ e^{-qt} dF(t) = ∫_0^∞ q e^{-qs} F(s) ds`. -/
private theorem vfs_lintegral_exp_stieltjes (F : StieltjesFunction ℝ) (hF : ∀ t < 0, F t = 0)
    {q : ℝ} (hq : 0 < q) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-q * t)) ∂F.measure =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (q * Real.exp (-q * s) * F s) := by
  have hbot : Tendsto F atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
    rw [hF s hs]
  have hleft0 : ∀ s ≤ 0, Function.leftLim F s = 0 := by
    intro s hs
    apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hF u (lt_of_lt_of_le hu hs)]
  have hIio : F.measure (Iio 0) = 0 := by
    rw [F.measure_Iio hbot, hleft0 0 le_rfl]; simp
  have hFnn : ∀ s, 0 ≤ F s := by
    intro s
    rcases lt_or_ge s 0 with h | h
    · rw [hF s h]
    · calc (0 : ℝ) = F (-1) := (hF (-1) (by norm_num)).symm
        _ ≤ F s := F.mono (by linarith)
  set g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (q * Real.exp (-q * s)) with hgdef
  have hgm : Measurable g := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  -- step 1: rewrite e^{-qt} for t ≥ 0
  have hstep1 : ∀ᵐ t ∂F.measure, ENNReal.ofReal (Real.exp (-q * t)) =
      ∫⁻ s, (if t < s then g s else 0) := by
    have hae : ∀ᵐ t ∂F.measure, 0 ≤ t := by
      rw [ae_iff]; convert hIio using 2; ext; simp
    filter_upwards [hae] with t ht
    have h1 := lvfs_integral_Ioi_affine_exp hq 1 0 t (by simp) le_rfl
    simp only [mul_one, zero_mul, add_zero, zero_div] at h1
    rw [← h1]
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro s
    by_cases hs : t < s
    · simp [hs, indicator, hgdef]
    · simp [hs, indicator]
  rw [lintegral_congr_ae hstep1]
  have hmeas : Measurable (Function.uncurry fun (t s : ℝ) => if t < s then g s else 0) := by
    apply Measurable.ite
    · exact measurableSet_lt measurable_fst measurable_snd
    · exact hgm.comp measurable_snd
    · exact measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ s, ∫⁻ t, (if t < s then g s else 0) ∂F.measure =
      g s * ENNReal.ofReal (Function.leftLim F s) := by
    intro s
    have : (fun t => if t < s then g s else 0) = (Iio s).indicator (fun _ => g s) := by
      funext t; simp [indicator]
    rw [this, lintegral_indicator_const measurableSet_Iio, F.measure_Iio hbot]
    simp
  simp_rw [hinner]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have hcount : ∀ᵐ s ∂(volume : Measure ℝ), Function.leftLim F s = F s := by
    have := F.countable_leftLim_ne.measure_zero (volume : Measure ℝ)
    rw [ae_iff]; simpa using this
  filter_upwards [hcount] with s hs
  by_cases h0 : 0 < s
  · simp only [indicator, mem_Ioi, h0, if_true, hgdef, hs]
    rw [← ENNReal.ofReal_mul (by positivity)]
  · simp only [indicator, mem_Ioi, h0, if_false]
    rw [hleft0 s (not_lt.mp h0)]; simp


variable {A : ℝ≥0 → ℝ}

private lemma vfs_pathExt_nonneg (hA : Monotone A) (hA0 : A 0 = 0) (t : ℝ) : 0 ≤ pathExt A t := by
  unfold pathExt
  split_ifs
  · exact le_rfl
  · rw [← hA0]; exact hA bot_le

private lemma vfs_stieltjes_eq (hA : Monotone A) (hA0 : A 0 = 0) :
    ((vfs_pathExt_monotone hA hA0).stieltjesFunction : ℝ → ℝ) = rlim A := by
  funext t
  rw [Monotone.stieltjesFunction_eq]
  rfl

private lemma vfs_pathMeasure_eq (hA : Monotone A) (hA0 : A 0 = 0) :
    pathMeasure A = (vfs_pathExt_monotone hA hA0).stieltjesFunction.measure := by
  unfold pathMeasure
  rw [dif_pos (vfs_pathExt_monotone hA hA0)]

private lemma vfs_leftLim_zero (hA : Monotone A) (hA0 : A 0 = 0) :
    Function.leftLim ((vfs_pathExt_monotone hA hA0).stieltjesFunction : ℝ → ℝ) 0 = 0 := by
  apply leftLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [vfs_stieltjes_eq hA hA0]
  exact (vfs_rightLim_pathExt_neg A hs).symm

/-- `rlim A` is nondecreasing, nonnegative, and dominates `A` on `[0,∞)`. -/
theorem rlim_basic (hA : Monotone A) (hA0 : A 0 = 0) :
    Monotone (rlim A) ∧ (∀ t : ℝ, 0 ≤ rlim A t) ∧ (∀ t : ℝ, t < 0 → rlim A t = 0) ∧
      (∀ t : ℝ≥0, A t ≤ rlim A t) := by
  have hm := vfs_pathExt_monotone hA hA0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← vfs_stieltjes_eq hA hA0]; exact hm.stieltjesFunction.mono
  · intro t
    exact (vfs_pathExt_nonneg hA hA0 t).trans (hm.le_rightLim le_rfl)
  · intro t ht; exact vfs_rightLim_pathExt_neg A ht
  · intro t
    have h1 : pathExt A (t : ℝ) = A t := by
      simp [pathExt]
    rw [← h1]
    exact hm.le_rightLim le_rfl

/-- `rlim A` is right-continuous at every `t ≥ 0`. -/
theorem rlim_rightCont (hA : Monotone A) (hA0 : A 0 = 0) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (rlim A) (Ici t) t := by
  rw [← vfs_stieltjes_eq hA hA0]
  exact (vfs_pathExt_monotone hA hA0).stieltjesFunction.right_continuous t

/-- For a right-continuous path, `rlim A t = A t` (`t ≥ 0`). -/
theorem rlim_of_rightCont (hA : Monotone A) (hA0 : A 0 = 0)
    (hrc : ∀ t : ℝ≥0, ContinuousWithinAt A (Ici t) t) (t : ℝ≥0) :
    rlim A t = A t := by
  unfold rlim
  have h := vfs_rightLim_pathExt_of_rightCont hrc t.coe_nonneg
  rw [Real.toNNReal_coe] at h
  exact h

/-- The Stieltjes measure lives on `[0,∞)` and charges `[0,t]` with `A_{t+}` and `(s,t]` with
`A_{t+} - A_{s+}`. -/
theorem pathMeasure_basic (hA : Monotone A) (hA0 : A 0 = 0) :
    pathMeasure A (Iio 0) = 0 ∧
      (∀ t : ℝ, 0 ≤ t → pathMeasure A (Icc 0 t) = ENNReal.ofReal (rlim A t)) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → pathMeasure A (Ioc s t) = ENNReal.ofReal (rlim A t - rlim A s)) ∧
      pathMeasure A {0} = ENNReal.ofReal (rlim A 0) ∧
      IsLocallyFiniteMeasure (pathMeasure A) := by
  have hE := vfs_stieltjes_eq hA hA0
  have hL := vfs_leftLim_zero hA hA0
  rw [vfs_pathMeasure_eq hA hA0]
  refine ⟨?_, ?_, ?_, ?_, inferInstance⟩
  · rw [← vfs_pathMeasure_eq hA hA0]; exact vfs_pathMeasure_Iio_zero A
  · intro t _
    rw [StieltjesFunction.measure_Icc, hL, hE, sub_zero]
  · intro s t _ _
    rw [StieltjesFunction.measure_Ioc, hE]
  · rw [StieltjesFunction.measure_singleton, hL, hE, sub_zero]

/-- Splitting the discounted integral at a time `s ≥ 0`, and additivity over adjacent cells. -/
theorem discOn_split (hA : Monotone A) (hA0 : A 0 = 0) (q : ℝ) :
    (∀ s : ℝ, 0 ≤ s → discountedIntegral q A = discOn q A {0} + discOn q A (Ioc 0 s) +
        discOn q A (Ioi s)) ∧
      (∀ a b c : ℝ, a ≤ b → b ≤ c → discOn q A (Ioc a c) = discOn q A (Ioc a b) + discOn q A (Ioc b c)) ∧
      discOn q A {0} = ENNReal.ofReal (rlim A 0) := by
  obtain ⟨hIio, -, -, h0, -⟩ := pathMeasure_basic hA hA0
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    unfold discountedIntegral discOn
    have hrestr : (pathMeasure A).restrict (Ici 0) = pathMeasure A := by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      convert hIio using 2
      ext t; simp
    have hU : Ici (0:ℝ) = ({0} ∪ Ioc 0 s) ∪ Ioi s := by
      ext t; simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioc, mem_Ioi]
      constructor
      · intro ht
        rcases eq_or_lt_of_le ht with h | h
        · left; left; exact h.symm
        · rcases le_or_gt t s with h' | h'
          · left; right; exact ⟨h, h'⟩
          · right; exact h'
      · rintro ((h | h) | h)
        · rw [h]
        · exact h.1.le
        · exact hs.trans h.le
    conv_lhs => rw [← hrestr, hU]
    rw [lintegral_union measurableSet_Ioi, lintegral_union measurableSet_Ioc]
    · rw [Set.disjoint_singleton_left]; simp
    · rw [Set.disjoint_left]
      rintro t (h | h) h'
      · rw [mem_singleton_iff] at h; rw [h, mem_Ioi] at h'; linarith
      · exact absurd h'  (not_lt.mpr h.2)
  · intro a b c hab hbc
    unfold discOn
    rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc, lintegral_union measurableSet_Ioc]
    rw [Set.disjoint_left]
    intro t h h'
    exact absurd h'.1 (not_lt.mpr h.2)
  · unfold discOn
    rw [lintegral_singleton, h0]
    simp

/-- Discounted mass of a cell `(s,t]`: between `e^{-qt}ΔA` and `e^{-qs}ΔA` (for `q ≥ 0`). -/
theorem discOn_cell (hA : Monotone A) (hA0 : A 0 = 0) {q : ℝ} (hq : 0 ≤ q) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ENNReal.ofReal (Real.exp (-q * t) * (rlim A t - rlim A s)) ≤ discOn q A (Ioc s t) ∧
      discOn q A (Ioc s t) ≤ ENNReal.ofReal (Real.exp (-q * s) * (rlim A t - rlim A s)) := by
  obtain ⟨-, -, hIoc, -, -⟩ := pathMeasure_basic hA hA0
  have hμ := hIoc s t hs hst
  unfold discOn
  constructor
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← hμ, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [hu.2]
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← hμ, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [hu.1]

/-- Tail formula (Tonelli): `∫_{(s,∞)} e^{-qu} dA_u = ∫_s^∞ q e^{-qv} (A_{v+} - A_{s+}) dv`. -/
theorem discOn_tail (hA : Monotone A) (hA0 : A 0 = 0) {q : ℝ} (hq : 0 < q) (s : ℝ) (hs : 0 ≤ s) :
    discOn q A (Ioi s) =
      ∫⁻ v in Ioi s, ENNReal.ofReal (q * Real.exp (-q * v) * (rlim A v - rlim A s)) := by
  have hm := vfs_pathExt_monotone hA hA0
  set F := hm.stieltjesFunction with hFdef
  have hE : (F : ℝ → ℝ) = rlim A := vfs_stieltjes_eq hA hA0
  unfold discOn
  rw [vfs_pathMeasure_eq hA hA0]
  rw [← hFdef]
  set g : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (q * Real.exp (-q * v)) with hgdef
  have hgm : Measurable g := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have hstep1 : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-q * t)) =
      ∫⁻ v, (if t < v then g v else 0) := by
    intro t
    have h1 := lvfs_integral_Ioi_affine_exp hq 1 0 t (by simp) le_rfl
    simp only [mul_one, zero_mul, add_zero, zero_div] at h1
    rw [← h1, ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro v
    by_cases hv : t < v
    · simp [hv, indicator, hgdef]
    · simp [hv, indicator]
  simp_rw [hstep1]
  have hmeas : Measurable (Function.uncurry fun (t v : ℝ) => if t < v then g v else 0) := by
    apply Measurable.ite
    · exact measurableSet_lt measurable_fst measurable_snd
    · exact hgm.comp measurable_snd
    · exact measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ v, ∫⁻ t, (if t < v then g v else 0) ∂(F.measure.restrict (Ioi s)) =
      g v * F.measure (Ioo s v) := by
    intro v
    have : (fun t => if t < v then g v else 0) = (Iio v).indicator (fun _ => g v) := by
      funext t; simp [indicator]
    rw [this, lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
    congr 2
    ext t; simp [and_comm]
  simp_rw [hinner]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have hcount : ∀ᵐ v ∂(volume : Measure ℝ), Function.leftLim F v = F v := by
    have := F.countable_leftLim_ne.measure_zero (volume : Measure ℝ)
    rw [ae_iff]; simpa using this
  filter_upwards [hcount] with v hv
  by_cases hsv : s < v
  · simp only [indicator, mem_Ioi, hsv, if_true, hgdef]
    rw [StieltjesFunction.measure_Ioo, hv, hE, ← ENNReal.ofReal_mul (by positivity)]
  · simp only [indicator, mem_Ioi, hsv, if_false]
    rw [Set.Ioo_eq_empty (by simpa using hsv)]
    simp

/-- Pathwise measurability: for an adapted family of nondecreasing paths and a right-continuous
filtration, `ω ↦ A_{t+}(ω)` is `𝓕_t`-measurable. -/
theorem rlim_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (B : ℝ≥0 → Ω → ℝ) (hmono : ∀ ω, Monotone (fun t => B t ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (hadapt : Adapted 𝓕 B) (hrc : 𝓕.IsRightContinuous) (t : ℝ≥0) :
    Measurable[𝓕 t] (fun ω => rlim (fun s => B s ω) t) := by
  -- measurability with respect to every `𝓕 u`, `u > t`
  have hu : ∀ u : ℝ≥0, t < u → Measurable[𝓕 u] (fun ω => rlim (fun s => B s ω) t) := by
    intro u htu
    have htu' : (t : ℝ) < u := htu
    set sq : ℕ → ℝ := fun n => (t : ℝ) + ((u : ℝ) - t) / (n + 2) with hsq
    have hpos : ∀ n : ℕ, 0 < ((u : ℝ) - t) / (n + 2) := fun n => by
      apply div_pos (by linarith); positivity
    have hle : ∀ n : ℕ, sq n ≤ u := by
      intro n
      have h2 : ((u : ℝ) - t) / (n + 2) ≤ (u : ℝ) - t := by
        apply div_le_self (by linarith)
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      simp only [hsq]; linarith
    have hsq_t : Tendsto sq atTop (𝓝[>] (t : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h0 : Tendsto (fun n : ℕ => ((u : ℝ) - t) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          apply Tendsto.div_atTop tendsto_const_nhds
          exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
        have := h0.const_add (t : ℝ)
        simpa [hsq] using this
      · exact Eventually.of_forall fun n => by
          simp only [mem_Ioi, hsq]; linarith [hpos n]
    have hmeas_n : ∀ n : ℕ, Measurable[𝓕 u] (fun ω => pathExt (fun s => B s ω) (sq n)) := by
      intro n
      have hnn : ¬ sq n < 0 := by
        simp only [hsq, not_lt]; linarith [hpos n, t.2]
      have : (fun ω => pathExt (fun s => B s ω) (sq n)) = fun ω => B (sq n).toNNReal ω := by
        funext ω; simp [pathExt, hnn]
      rw [this]
      have hle' : (sq n).toNNReal ≤ u := by
        rw [Real.toNNReal_le_iff_le_coe]; exact hle n
      exact (hadapt _).mono (𝓕.mono hle') le_rfl
    refine @measurable_of_tendsto_metrizable Ω ℝ (𝓕 u) _ _ _ _ _ _ hmeas_n ?_
    rw [tendsto_pi_nhds]
    intro ω
    have hm := vfs_pathExt_monotone (hmono ω) (hB0 ω)
    exact (hm.tendsto_rightLim (t : ℝ)).comp hsq_t
  -- right continuity of the filtration
  intro S hS
  apply hrc.RC t
  rw [Filtration.rightCont_eq_of_neBot_nhdsGT]
  rw [MeasurableSpace.measurableSet_iInf]
  intro u
  rw [MeasurableSpace.measurableSet_iInf]
  intro htu
  exact hu u htu hS

end AvramDividend.BailOut.VF



/-!
# T1 module Finite: integrability of `L_T`, `R_T` for a double-barrier policy

Route.
* Pathwise (deterministic, `FinAux`): for a solution of the two-sided Skorokhod problem on `[0,a]`,
  if `|X_v - X_s| ≤ b` on `[s,t]` with `2b < a`, then `L_{t+} - L_{s+} ≤ b`; `dL` has no atoms.
  Along the oscillation times `σ_0 = 0`, `σ_{k+1} = σ_k + θ_b(X_{σ_k + ·} - X_{σ_k})`
  this gives `L_T ≤ b · #{k : σ_k < T}`.
* Probabilistic: strong Markov at `σ_k ∧ T` gives `E[e^{-σ_{k+1}}; σ_{k+1} < T] ≤ p E[e^{-σ_k}; σ_k < T]`
  with `p = E[e^{-θ_b(X)}] < 1`, so `E #{k : σ_k < T} ≤ e^T/(1-p)`.
* `R_T = L_T - x - X_T + V_T` with `V_T ∈ [0,a]`.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.T1.FinAux

open AvramDividend.BailOut AvramDividend.BailOut.VF

/-! ## Deterministic part -/

lemma pe_mono {A : ℝ≥0 → ℝ} (hA : Monotone A) (h0 : A 0 = 0) : Monotone (pathExt A) := by
  intro s t hst
  unfold pathExt
  by_cases hs : s < 0
  · rw [if_pos hs]
    by_cases ht : t < 0
    · rw [if_pos ht]
    · rw [if_neg ht, ← h0]; exact hA bot_le
  · rw [if_neg hs, if_neg (by linarith)]
    exact hA (Real.toNNReal_le_toNNReal hst)

lemma pm_singleton {A : ℝ≥0 → ℝ} (hA : Monotone A) (hA0 : A 0 = 0) (u : ℝ) :
    pathMeasure A {u} = ENNReal.ofReal (rlim A u - Function.leftLim (rlim A) u) := by
  have hm := pe_mono hA hA0
  have hE : (hm.stieltjesFunction : ℝ → ℝ) = rlim A := by
    funext t; rw [Monotone.stieltjesFunction_eq]; rfl
  unfold pathMeasure
  rw [dif_pos hm, StieltjesFunction.measure_singleton, hE]

lemma leftLim_rlim_le {A : ℝ≥0 → ℝ} (hA : Monotone A) (hA0 : A 0 = 0) (u : ℝ) {c : ℝ}
    (h : ∀ v, v < u → rlim A v ≤ c) : Function.leftLim (rlim A) u ≤ c := by
  have hmono := (rlim_basic hA hA0).1
  rw [Monotone.leftLim_eq_sSup hmono]
  apply csSup_le
  · obtain ⟨v, hv⟩ := exists_lt u
    exact ⟨rlim A v, v, hv, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact h v hv

/-- Generic level lemma for the Stieltjes measure of a monotone path. -/
lemma level {A : ℝ≥0 → ℝ} (hA : Monotone A) (hA0 : A 0 = 0) {s t c : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hsc : rlim A s ≤ c)
    (hnull : pathMeasure A {v | s < v ∧ v ≤ t ∧ c < rlim A v} = 0) :
    rlim A t ≤ c := by
  have hmono := (rlim_basic hA hA0).1
  obtain ⟨-, -, hIoc, -, -⟩ := pathMeasure_basic hA hA0
  set S : Set ℝ := {v | s ≤ v ∧ v ≤ t ∧ rlim A v ≤ c} with hSdef
  have hsS : s ∈ S := ⟨le_rfl, hst, hsc⟩
  have hSne : S.Nonempty := ⟨s, hsS⟩
  have hSbdd : BddAbove S := ⟨t, fun v hv => hv.2.1⟩
  set u := sSup S with hu
  have hsu : s ≤ u := le_csSup hSbdd hsS
  have hut : u ≤ t := csSup_le hSne fun v hv => hv.2.1
  have hsub : Ioc u t ⊆ {v | s < v ∧ v ≤ t ∧ c < rlim A v} := by
    intro v hv
    refine ⟨lt_of_le_of_lt hsu hv.1, hv.2, ?_⟩
    by_contra h
    push Not at h
    have : v ≤ u := le_csSup hSbdd ⟨hsu.trans hv.1.le, hv.2, h⟩
    linarith [hv.1]
  have h1 : rlim A t ≤ rlim A u := by
    have := measure_mono_null hsub hnull
    rw [hIoc u t (hs.trans hsu) hut, ENNReal.ofReal_eq_zero] at this
    linarith
  refine h1.trans ?_
  by_cases huS : rlim A u ≤ c
  · exact huS
  · push Not at huS
    have hsu' : s < u := by
      rcases hsu.lt_or_eq with h | h
      · exact h
      · rw [← h] at huS; linarith
    have hsing : ({u} : Set ℝ) ⊆ {v | s < v ∧ v ≤ t ∧ c < rlim A v} := by
      intro v hv
      rw [mem_singleton_iff] at hv
      subst hv
      exact ⟨hsu', hut, huS⟩
    have h0 := measure_mono_null hsing hnull
    rw [pm_singleton hA hA0, ENNReal.ofReal_eq_zero] at h0
    have hll : Function.leftLim (rlim A) u ≤ c := by
      apply leftLim_rlim_le hA hA0
      intro v hv
      obtain ⟨w, hwS, hvw⟩ := exists_lt_of_lt_csSup hSne hv
      exact (hmono hvw.le).trans hwS.2.2
    linarith

/-- The deterministic data of a double-barrier path (a good `ω`). -/
structure DBPath (x a : ℝ) (ξ Lf Rf : ℝ≥0 → ℝ) : Prop where
  Lmono : Monotone Lf
  Rmono : Monotone Rf
  L0 : Lf 0 = 0
  R0 : Rf 0 = 0
  Lleft : ∀ t : ℝ≥0, ContinuousWithinAt Lf (Iic t) t
  Rright : ∀ t : ℝ≥0, ContinuousWithinAt Rf (Ici t) t
  ξ0 : ξ 0 = 0
  V : ∀ t : ℝ≥0, 0 < t → x + ξ t - Lf t + Rf t ∈ Icc 0 a
  VR : ∀ t : ℝ, 0 ≤ t → x + ξ t.toNNReal - rlim Lf t + Rf t.toNNReal ∈ Icc 0 a
  carL : pathMeasure Lf {t : ℝ | 0 ≤ t ∧ x + ξ t.toNNReal - rlim Lf t + Rf t.toNNReal = a}ᶜ = 0
  carR : pathMeasure Rf {t : ℝ | 0 ≤ t ∧ x + ξ t.toNNReal - rlim Lf t + Rf t.toNNReal = 0}ᶜ = 0

lemma wt_fin {w : WithTop ℝ≥0} {s : ℝ≥0} (h : w ≤ s) : ∃ r : ℝ≥0, w = r := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  exact ⟨r, hr.symm⟩

section DB

variable {x a : ℝ} {ξ Lf Rf : ℝ≥0 → ℝ}

lemma rlimR (h : DBPath x a ξ Lf Rf) {v : ℝ} (hv : 0 ≤ v) : rlim Rf v = Rf v.toNNReal := by
  have := rlim_of_rightCont h.Rmono h.R0 h.Rright v.toNNReal
  rwa [Real.coe_toNNReal _ hv] at this

/-- Per-interval bound: small oscillation of `X` on `[s,t]` forces `L_{t+} - L_{s+} ≤ b`. -/
lemma interval_bound (h : DBPath x a ξ Lf Rf) {b : ℝ} (hb : 0 ≤ b) (hba : 2 * b < a) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hosc : ∀ v : ℝ, s ≤ v → v ≤ t → |ξ v.toNNReal - ξ s.toNNReal| ≤ b) :
    rlim Lf t ≤ rlim Lf s + b := by
  have hmL := (rlim_basic h.Lmono h.L0).1
  set VRf : ℝ → ℝ := fun v => x + ξ v.toNNReal - rlim Lf v + Rf v.toNNReal with hVRf
  have hVs := h.VR s hs
  set F := rlim Lf t - rlim Lf s with hF
  set G := Rf t.toNNReal - Rf s.toNNReal with hG
  set c₁ := VRf s - a + b with hc₁
  set c₂ := b - VRf s with hc₂
  have hG0 : 0 ≤ G := by
    have := h.Rmono (Real.toNNReal_le_toNNReal hst); simp only [hG]; linarith
  -- bound on F
  have hFb : rlim Lf t ≤ rlim Lf s + max 0 (c₁ + G) := by
    apply level h.Lmono h.L0 hs hst (by linarith [le_max_left 0 (c₁ + G)])
    apply measure_mono_null _ h.carL
    intro v ⟨hsv, hvt, hcv⟩
    rintro ⟨-, hva⟩
    have hosc' := hosc v hsv.le hvt
    have hRv : Rf v.toNNReal ≤ Rf t.toNNReal := h.Rmono (Real.toNNReal_le_toNNReal hvt)
    have hab := (abs_le.mp hosc').2
    have hm : c₁ + G ≤ max 0 (c₁ + G) := le_max_right _ _
    simp only [hc₁, hG, hVRf] at hm hab
    linarith
  -- bound on G
  have hGb : rlim Rf t ≤ rlim Rf s + max 0 (c₂ + F) := by
    apply level h.Rmono h.R0 hs hst (by linarith [le_max_left 0 (c₂ + F)])
    apply measure_mono_null _ h.carR
    intro v ⟨hsv, hvt, hcv⟩
    rintro ⟨-, hva⟩
    have hosc' := hosc v hsv.le hvt
    have hab := (abs_le.mp hosc').1
    have hLv : rlim Lf v ≤ rlim Lf t := hmL hvt
    have hm : c₂ + F ≤ max 0 (c₂ + F) := le_max_right _ _
    rw [rlimR h (hs.trans hsv.le)] at hcv
    rw [rlimR h hs] at hcv
    simp only [hc₂, hF, hVRf] at hm hab
    linarith
  rw [rlimR h (hs.trans hst), rlimR h hs] at hGb
  have hc12 : c₁ + c₂ < 0 := by simp only [hc₁, hc₂]; linarith
  have hc1b : c₁ ≤ b := by simp only [hc₁]; linarith [hVs.2]
  have hFle : F ≤ max 0 (c₁ + G) := by simp only [hF]; linarith
  have hGle : G ≤ max 0 (c₂ + F) := by simp only [hG]; linarith
  have : F ≤ b := by
    rcases max_cases 0 (c₂ + F) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · rw [h2] at hGle
      rcases max_cases 0 (c₁ + G) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hFle <;> linarith
    · rw [h2] at hGle
      rcases max_cases 0 (c₁ + G) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hFle <;> linarith
  simp only [hF] at this
  linarith

/-- `dL` has no atoms when `x ≤ a`. -/
lemma no_atom (h : DBPath x a ξ Lf Rf) (hx : x ≤ a) (u : ℝ≥0) : rlim Lf u = Lf u := by
  have hle := (rlim_basic h.Lmono h.L0).2.2.2 u
  by_contra hne
  have hlt : Lf u < rlim Lf u := lt_of_le_of_ne hle (Ne.symm hne)
  obtain ⟨-, -, -, h0, -⟩ := pathMeasure_basic h.Lmono h.L0
  have hpos : 0 < pathMeasure Lf {(u : ℝ)} := by
    rcases eq_zero_or_pos u with hu | hu
    · subst hu
      rw [NNReal.coe_zero, h0, ENNReal.ofReal_pos]
      rw [h.L0] at hlt; exact_mod_cast hlt
    · rw [pm_singleton h.Lmono h.L0, ENNReal.ofReal_pos]
      have : Function.leftLim (rlim Lf) u ≤ Lf u := by
        apply leftLim_rlim_le h.Lmono h.L0
        intro v hv
        have := Monotone.rightLim_le (pe_mono h.Lmono h.L0) hv
        have he : pathExt Lf (u : ℝ) = Lf u := by simp [pathExt]
        unfold rlim; rw [← he]; exact this
      linarith
  have hmem : (u : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ x + ξ t.toNNReal - rlim Lf t + Rf t.toNNReal = a} := by
    by_contra hn
    have : pathMeasure Lf {(u : ℝ)} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr hn) h.carL
    rw [this] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨-, hva⟩ := hmem
  rw [Real.toNNReal_coe] at hva
  rcases eq_zero_or_pos u with hu | hu
  · subst hu
    rw [h.ξ0, h.R0] at hva
    rw [h.L0] at hlt
    simp only [NNReal.coe_zero] at hva hlt
    linarith
  · have := (h.V u hu).2
    linarith

/-- Iteration along a sequence of times with oscillation at most `b` between consecutive terms. -/
lemma seq_rlim (h : DBPath x a ξ Lf Rf) (hx : x ≤ a) {b : ℝ} (hb : 0 ≤ b) (hba : 2 * b < a)
    (σ : ℕ → WithTop ℝ≥0) (hσ0 : σ 0 = 0) (hσm : ∀ k, σ k ≤ σ (k + 1))
    (hosc : ∀ k (s v : ℝ≥0), σ k = s → s ≤ v → (v : WithTop ℝ≥0) < σ (k + 1) →
      |ξ v - ξ s| ≤ b) :
    ∀ k (s : ℝ≥0), σ k = s → rlim Lf s ≤ k * b := by
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [hσ0] at hs
    have : s = 0 := by exact_mod_cast hs.symm
    subst this
    rw [no_atom h hx, h.L0]; simp
  | succ k ih =>
    intro s' hs'
    have hle := hσm k
    rw [hs'] at hle
    obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, σ k = s := wt_fin hle
    have hss' : s ≤ s' := by rw [hs] at hle; exact_mod_cast hle
    have ihs := ih s hs
    rw [no_atom h hx]
    push_cast
    -- interval bound on [s, t] for t < s'
    have hint : ∀ t : ℝ≥0, s ≤ t → t < s' → rlim Lf t ≤ k * b + b := by
      intro t hst hts
      have := interval_bound h hb hba (s := s) (t := t) s.coe_nonneg (by exact_mod_cast hst)
        (by
          intro v hsv hvt
          have hv0 : 0 ≤ v := le_trans s.coe_nonneg hsv
          rw [Real.toNNReal_coe]
          apply hosc k s v.toNNReal hs
          · rw [← Real.toNNReal_coe (r := s)]; exact Real.toNNReal_le_toNNReal hsv
          · rw [hs']
            have : v.toNNReal ≤ t := by
              rw [← Real.toNNReal_coe (r := t)]; exact Real.toNNReal_le_toNNReal hvt
            exact_mod_cast lt_of_le_of_lt this hts)
      linarith
    rcases eq_or_lt_of_le hss' with heq | hlt
    · subst heq
      have := (rlim_basic h.Lmono h.L0).2.2.2 s
      nlinarith
    · have : (𝓝[<] s').NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hlt⟩
      have hc : Tendsto Lf (𝓝[<] s') (𝓝 (Lf s')) :=
        (h.Lleft s').mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
      apply le_of_tendsto hc
      filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
      have := (rlim_basic h.Lmono h.L0).2.2.2 t
      have := hint t ht.1.le ht.2
      linarith

lemma seq_final (h : DBPath x a ξ Lf Rf) (hx : x ≤ a) {b : ℝ} (hb : 0 ≤ b) (hba : 2 * b < a)
    (σ : ℕ → WithTop ℝ≥0) (hσ0 : σ 0 = 0) (hσm : ∀ k, σ k ≤ σ (k + 1))
    (hosc : ∀ k (s v : ℝ≥0), σ k = s → s ≤ v → (v : WithTop ℝ≥0) < σ (k + 1) →
      |ξ v - ξ s| ≤ b) (k : ℕ) (T : ℝ≥0) (h1 : σ k < T) (h2 : (T : WithTop ℝ≥0) ≤ σ (k + 1)) :
    Lf T ≤ (k + 1) * b := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, σ k = s := wt_fin h1.le
  have hsT : s < T := by rw [hs] at h1; exact_mod_cast h1
  have hk := seq_rlim h hx hb hba σ hσ0 hσm hosc k s hs
  rcases eq_or_lt_of_le h2 with heq | hlt
  · have := seq_rlim h hx hb hba σ hσ0 hσm hosc (k + 1) T heq.symm
    have := (rlim_basic h.Lmono h.L0).2.2.2 T
    push_cast at *
    linarith
  · have := interval_bound h hb hba (s := s) (t := T) s.coe_nonneg (by exact_mod_cast hsT.le)
        (by
          intro v hsv hvt
          rw [Real.toNNReal_coe]
          apply hosc k s v.toNNReal hs
          · rw [← Real.toNNReal_coe (r := s)]; exact Real.toNNReal_le_toNNReal hsv
          · have : v.toNNReal ≤ T := by
              rw [← Real.toNNReal_coe (r := T)]; exact Real.toNNReal_le_toNNReal hvt
            exact lt_of_le_of_lt (by exact_mod_cast this) hlt)
    have := (rlim_basic h.Lmono h.L0).2.2.2 T
    linarith

/-- `L_T ≤ b · #{k : σ_k < T}` in `ℝ≥0∞`. -/
lemma count_bound (h : DBPath x a ξ Lf Rf) (hx : x ≤ a) {b : ℝ} (hb : 0 < b) (hba : 2 * b < a)
    (σ : ℕ → WithTop ℝ≥0) (hσ0 : σ 0 = 0) (hσm : ∀ k, σ k ≤ σ (k + 1))
    (hosc : ∀ k (s v : ℝ≥0), σ k = s → s ≤ v → (v : WithTop ℝ≥0) < σ (k + 1) →
      |ξ v - ξ s| ≤ b) (T : ℝ≥0) :
    ENNReal.ofReal (Lf T) ≤
      ENNReal.ofReal b * ∑' k, (if σ k < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) := by
  by_cases hall : ∀ k, σ k < (T : WithTop ℝ≥0)
  · have : ∑' k, (if σ k < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) = ⊤ := by
      simp only [hall, if_true]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [this, ENNReal.mul_top (by simpa using hb)]
    exact le_top
  · push Not at hall
    classical
    let k₀ := Nat.find hall
    have hk₀ : (T : WithTop ℝ≥0) ≤ σ k₀ := Nat.find_spec hall
    have hmin : ∀ j < k₀, σ j < (T : WithTop ℝ≥0) := fun j hj => by
      have := Nat.find_min hall hj
      push Not at this
      exact this
    rcases Nat.eq_zero_or_eq_succ_pred k₀ with h0 | hsucc
    · rw [h0, hσ0] at hk₀
      have : T = 0 := by exact_mod_cast le_antisymm hk₀ bot_le
      subst this
      rw [h.L0, ENNReal.ofReal_zero]
      exact bot_le
    · set j := k₀.pred
      have hj1 : σ j < T := hmin j (by omega)
      have hj2 : (T : WithTop ℝ≥0) ≤ σ (j + 1) := by
        have : j + 1 = k₀ := hsucc.symm
        rw [this]; exact hk₀
      have hL := seq_final h hx hb.le hba σ hσ0 hσm hosc j T hj1 hj2
      have hsum : ((j + 1 : ℕ) : ℝ≥0∞) ≤
          ∑' k, (if σ k < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) := by
        calc ((j + 1 : ℕ) : ℝ≥0∞) = ∑ k ∈ Finset.range (j + 1),
              (if σ k < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) := by
              rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
              · simp
              · intro k hk
                rw [if_pos (hmin k (by rw [Finset.mem_range] at hk; omega))]
          _ ≤ _ := ENNReal.sum_le_tsum _
      calc ENNReal.ofReal (Lf T) ≤ ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * b) := by
            apply ENNReal.ofReal_le_ofReal; push_cast; linarith
        _ = ENNReal.ofReal b * ((j + 1 : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]
        _ ≤ _ := mul_le_mul_right hsum _

end DB

/-! ## Oscillation times -/

/-- rational times -/
noncomputable def tq (q : ℚ) : ℝ≥0 := Real.toNNReal q

/-- first rational time `> 0` where `|f| > b` -/
noncomputable def thetaE (b : ℝ) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < q ∧ b < |f (tq q)| then ((tq q : ℝ≥0) : ℝ≥0∞) else ⊤

/-- `e^{-θ_b(f)}` (`0` if `θ_b(f) = ∞`) -/
noncomputable def Zf (b : ℝ) (f : ℝ≥0 → ℝ) : ℝ :=
  if thetaE b f = ⊤ then 0 else Real.exp (-(thetaE b f).toReal)

lemma thetaE_measurable (b : ℝ) : Measurable (thetaE b) := by
  apply Measurable.iInf
  intro q
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hq : 0 < q
  · simp only [hq, true_and]
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply _))
  · simp only [hq, false_and, setOf_false]
    exact MeasurableSet.empty

lemma Zf_measurable (b : ℝ) : Measurable (Zf b) := by
  unfold Zf
  refine Measurable.ite ((thetaE_measurable b) (measurableSet_singleton ⊤)) measurable_const ?_
  exact Real.measurable_exp.comp (thetaE_measurable b).ennreal_toReal.neg

lemma Zf_nonneg (b : ℝ) (f : ℝ≥0 → ℝ) : 0 ≤ Zf b f := by
  unfold Zf; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

lemma Zf_le_one (b : ℝ) (f : ℝ≥0 → ℝ) : Zf b f ≤ 1 := by
  unfold Zf; split_ifs
  · exact zero_le_one
  · rw [Real.exp_le_one_iff]; simp

lemma theta_le {b : ℝ} {f : ℝ≥0 → ℝ} {t : ℝ≥0} (hb : 0 ≤ b) (hf0 : f 0 = 0)
    (hrc : ContinuousWithinAt f (Ici t) t) (hbt : b < |f t|) : thetaE b f ≤ (t : ℝ≥0∞) := by
  have ht : 0 < t := by
    rcases eq_zero_or_pos t with h | h
    · subst h; rw [hf0, abs_zero] at hbt; linarith
    · exact h
  have hev : f ⁻¹' {y | b < |y|} ∈ 𝓝[≥] t :=
    hrc.preimage_mem_nhdsWithin ((isOpen_lt continuous_const continuous_abs).mem_nhds hbt)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hu' : (t : ℝ) < u := by exact_mod_cast hu
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hu' (by linarith : (t : ℝ) < t + ε))
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hq0' : (0 : ℝ) < q := by linarith
  have hq0 : 0 < q := by exact_mod_cast hq0'
  have htq : ((tq q : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0'.le
  have hmem : tq q ∈ Ico t u := by
    constructor
    · rw [← NNReal.coe_le_coe, htq]; linarith
    · rw [← NNReal.coe_lt_coe, htq]; exact lt_of_lt_of_le hq2 (min_le_left _ _)
  have hb' : b < |f (tq q)| := hsub hmem
  calc thetaE b f ≤ ((tq q : ℝ≥0) : ℝ≥0∞) := iInf_le_of_le q (by rw [if_pos ⟨hq0, hb'⟩])
    _ ≤ (t : ℝ≥0∞) + ε := by
      rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, htq]
      push_cast
      linarith [min_le_right (u : ℝ) (t + ε)]

lemma Zf_lt_one {b : ℝ} {f : ℝ≥0 → ℝ} (hb : 0 < b) (hf0 : f 0 = 0)
    (hrc : ContinuousWithinAt f (Ici 0) 0) : Zf b f < 1 := by
  have hev : f ⁻¹' {y | |y| < b} ∈ 𝓝[≥] (0 : ℝ≥0) :=
    hrc.preimage_mem_nhdsWithin ((isOpen_lt continuous_abs continuous_const).mem_nhds
      (by simpa [hf0] using hb))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
  have hθ : ((u : ℝ≥0) : ℝ≥0∞) ≤ thetaE b f := by
    apply le_iInf
    intro q
    split_ifs with hc
    · rw [ENNReal.coe_le_coe]
      by_contra hlt
      push Not at hlt
      have := hsub ⟨bot_le, hlt⟩
      simp only [mem_preimage, mem_setOf_eq] at this
      linarith [hc.2]
    · exact le_top
  unfold Zf
  split_ifs with htop
  · exact zero_lt_one
  · have hpos : 0 < (thetaE b f).toReal := by
      apply ENNReal.toReal_pos _ htop
      intro h0
      rw [h0] at hθ
      have : (u : ℝ≥0∞) = 0 := le_antisymm hθ bot_le
      simp only [ENNReal.coe_eq_zero] at this
      rw [this] at hu
      exact lt_irrefl _ (mem_Ioi.mp hu)
    calc Real.exp (-(thetaE b f).toReal) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero

section Osc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- the path after time `s`, restarted at `0` -/
noncomputable def shiftP (Y : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0 → ℝ :=
  fun t => Y (s + t) ω - Y s ω

/-- oscillation times: `σ_0 = 0`, `σ_{k+1} = σ_k + θ_b(X_{σ_k + ·} - X_{σ_k})` -/
noncomputable def oscT (Y : ℝ≥0 → Ω → ℝ) (b : ℝ) : ℕ → Ω → WithTop ℝ≥0
  | 0 => fun _ => 0
  | k + 1 => fun ω =>
    if oscT Y b k ω = ⊤ then ⊤ else
      if thetaE b (shiftP Y (oscT Y b k ω).untopA ω) = ⊤ then ⊤ else
        (((oscT Y b k ω).untopA + (thetaE b (shiftP Y (oscT Y b k ω).untopA ω)).toNNReal : ℝ≥0) :
          WithTop ℝ≥0)

variable {Y : ℝ≥0 → Ω → ℝ} {b : ℝ}

lemma osc_top {k : ℕ} {ω : Ω} (h : oscT Y b k ω = ⊤) : oscT Y b (k + 1) ω = ⊤ := by
  simp [oscT, h]

lemma untopA_coe' (r : ℝ≥0) : (r : WithTop ℝ≥0).untopA = r := rfl

lemma wt_cases (w : WithTop ℝ≥0) : w = ⊤ ∨ ∃ s : ℝ≥0, w = s := by
  by_cases h : w = ⊤
  · exact Or.inl h
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
    exact Or.inr ⟨r, hr.symm⟩

lemma osc_coe {k : ℕ} {ω : Ω} {s : ℝ≥0} (h : oscT Y b k ω = s) :
    oscT Y b (k + 1) ω = if thetaE b (shiftP Y s ω) = ⊤ then ⊤ else
      ((s + (thetaE b (shiftP Y s ω)).toNNReal : ℝ≥0) : WithTop ℝ≥0) := by
  simp only [oscT, h, WithTop.coe_ne_top, if_false, untopA_coe']

lemma osc_mono (k : ℕ) (ω : Ω) : oscT Y b k ω ≤ oscT Y b (k + 1) ω := by
  rcases wt_cases (oscT Y b k ω) with h | ⟨s, h⟩
  · rw [osc_top h, h]
  · rw [osc_coe h, h]
    split_ifs
    · exact le_top
    · exact WithTop.coe_le_coe.mpr le_self_add

lemma osc_prop {ω : Ω} (hrc : ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t) (hb : 0 ≤ b)
    {k : ℕ} {s v : ℝ≥0} (hs : oscT Y b k ω = s) (hsv : s ≤ v)
    (hv : (v : WithTop ℝ≥0) < oscT Y b (k + 1) ω) : |Y v ω - Y s ω| ≤ b := by
  by_contra hcon
  push Not at hcon
  set f := shiftP Y s ω with hfdef
  set t := v - s with htdef
  have hst : s + t = v := add_tsub_cancel_of_le hsv
  have hft : f t = Y v ω - Y s ω := by simp only [hfdef, shiftP, hst]
  have hf0 : f 0 = 0 := by simp [hfdef, shiftP]
  have hrcf : ContinuousWithinAt f (Ici t) t := by
    have h1 : ContinuousWithinAt (fun u : ℝ≥0 => Y (s + u) ω) (Ici t) t := by
      have hc := hrc (s + t)
      refine ContinuousWithinAt.comp (f := fun u : ℝ≥0 => s + u) (g := fun r => Y r ω) hc
        (continuous_const.add continuous_id).continuousWithinAt ?_
      intro u hu
      simp only [mem_Ici] at hu ⊢
      exact add_le_add (le_refl s) hu
    exact h1.sub continuousWithinAt_const
  have hθ := theta_le hb hf0 hrcf (by rw [hft]; exact hcon)
  rw [osc_coe hs] at hv
  have hne : thetaE b f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hθ
  rw [if_neg hne] at hv
  have hle : (thetaE b f).toNNReal ≤ t := by
    have := (ENNReal.toNNReal_le_toNNReal hne ENNReal.coe_ne_top).mpr hθ
    simpa using this
  have h1 : s + (thetaE b f).toNNReal ≤ v := by
    calc s + (thetaE b f).toNNReal ≤ s + t := add_le_add (le_refl s) hle
      _ = v := hst
  have hv' : v < s + (thetaE b f).toNNReal := by exact_mod_cast hv
  exact absurd hv' (not_lt.mpr h1)

lemma isStoppingTime_add_const {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (c : ℝ≥0) : IsStoppingTime 𝓕 (fun ω => τ ω + c) := by
  intro j
  by_cases hcj : c ≤ j
  · have : {ω | τ ω + c ≤ j} = {ω | τ ω ≤ ((j - c : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_setOf_eq]
      rcases wt_cases (τ ω) with h | ⟨r, h⟩
      · rw [h, WithTop.top_add]
        refine iff_of_false (fun h' => WithTop.coe_ne_top (top_le_iff.mp h')) ?_
        intro h'
        exact WithTop.coe_ne_top (top_le_iff.mp h')
      · rw [h]
        norm_cast
        exact (le_tsub_iff_right hcj).symm
    rw [this]
    exact 𝓕.mono tsub_le_self _ (hτ (j - c))
  · have : {ω | τ ω + c ≤ j} = ∅ := by
      ext ω
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      rcases wt_cases (τ ω) with h | ⟨r, h⟩
      · rw [h, WithTop.top_add]
        exact fun h' => WithTop.coe_ne_top (top_le_iff.mp h')
      · rw [h]
        norm_cast
        intro h
        exact hcj (le_trans le_add_self h)
    rw [this]
    exact @MeasurableSet.empty _ (𝓕 j)

lemma osc_stopping {𝓕 : Filtration ℝ≥0 mΩ} (hprog : IsStronglyProgressive 𝓕 Y)
    [𝓕.IsRightContinuous] (b : ℝ) : ∀ k, IsStoppingTime 𝓕 (oscT Y b k)
  | 0 => isStoppingTime_const 𝓕 0
  | k + 1 => by
    have hk := osc_stopping hprog b k
    apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
    intro i
    have heq : {ω | oscT Y b (k + 1) ω < i} = ⋃ q : ℚ, ({ω | oscT Y b k ω + (tq q) < i} ∩
        {ω | 0 < q ∧ b < |stoppedValue Y (fun ω => min (oscT Y b k ω + tq q) i) ω -
          stoppedValue Y (fun ω => min (oscT Y b k ω) i) ω|}) := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
      rcases wt_cases (oscT Y b k ω) with hω | ⟨s, hω⟩
      · rw [osc_top hω]
        constructor
        · intro h; exact absurd h not_top_lt
        · rintro ⟨q, h1, -⟩
          rw [hω, WithTop.top_add] at h1
          exact absurd h1 not_top_lt
      · rw [osc_coe hω, hω]
        constructor
        · intro h
          have hne : thetaE b (shiftP Y s ω) ≠ ⊤ := by
            intro ht; rw [if_pos ht] at h; exact absurd h not_top_lt
          rw [if_neg hne] at h
          have h' : s + (thetaE b (shiftP Y s ω)).toNNReal < i := by exact_mod_cast h
          have hsi : s ≤ i := le_trans le_self_add h'.le
          have hθlt : thetaE b (shiftP Y s ω) < ((i - s : ℝ≥0) : ℝ≥0∞) := by
            rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_lt_coe]
            exact lt_tsub_iff_left.mpr h'
          obtain ⟨q, hq⟩ := iInf_lt_iff.mp hθlt
          split_ifs at hq with hc
          · have hq' : tq q < i - s := by exact_mod_cast hq
            have hlt : s + tq q < i := lt_tsub_iff_left.mp hq'
            refine ⟨q, by exact_mod_cast hlt, hc.1, ?_⟩
            simp only [stoppedValue]
            rw [hω, min_eq_left (by exact_mod_cast hlt.le), min_eq_left (by exact_mod_cast hsi)]
            have : ((s : WithTop ℝ≥0) + (tq q : WithTop ℝ≥0)) = ((s + tq q : ℝ≥0) : WithTop ℝ≥0) := by
              norm_cast
            rw [this, untopA_coe', untopA_coe']
            exact hc.2
          · exact absurd hq not_top_lt
        · rintro ⟨q, h1, hq0, h2⟩
          have hlt : s + tq q < i := by exact_mod_cast h1
          have hsi : s ≤ i := le_trans le_self_add hlt.le
          simp only [stoppedValue] at h2
          rw [hω, min_eq_left (by exact_mod_cast hlt.le), min_eq_left (by exact_mod_cast hsi)] at h2
          have : ((s : WithTop ℝ≥0) + (tq q : WithTop ℝ≥0)) = ((s + tq q : ℝ≥0) : WithTop ℝ≥0) := by
            norm_cast
          rw [this, untopA_coe', untopA_coe'] at h2
          have hθ : thetaE b (shiftP Y s ω) ≤ ((tq q : ℝ≥0) : ℝ≥0∞) :=
            iInf_le_of_le q (by rw [if_pos ⟨hq0, h2⟩])
          have hne : thetaE b (shiftP Y s ω) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hθ
          rw [if_neg hne]
          have hle : (thetaE b (shiftP Y s ω)).toNNReal ≤ tq q := by
            have := (ENNReal.toNNReal_le_toNNReal hne ENNReal.coe_ne_top).mpr hθ
            simpa using this
          exact_mod_cast lt_of_le_of_lt (add_le_add (le_refl s) hle) hlt
    rw [heq]
    refine MeasurableSet.iUnion fun q => ?_
    have h1 := isStoppingTime_add_const hk (tq q)
    refine (h1.measurableSet_lt i).inter ?_
    have m1 := (stronglyMeasurable_stoppedValue_of_le hprog (h1.min_const i)
      (fun ω => min_le_right _ _)).measurable
    have m2 := (stronglyMeasurable_stoppedValue_of_le hprog (hk.min_const i)
      (fun ω => min_le_right _ _)).measurable
    by_cases hq : 0 < q
    · simp only [hq, true_and]
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (m1.sub m2))
    · simp only [hq, false_and, setOf_false]
      exact @MeasurableSet.empty _ (𝓕 i)

end Osc

section Prob

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

lemma coe_untopA_of_ne_top {w : WithTop ℝ≥0} (h : w ≠ ⊤) :
    ((w.untopA : ℝ≥0) : WithTop ℝ≥0) = w := by
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp h
  rfl

/-- `E #{k : σ_k < T} < ∞` (strong Markov at `σ_k ∧ T`). -/
theorem expected_count (L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous] {b : ℝ} (hb : 0 < b) (T : ℝ≥0) :
    ∫⁻ ω, ∑' k, (if oscT L.X b k ω < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) ∂P < ⊤ := by
  have hprog := AvramDividend.Classical.tauceti_original_levy_stronglyProgressive L
  have hσ := osc_stopping (Y := L.X) hprog b
  set τ : ℕ → Ω → ℝ≥0 := fun k ω => (min (oscT L.X b k ω) (T : WithTop ℝ≥0)).untopA with hτdef
  have hτc : ∀ k ω, ((τ k ω : ℝ≥0) : WithTop ℝ≥0) = min (oscT L.X b k ω) T := fun k ω =>
    coe_untopA_of_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
  have hτst : ∀ k, IsStoppingTime 𝓕 (fun ω => ((τ k ω : ℝ≥0) : WithTop ℝ≥0)) := by
    intro k
    have : (fun ω => ((τ k ω : ℝ≥0) : WithTop ℝ≥0)) = fun ω => min (oscT L.X b k ω) T :=
      funext (hτc k)
    rw [this]; exact (hσ k).min_const T
  have hτ : ∀ k, ∀ s : ℝ≥0, MeasurableSet[𝓕.rightCont s] {ω | τ k ω ≤ s} := by
    intro k s
    have h := hτst k s
    simp only [WithTop.coe_le_coe] at h
    exact 𝓕.le_rightCont s _ h
  set p : ℝ := ∫ ω, Zf b (fun t => L.X t ω) ∂P with hpdef
  have hpath : Measurable (fun ω => fun t : ℝ≥0 => L.X t ω) :=
    measurable_pi_lambda _ (fun t => (L.adapted t).mono (𝓕.le t) le_rfl)
  have hZpath : Integrable (fun ω => Zf b (fun t => L.X t ω)) P := by
    refine Integrable.of_bound ((Zf_measurable b).comp hpath).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Zf_nonneg _ _)]; exact Zf_le_one _ _
  have hp0 : 0 ≤ p := integral_nonneg fun ω => Zf_nonneg _ _
  have hp1 : p < 1 := by
    have hnn : 0 ≤ fun ω => 1 - Zf b (fun t => L.X t ω) := fun ω => by
      simp only [Pi.zero_apply]; linarith [Zf_le_one b (fun t => L.X t ω)]
    have hpos : 0 < ∫ ω, (1 - Zf b (fun t => L.X t ω)) ∂P := by
      rw [integral_pos_iff_support_of_nonneg hnn ((integrable_const 1).sub hZpath)]
      have : Function.support (fun ω => 1 - Zf b (fun t => L.X t ω)) = univ := by
        ext ω
        simp only [Function.mem_support, mem_univ, iff_true]
        have := Zf_lt_one hb (L.X_zero ω) (L.rightCont ω 0)
        exact (sub_pos.mpr this).ne'
      rw [this, measure_univ]; exact zero_lt_one
    rw [integral_sub (integrable_const 1) hZpath] at hpos
    have h1 : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
    rw [h1] at hpos
    linarith
  set G : ℕ → Ω → ℝ := fun k ω =>
    if oscT L.X b k ω < (T : WithTop ℝ≥0) then Real.exp (-(τ k ω : ℝ)) else 0 with hGdef
  have hG0 : ∀ k ω, 0 ≤ G k ω := fun k ω => by
    simp only [hGdef]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hG1 : ∀ k ω, G k ω ≤ 1 := fun k ω => by
    simp only [hGdef]; split_ifs
    · rw [Real.exp_le_one_iff]; simp
    · exact zero_le_one
  have hiff : ∀ k ω, oscT L.X b k ω < (T : WithTop ℝ≥0) ↔ τ k ω < T := by
    intro k ω
    have h1 : ((τ k ω : ℝ≥0) : WithTop ℝ≥0) < T ↔ τ k ω < T := WithTop.coe_lt_coe
    rw [← h1, hτc, min_lt_iff]
    simp only [lt_self_iff_false, or_false]
  have hGm : ∀ k, StronglyMeasurable[(AvramDividend.Classical.isStoppingTime_withTop_of_le_events (τ k)
      (hτ k)).measurableSpace] (G k) := by
    intro k
    set hst := AvramDividend.Classical.isStoppingTime_withTop_of_le_events (τ k) (hτ k)
    let _ : MeasurableSpace Ω := hst.measurableSpace
    have hm : Measurable (fun ω => (τ k ω : ℝ)) := by
      refine measurable_of_Iic fun x => ?_
      by_cases hx : 0 ≤ x
      · have : (fun ω => (τ k ω : ℝ)) ⁻¹' Iic x =
            {ω | ((τ k ω : ℝ≥0) : WithTop ℝ≥0) ≤ ((x.toNNReal : ℝ≥0) : WithTop ℝ≥0)} := by
          ext ω
          simp only [mem_preimage, mem_Iic, mem_setOf_eq, WithTop.coe_le_coe]
          exact (Real.le_toNNReal_iff_coe_le hx).symm
        rw [this]; exact hst.measurableSet_le' _
      · have : (fun ω => (τ k ω : ℝ)) ⁻¹' Iic x = ∅ := by
          ext ω
          simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
          exact lt_of_lt_of_le (not_le.mp hx) (τ k ω).coe_nonneg
        rw [this]; exact MeasurableSet.empty
    have hGeq : G k = fun ω => if (τ k ω : ℝ) < T then Real.exp (-(τ k ω : ℝ)) else 0 := by
      funext ω
      simp only [hGdef]
      by_cases h : τ k ω < T
      · rw [if_pos ((hiff k ω).mpr h), if_pos (by exact_mod_cast h)]
      · rw [if_neg (mt (hiff k ω).mp h), if_neg (by exact_mod_cast h)]
    rw [hGeq]
    refine Measurable.stronglyMeasurable ?_
    exact Measurable.ite (measurableSet_lt hm measurable_const)
      (Real.measurable_exp.comp hm.neg) measurable_const
  have hmle : ∀ k, (AvramDividend.Classical.isStoppingTime_withTop_of_le_events (τ k) (hτ k)).measurableSpace ≤ mΩ :=
    fun k => (AvramDividend.Classical.isStoppingTime_withTop_of_le_events (τ k) (hτ k)).measurableSpace_le
  have hGmeas : ∀ k, Measurable (G k) := fun k => ((hGm k).mono (hmle k)).measurable
  have hGint : ∀ k, Integrable (G k) P := fun k =>
    Integrable.of_bound (hGmeas k).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG0 k ω)]; exact hG1 k ω)
  set Zs : ℕ → Ω → ℝ := fun k ω => Zf b (shiftP L.X (τ k ω) ω) with hZsdef
  have hZsm : ∀ k, Measurable (Zs k) := fun k =>
    (Zf_measurable b).comp
      (AvramDividend.Classical.levy_finiteStopping_stoppedFuturePath_measurable L (τ k) (hτst k))
  have hZsint : ∀ k, Integrable (Zs k) P := fun k =>
    Integrable.of_bound (hZsm k).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Zf_nonneg _ _)]; exact Zf_le_one _ _)
  have hstep : ∀ k, ∀ ω, G (k + 1) ω ≤ G k ω * Zs k ω := by
    intro k ω
    by_cases h : oscT L.X b (k + 1) ω < (T : WithTop ℝ≥0)
    · have hk : oscT L.X b k ω < (T : WithTop ℝ≥0) := lt_of_le_of_lt (osc_mono k ω) h
      obtain ⟨s, hs⟩ := wt_fin hk.le
      have hτk : τ k ω = s := by
        have := hτc k ω
        rw [hs, min_eq_left (by rw [← hs]; exact hk.le)] at this
        exact_mod_cast this
      have h' := h
      rw [osc_coe hs] at h'
      have hne : thetaE b (shiftP L.X s ω) ≠ ⊤ := by
        intro ht; rw [if_pos ht] at h'; exact absurd h' not_top_lt
      have hk1 : oscT L.X b (k + 1) ω =
          ((s + (thetaE b (shiftP L.X s ω)).toNNReal : ℝ≥0) : WithTop ℝ≥0) := by
        rw [osc_coe hs, if_neg hne]
      have hτk1 : τ (k + 1) ω = s + (thetaE b (shiftP L.X s ω)).toNNReal := by
        have := hτc (k + 1) ω
        rw [hk1, min_eq_left (by rw [← hk1]; exact h.le)] at this
        exact_mod_cast this
      simp only [hGdef, hZsdef, if_pos h, if_pos hk, hτk, hτk1, Zf, if_neg hne]
      rw [← Real.exp_add]
      apply le_of_eq
      congr 1
      push_cast
      ring
    · simp only [hGdef, if_neg h]
      exact mul_nonneg (hG0 k ω) (Zf_nonneg _ _)
  have hint_step : ∀ k, ∫ ω, G (k + 1) ω ∂P ≤ p * ∫ ω, G k ω ∂P := by
    intro k
    have hSM : P[Zs k | (AvramDividend.Classical.isStoppingTime_withTop_of_le_events (τ k) (hτ k)).measurableSpace]
        =ᵐ[P] fun _ => p :=
      AvramDividend.Classical.avram_wave6_03_original_rightCont_stopped_full_future_conditional_strong_markov
        L (τ k) (hτ k) (Zf b) (Zf_measurable b) (hZsint k)
    have hprod : Integrable (G k * Zs k) P :=
      Integrable.of_bound ((hGmeas k).mul (hZsm k)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG0 k ω),
            hZsdef, abs_of_nonneg (Zf_nonneg _ _)]
          exact mul_le_one₀ (hG1 k ω) (Zf_nonneg _ _) (Zf_le_one _ _))
    have h1 : ∫ ω, G (k + 1) ω ∂P ≤ ∫ ω, (G k * Zs k) ω ∂P :=
      integral_mono (hGint _) hprod (fun ω => hstep k ω)
    have h2 : ∫ ω, (G k * Zs k) ω ∂P = ∫ ω, G k ω * p ∂P := by
      rw [← integral_condExp (hmle k) (f := G k * Zs k)]
      apply integral_congr_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hGm k) hprod (hZsint k), hSM]
        with ω hω1 hω2
      rw [hω1, Pi.mul_apply, hω2]
    rw [h2, integral_mul_const] at h1
    linarith [mul_comm p (∫ ω, G k ω ∂P)]
  have hu : ∀ k, ∫ ω, G k ω ∂P ≤ p ^ k := by
    intro k
    induction k with
    | zero =>
      have := integral_mono (hGint 0) (integrable_const (1 : ℝ)) (hG1 0)
      simpa using this
    | succ k ih =>
      calc ∫ ω, G (k + 1) ω ∂P ≤ p * ∫ ω, G k ω ∂P := hint_step k
        _ ≤ p * p ^ k := mul_le_mul_of_nonneg_left ih hp0
        _ = p ^ (k + 1) := by ring
  have hind_meas : ∀ k, MeasurableSet {ω | oscT L.X b k ω < (T : WithTop ℝ≥0)} := fun k =>
    𝓕.le T _ ((hσ k).measurableSet_lt T)
  have hpt : ∀ k ω, (if oscT L.X b k ω < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (Real.exp T * G k ω) := by
    intro k ω
    split_ifs with h
    · simp only [hGdef, if_pos h]
      rw [← Real.exp_add, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply Real.one_le_exp
      have : (τ k ω : ℝ) < T := by exact_mod_cast (hiff k ω).mp h
      linarith
    · exact bot_le
  calc ∫⁻ ω, ∑' k, (if oscT L.X b k ω < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) ∂P
      = ∑' k, ∫⁻ ω, (if oscT L.X b k ω < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) ∂P :=
        lintegral_tsum (fun k =>
          (Measurable.ite (hind_meas k) measurable_const measurable_const).aemeasurable)
    _ ≤ ∑' k, ENNReal.ofReal (Real.exp T * p ^ k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        calc ∫⁻ ω, (if oscT L.X b k ω < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp T * G k ω) ∂P := lintegral_mono (hpt k)
          _ = ENNReal.ofReal (∫ ω, Real.exp T * G k ω ∂P) :=
              (ofReal_integral_eq_lintegral_ofReal ((hGint k).const_mul _)
                (Eventually.of_forall fun ω => mul_nonneg (Real.exp_pos _).le (hG0 k ω))).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by
              rw [integral_const_mul]
              exact mul_le_mul_of_nonneg_left (hu k) (Real.exp_pos _).le)
    _ = ENNReal.ofReal (Real.exp T) * ∑' k, ENNReal.ofReal p ^ k := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext k
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow hp0]
    _ < ⊤ := by
        rw [ENNReal.tsum_geometric]
        apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        rw [lt_top_iff_ne_top, ENNReal.inv_ne_top]
        have : ENNReal.ofReal p < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hp1
        exact (tsub_pos_of_lt this).ne'

end Prob

end AvramDividend.BailOut.T1.FinAux

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem db_integrable_core (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc 0 a) {π : Policy Ω} (hπ : IsDoubleBarrier Lv a x π)
    (T : ℝ≥0) :
    Integrable (π.L T) P ∧ Integrable (π.R T) P := by
  obtain ⟨L, -, -, -, hXeq, -, -, -, hstd, -⟩ := classical_bridge Lv
  haveI : 𝓕.IsRightContinuous := Lv.filtration_right_continuous
  obtain ⟨hpol, hae⟩ := hπ
  obtain ⟨hLm, hRm, hL0, hR0, hLl, hRr, hadL, hadR⟩ := hpol
  set b : ℝ := a / 4 with hbdef
  have hb : 0 < b := by positivity
  have hba : 2 * b < a := by rw [hbdef]; linarith
  have hE := FinAux.expected_count L hb T
  have hbound : ∀ᵐ ω ∂P, ENNReal.ofReal (π.L T ω) ≤ ENNReal.ofReal b *
      ∑' k, (if FinAux.oscT L.X b k ω < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) := by
    filter_upwards [hae, hXeq] with ω hω hx'
    obtain ⟨hV, hVR, hcL, hcR, -⟩ := hω
    have hD : FinAux.DBPath x a (fun t => L.X t ω) (fun t => π.L t ω) (fun t => π.R t ω) :=
      { Lmono := hLm ω, Rmono := hRm ω, L0 := hL0 ω, R0 := hR0 ω, Lleft := hLl ω,
        Rright := hRr ω, ξ0 := L.X_zero ω,
        V := fun t ht => by simpa [controlled, hx'] using hV t ht,
        VR := fun t ht => by simpa [controlledRight, hx', VF.rlim] using hVR t ht,
        carL := by simpa [controlledRight, hx', VF.rlim] using hcL,
        carR := by simpa [controlledRight, hx', VF.rlim] using hcR }
    exact FinAux.count_bound hD hx.2 hb hba (fun k => FinAux.oscT L.X b k ω) rfl
      (fun k => FinAux.osc_mono k ω)
      (fun k s v hs hsv hv => FinAux.osc_prop (L.rightCont ω) hb.le hs hsv hv) T
  have hLmeas : Measurable (π.L T) := (hadL T).mono (𝓕.le T) le_rfl
  have hLnn : ∀ ω, 0 ≤ π.L T ω := fun ω => by rw [← hL0 ω]; exact hLm ω bot_le
  have hLint : Integrable (π.L T) P := by
    refine ⟨hLmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hLnn)]
    calc ∫⁻ ω, ENNReal.ofReal (π.L T ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal b *
          ∑' k, (if FinAux.oscT L.X b k ω < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) ∂P :=
          lintegral_mono_ae hbound
      _ = ENNReal.ofReal b * ∫⁻ ω,
          ∑' k, (if FinAux.oscT L.X b k ω < (T : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE
  refine ⟨hLint, ?_⟩
  have hRmeas : Measurable (π.R T) := (hadR T).mono (𝓕.le T) le_rfl
  rcases eq_zero_or_pos T with hT | hT
  · subst hT
    have : π.R 0 = fun _ => 0 := funext hR0
    rw [this]; exact integrable_zero _ _ _
  · have hXint : Integrable (Lv.X T) P :=
      (AvramDividend.Classical.avram_ja18_standing_X_integrable_fixedtime L (hstd hL) T).congr
        (hXeq.mono fun ω h => h T)
    refine Integrable.mono' (((hLint.abs.add (integrable_const |x|)).add hXint.abs).add
      (integrable_const a)) hRmeas.aestronglyMeasurable ?_
    filter_upwards [hae] with ω hω
    have hV := hω.1 T hT
    simp only [controlled, mem_Icc] at hV
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (π.L T ω), le_abs_self (π.L T ω), neg_abs_le (π.L T ω),
      le_abs_self x, neg_abs_le x, le_abs_self (Lv.X T ω), neg_abs_le (Lv.X T ω)]

end AvramDividend.BailOut.T1



open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

open AvramDividend.BailOut AvramDividend.BailOut.VF AvramDividend.BailOut.T1 in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc 0 a) {π : Policy Ω} (hπ : IsDoubleBarrier Lv a x π)
    (T : ℝ≥0) :
    Integrable (π.L T) P ∧ Integrable (π.R T) P := by
  apply AvramDividend.BailOut.T1.db_integrable_core <;> assumption

