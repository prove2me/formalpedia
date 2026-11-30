-- Prove2me | solution 1 for AvramDividend.BailOut.bailout_verification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:10:41.267318+00:00
-- url     : https://prove2.me/submissions/3247b32c-f6f5-45fa-8e38-d2ba2be66d6b

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem
import Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
import Theorems.hex_ec.hex_bf.Thm_AvramDividend_Classical_avram_ja18_standing_X_integrable_fixedtime


/-!
# VF interface: shared definitions for the Itô-free verification theorem (bail-out problem)

Only definitions live here (no theorems); module files `Solutions/VF_*.lean` import this file.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VF

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- exponential sum `∑_{k=0}^N a_k e^{k y}` -/
noncomputable def expSum {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), a k * Real.exp ((k : ℕ) * y)

/-- `(Γ - q)` applied to an exponential sum, via the Laplace exponent of the triplet:
`∑_k a_k (ψ(k) - q) e^{k y}` -/
noncomputable def expSumL (T : LevyTriplet) (q : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) * Real.exp ((k : ℕ) * y)

/-- affine function plus exponential sum: `α y + β + ∑_k a_k e^{k y}` -/
noncomputable def affExp (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  α * y + β + expSum a y

/-- extension of `g` beyond `M` by an affine function of slope `s` -/
noncomputable def linExt (g : ℝ → ℝ) (M s : ℝ) (y : ℝ) : ℝ :=
  if y ≤ M then g y else g M + s * (y - M)

/-- the right-continuous version `A_{t+}` of a path `A : ℝ≥0 → ℝ` (extended by `0` on `t < 0`) -/
noncomputable def rlim (A : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  Function.rightLim (pathExt A) t

/-- discounted Stieltjes integral of `A` over a set `s ⊆ ℝ`: `∫_s e^{-qt} dA_t ∈ [0, ∞]` -/
noncomputable def discOn (q : ℝ) (A : ℝ≥0 → ℝ) (s : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ t in s, ENNReal.ofReal (Real.exp (-q * t)) ∂(pathMeasure A)

/-- generic constant bounding the generator by the `C²`-size of a function -/
noncomputable def genConst (T : LevyTriplet) : ℝ :=
  T.σ ^ 2 / 2 + |T.c| + 3 * (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν).toReal

/-- the one-step property used in the time-grid telescoping: for short steps `[s,t]`, indicator
`V` and position `Z ∈ [0, C]` known at time `s`,
`e^{-q(t-s)} E[V G(Z + X_t - X_s)] - E[V g(Z)] ≤ 2 ε (t - s)`. -/
def StepProp (Lv : SpectrallyNegativeLevy P 𝓕) (q C ε : ℝ) (g G : ℝ → ℝ) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (s t : ℝ≥0), s < t → (t : ℝ) - s < h₀ →
    ∀ (V Z : Ω → ℝ), Measurable[𝓕 s] V → Measurable[𝓕 s] Z →
      (∀ ω, V ω = 0 ∨ V ω = 1) → (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ C) →
      Integrable (fun ω => V ω * G (Z ω + (Lv.X t ω - Lv.X s ω))) P ∧
      Real.exp (-(q * ((t : ℝ) - s))) *
          ∫ ω, V ω * G (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P -
        ∫ ω, V ω * g (Z ω) ∂P ≤ ((t : ℝ) - s) * (2 * ε)

/-- the event that the post-decision reserve exceeds `C` at some time in `[0, T]` -/
def exceedSet (Lv : SpectrallyNegativeLevy P 𝓕) (x : ℝ) (π : Policy Ω) (T C : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ C < controlledRight Lv x π t ω}

end AvramDividend.BailOut.VF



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
# VF module Tail: what happens after a grid stopping time, and the exceedance probability

`tail_bound`: after a stopping time `S` with finitely many (grid) values, the remaining discounted
dividends are at most the current reserve plus a constant (times `E e^{-qS}`) plus the remaining
discounted injections. Pathwise, for `v > s ≥ 0`:
`L_{v+} - L_{s+} = V_{s+} - V_{v+} + (X_v - X_s) + (R_v - R_s) ≤ V_{s+} + (X_v - X_s)^+ + (R_v - R_s)`,
then `∫_{(s,∞)} e^{-qu}dL = ∫_s^∞ q e^{-qv}(L_{v+}-L_{s+}) dv` (Tonelli) and
`E[(X_{s+u}-X_s)^+ ; S = s] = P(S=s) E[X_u^+] ≤ P(S=s) e^{uψ(θ)}/θ` (independent stationary increments,
`x^+ ≤ e^{θx}/θ`), with `0 < θ` chosen so that `ψ(θ) < q`; `K₀ = q/(θ(q-ψ(θ)))`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VF

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

lemma tl_X_meas (Lv : SpectrallyNegativeLevy P 𝓕) (t : ℝ≥0) : Measurable (Lv.X t) :=
  (Lv.adapted t).mono (𝓕.le t) le_rfl

lemma tl_pathExt_mono {A : ℝ≥0 → ℝ} (hA : Monotone A) (hA0 : A 0 = 0) :
    Monotone (pathExt A) := by
  intro s t hst
  unfold pathExt
  by_cases hs : s < 0
  · by_cases ht : t < 0
    · simp [hs, ht]
    · simp only [hs, ht, if_true, if_false]; rw [← hA0]; exact hA bot_le
  · have ht : ¬ t < 0 := fun h => hs (lt_of_le_of_lt hst h)
    simp only [hs, ht, if_false]; exact hA (Real.toNNReal_le_toNNReal hst)

/-- right-continuity of `u ↦ Y u.toNNReal` in the real variable -/
lemma tl_rc_real {Y : ℝ≥0 → ℝ} (hY : ∀ t : ℝ≥0, ContinuousWithinAt Y (Ici t) t) (v : ℝ) :
    ContinuousWithinAt (fun u : ℝ => Y u.toNNReal) (Ici v) v := by
  have h1 := hY v.toNNReal
  have h2 : ContinuousWithinAt Real.toNNReal (Ici v) v := continuous_real_toNNReal.continuousWithinAt
  exact h1.comp h2 (fun u hu => Real.toNNReal_le_toNNReal hu)

lemma tl_cR_meas (Lv : SpectrallyNegativeLevy P 𝓕) {x : ℝ} {π : Policy Ω} (hpol : IsPolicy 𝓕 π)
    (t : ℝ) (ht : 0 ≤ t) : Measurable (fun ω => controlledRight Lv x π t ω) := by
  have h1 := rlim_measurable π.L hpol.1 hpol.2.2.1 hpol.2.2.2.2.2.2.1
    Lv.filtration_right_continuous t.toNNReal
  have hco : ((t.toNNReal : ℝ)) = t := Real.coe_toNNReal t ht
  rw [hco] at h1
  have hX := tl_X_meas Lv t.toNNReal
  have hR : Measurable (π.R t.toNNReal) := (hpol.2.2.2.2.2.2.2 _).mono (𝓕.le _) le_rfl
  exact ((measurable_const.add hX).sub (h1.mono (𝓕.le _) le_rfl)).add hR

lemma tl_cR_rc (Lv : SpectrallyNegativeLevy P 𝓕) {x : ℝ} {π : Policy Ω} (hpol : IsPolicy 𝓕 π)
    (ω : Ω) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousWithinAt (fun u => controlledRight Lv x π u ω) (Ici t) t := by
  have hX := tl_rc_real (fun s => Lv.right_continuous ω s) t
  have hR := tl_rc_real (fun s => hpol.2.2.2.2.2.1 ω s) t
  have hL := rlim_rightCont (A := fun s => π.L s ω) (hpol.1 ω) (hpol.2.2.1 ω) t ht
  exact ((continuousWithinAt_const.add hX).sub hL).add hR

lemma tl_cR_le (Lv : SpectrallyNegativeLevy P 𝓕) {x : ℝ} {π : Policy Ω} (hpol : IsPolicy 𝓕 π)
    (ω : Ω) (t : ℝ) :
    controlledRight Lv x π t ω ≤ x + Lv.X t.toNNReal ω + π.R t.toNNReal ω := by
  have := (rlim_basic (A := fun s => π.L s ω) (hpol.1 ω) (hpol.2.2.1 ω)).2.1 t
  have e : controlledRight Lv x π t ω =
      x + Lv.X t.toNNReal ω - rlim (fun s => π.L s ω) t + π.R t.toNNReal ω := rfl
  rw [e]; linarith

/-- càdlàg functions are bounded above on compact intervals -/
lemma tl_bdd (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hll : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (T : ℝ≥0) :
    BddAbove (f '' Icc 0 T) := by
  have hK : IsCompact (Icc (0:ℝ≥0) T) := isCompact_Icc
  refine hK.induction_on (p := fun S => BddAbove (f '' S)) (by simp)
    (fun s t hst h => h.mono (image_mono hst))
    (fun s t hs ht => by rw [image_union]; exact hs.union ht) ?_
  intro t _
  have hR : ∀ᶠ u in 𝓝[≥] t, f u < f t + 1 :=
    (hrc t).eventually (gt_mem_nhds (by linarith))
  have hL : ∃ M, ∀ᶠ u in 𝓝[<] t, f u < M := by
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with h0 | hpos
    · refine ⟨0, ?_⟩
      subst h0
      exact eventually_nhdsWithin_of_forall (fun u hu => absurd hu (not_lt.mpr (show (0:ℝ≥0) ≤ u from bot_le)))
    · obtain ⟨l, hl⟩ := hll t hpos
      exact ⟨l + 1, hl.eventually (gt_mem_nhds (by linarith))⟩
  obtain ⟨M, hM⟩ := hL
  refine ⟨{u | f u < max M (f t + 1)}, ?_, ?_⟩
  · apply mem_nhdsWithin_of_mem_nhds
    rw [← nhdsLT_sup_nhdsGE]
    exact ⟨hM.mono (fun u hu => lt_max_of_lt_left hu), hR.mono (fun u hu => lt_max_of_lt_right hu)⟩
  · exact ⟨max M (f t + 1), by rintro _ ⟨u, hu, rfl⟩; exact le_of_lt hu⟩

lemma tl_exceed_eq (Lv : SpectrallyNegativeLevy P 𝓕) {x : ℝ} {π : Policy Ω} (hpol : IsPolicy 𝓕 π)
    (T C : ℝ) :
    exceedSet Lv x π T C = (⋃ r : ℚ, {ω | (0 ≤ (r:ℝ) ∧ (r:ℝ) < T) ∧ C < controlledRight Lv x π r ω})
      ∪ {ω | 0 ≤ T ∧ C < controlledRight Lv x π T ω} := by
  ext ω
  simp only [exceedSet, mem_setOf_eq, mem_union, mem_iUnion]
  constructor
  · rintro ⟨t, ht0, htT, hC⟩
    rcases eq_or_lt_of_le htT with h | h
    · right; subst h; exact ⟨ht0, hC⟩
    · left
      have hev : ∀ᶠ u in 𝓝[≥] t, C < controlledRight Lv x π u ω ∧ u < T := by
        refine ((tl_cR_rc Lv hpol ω t ht0).eventually (lt_mem_nhds hC)).and ?_
        exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t < u from hu)
      have := hsub ⟨le_of_lt hr1, hr2⟩
      exact ⟨r, ⟨le_trans ht0 (le_of_lt hr1), this.2⟩, this.1⟩
  · rintro (⟨r, ⟨hr0, hrT⟩, hC⟩ | ⟨hT, hC⟩)
    · exact ⟨r, hr0, le_of_lt hrT, hC⟩
    · exact ⟨T, hT, le_rfl, hC⟩

theorem exceed_tendsto (Lv : SpectrallyNegativeLevy P 𝓕) {q x : ℝ} {π : Policy Ω}
    (hπ : IsAdmissible Lv q x π) (T : ℝ) :
    (∀ C, MeasurableSet (exceedSet Lv x π T C)) ∧
      Tendsto (fun C : ℝ => P (exceedSet Lv x π T C)) atTop (𝓝 0) := by
  have hpol := hπ.1
  have hmeas : ∀ C, MeasurableSet (exceedSet Lv x π T C) := by
    intro C
    rw [tl_exceed_eq Lv hpol T C]
    refine MeasurableSet.union (MeasurableSet.iUnion fun r => ?_) ?_
    · by_cases hA : (0 ≤ (r:ℝ) ∧ (r:ℝ) < T)
      · simp only [hA, true_and]
        exact measurableSet_lt measurable_const (tl_cR_meas Lv hpol r hA.1)
      · have he : {ω | (0 ≤ (r:ℝ) ∧ (r:ℝ) < T) ∧ C < controlledRight Lv x π r ω} = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 (fun ω h => hA h.1)
        rw [he]; exact MeasurableSet.empty
    · by_cases hA : 0 ≤ T
      · simp only [hA, true_and]
        exact measurableSet_lt measurable_const (tl_cR_meas Lv hpol T hA)
      · have he : {ω | 0 ≤ T ∧ C < controlledRight Lv x π T ω} = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 (fun ω h => hA h.1)
        rw [he]; exact MeasurableSet.empty
  refine ⟨hmeas, ?_⟩
  have hanti : Antitone (fun C : ℝ => exceedSet Lv x π T C) := by
    intro C D hCD ω hω
    obtain ⟨t, h0, hT, hD⟩ := hω
    exact ⟨t, h0, hT, lt_of_le_of_lt hCD hD⟩
  have hlim := tendsto_measure_iInter_atTop (μ := P) (fun C => (hmeas C).nullMeasurableSet) hanti
    ⟨0, measure_ne_top P _⟩
  have hempty : (⋂ C : ℝ, exceedSet Lv x π T C) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨B, hB⟩ := tl_bdd (fun s => Lv.X s ω) (fun s => Lv.right_continuous ω s)
      (fun s hs => Lv.left_limits ω s hs) T.toNNReal
    refine ⟨x + B + π.R T.toNNReal ω, ?_⟩
    rintro ⟨t, ht0, htT, hC⟩
    have h1 := tl_cR_le Lv (x := x) hpol ω t
    have h2 : Lv.X t.toNNReal ω ≤ B :=
      hB ⟨t.toNNReal, ⟨bot_le, Real.toNNReal_le_toNNReal htT⟩, rfl⟩
    have h3 : π.R t.toNNReal ω ≤ π.R T.toNNReal ω := hpol.2.1 ω (Real.toNNReal_le_toNNReal htT)
    linarith
  rw [hempty, measure_empty] at hlim
  exact hlim

/-! ## Ingredients of `tail_bound` -/

/-- joint measurability of the right-continuous process `(ω, v) ↦ X_{v⁺}(ω)` -/
lemma tl_joint (Lv : SpectrallyNegativeLevy P 𝓕) :
    Measurable (fun p : Ω × ℝ => Lv.X p.2.toNNReal p.1) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : Ω × ℝ =>
      Lv.X (((((⌊p.2 * 2 ^ n⌋ : ℤ) : ℝ) + 1) / 2 ^ n)).toNNReal p.1) := by
    intro n
    have h1 : Measurable (fun p : Ω × ℤ => Lv.X ((((p.2 : ℤ) : ℝ) + 1) / 2 ^ n).toNNReal p.1) :=
      measurable_from_prod_countable_left (fun k => (tl_X_meas Lv ((((k : ℤ) : ℝ) + 1) / 2 ^ n).toNNReal :
        Measurable fun ω => Lv.X ((((k : ℤ) : ℝ) + 1) / 2 ^ n).toNNReal ω))
    have h2 : Measurable (fun p : Ω × ℝ => (p.1, ⌊p.2 * 2 ^ n⌋)) :=
      measurable_fst.prodMk (Int.measurable_floor.comp (measurable_snd.mul_const _))
    have h3 : (fun p : Ω × ℝ => Lv.X (((((⌊p.2 * 2 ^ n⌋ : ℤ) : ℝ) + 1) / 2 ^ n)).toNNReal p.1) =
        (fun p : Ω × ℤ => Lv.X ((((p.2 : ℤ) : ℝ) + 1) / 2 ^ n).toNNReal p.1) ∘
          (fun p : Ω × ℝ => (p.1, ⌊p.2 * 2 ^ n⌋)) := by
      funext p; simp only [Function.comp_apply]
    rw [h3]
    exact h1.comp h2
  set d : ℕ → ℝ → ℝ := fun n v => (((⌊v * 2 ^ n⌋ : ℤ) : ℝ) + 1) / 2 ^ n with hd
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  rintro ⟨ω, v⟩
  have hlow : ∀ n, v ≤ d n v := by
    intro n
    have hp : (0:ℝ) < 2 ^ n := by positivity
    simp only [hd]
    rw [le_div_iff₀ hp]
    exact le_of_lt (Int.lt_floor_add_one _)
  have hup : ∀ n, d n v ≤ v + (1/2) ^ n := by
    intro n
    have hp : (0:ℝ) < 2 ^ n := by positivity
    have hhalf : (1/2:ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    simp only [hd]
    rw [div_le_iff₀ hp, add_mul, hhalf]
    linarith [Int.floor_le (v * 2 ^ n)]
  have hlim : Tendsto (fun n => d n v) atTop (𝓝 v) := by
    have h0 : Tendsto (fun n : ℕ => v + (1/2 : ℝ) ^ n) atTop (𝓝 (v + 0)) :=
      tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hlow hup
  have hlim2 : Tendsto (fun n => (d n v).toNNReal) atTop (𝓝[≥] v.toNNReal) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_real_toNNReal.tendsto v).comp hlim, ?_⟩
    exact Eventually.of_forall (fun n => Real.toNNReal_le_toNNReal (hlow n))
  exact (Lv.right_continuous ω v.toNNReal).tendsto.comp hlim2

lemma tl_exp_integrable (Lv : SpectrallyNegativeLevy P 𝓕) (u : ℝ≥0) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω => Real.exp (θ * Lv.X u ω)) P := by
  by_contra h
  have := integral_undef h
  rw [Lv.laplace u θ hθ] at this
  exact (Real.exp_pos _).ne' this

lemma tl_theta (Lv : SpectrallyNegativeLevy P 𝓕) {q : ℝ} (hq : 0 < q) :
    ∃ θ : ℝ, 0 < θ ∧ Lv.triplet.laplaceExponent θ < q := by
  have hint1 : Integrable (fun ω => Real.exp (Lv.X 1 ω)) P := by
    simpa using tl_exp_integrable Lv 1 zero_le_one
  have hmeas := tl_X_meas Lv 1
  have hT : Tendsto (fun θ : ℝ => ∫ ω, Real.exp (θ * Lv.X 1 ω) ∂P) (𝓝[>] 0)
      (𝓝 (∫ ω, Real.exp (0 * Lv.X 1 ω) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => Real.exp (Lv.X 1 ω) + 1)
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall (fun θ =>
        (Real.measurable_exp.comp (hmeas.const_mul θ)).aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
      refine Eventually.of_forall (fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rcases le_or_gt 0 (Lv.X 1 ω) with h | h
      · have : θ * Lv.X 1 ω ≤ Lv.X 1 ω := by nlinarith [hθ.1, hθ.2]
        linarith [Real.exp_le_exp.2 this]
      · have h2 : θ * Lv.X 1 ω ≤ 0 := by nlinarith [hθ.1]
        have := Real.exp_le_exp.2 h2
        rw [Real.exp_zero] at this
        linarith [Real.exp_pos (Lv.X 1 ω)]
    · exact hint1.add (integrable_const 1)
    · refine Eventually.of_forall (fun ω => ?_)
      exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have h1 : ∫ ω, Real.exp (0 * Lv.X 1 ω) ∂P = 1 := by simp
  rw [h1] at hT
  have hq1 : (1:ℝ) < Real.exp q := by have := Real.add_one_lt_exp hq.ne'; linarith
  have hev : ∀ᶠ θ in 𝓝[>] (0:ℝ), ∫ ω, Real.exp (θ * Lv.X 1 ω) ∂P < Real.exp q :=
    hT.eventually (gt_mem_nhds hq1)
  obtain ⟨θ, hθ, hθpos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨θ, hθpos, ?_⟩
  rw [Lv.laplace 1 θ hθpos.le] at hθ
  simpa using hθ

lemma tl_exp_int {c : ℝ} (hc : 0 < c) (s K : ℝ) (hK : 0 ≤ K) :
    ∫⁻ v in Ioi s, ENNReal.ofReal (K * Real.exp (-c * v)) =
      ENNReal.ofReal (K * Real.exp (-c * s) / c) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -c < 0) s, neg_div_neg_eq]
    ring
  · exact (integrableOn_exp_mul_Ioi (by linarith : -c < 0) s).const_mul K
  · exact ae_of_all _ (fun v => mul_nonneg hK (Real.exp_pos _).le)

lemma tl_indep_bound (Lv : SpectrallyNegativeLevy P 𝓕) {θ : ℝ} (hθ : 0 < θ) (s t : ℝ≥0)
    (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (max (Lv.X t ω - Lv.X s ω) 0) ∂P ≤
      P A * ENNReal.ofReal (θ⁻¹ * Real.exp (((t:ℝ) - s) * Lv.triplet.laplaceExponent θ)) := by
  set Y : Ω → ℝ := fun ω => Lv.X t ω - Lv.X s ω with hY
  have hYm : Measurable Y := (tl_X_meas Lv t).sub (tl_X_meas Lv s)
  have hA' : MeasurableSet A := 𝓕.le s _ hA
  have hh : Measurable (fun y : ℝ => ENNReal.ofReal (max y 0)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.max measurable_const)
  have hind : Indep (𝓕 s) (MeasurableSpace.comap Y inferInstance) P :=
    (Lv.indep_increments s t hst).symm
  have h1 : ∫⁻ ω in A, ENNReal.ofReal (max (Y ω) 0) ∂P =
      P A * ∫⁻ ω, ENNReal.ofReal (max (Y ω) 0) ∂P := by
    rw [← lintegral_indicator hA']
    have : (A.indicator fun ω => ENNReal.ofReal (max (Y ω) 0)) =
        fun ω => A.indicator (fun _ => (1:ℝ≥0∞)) ω * ENNReal.ofReal (max (Y ω) 0) := by
      funext ω; by_cases h : ω ∈ A <;> simp [h]
    rw [this]
    refine (lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (𝓕.le s)
      hYm.comap_le hind (measurable_const.indicator hA) (hh.comp (comap_measurable Y))).trans ?_
    rw [lintegral_indicator_const hA', one_mul]
    try rfl
  rw [h1]
  gcongr
  have hmap : P.map Y = P.map (Lv.X (t - s)) := Lv.stationary_increments s t hst
  calc ∫⁻ ω, ENNReal.ofReal (max (Y ω) 0) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (θ⁻¹ * Real.exp (θ * Y ω)) ∂P := by
        refine lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal ?_)
        refine max_le ?_ (by positivity)
        have h2 := Real.add_one_le_exp (θ * Y ω)
        calc Y ω = θ⁻¹ * (θ * Y ω) := by field_simp
          _ ≤ θ⁻¹ * Real.exp (θ * Y ω) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hθ.le)
    _ = ∫⁻ y, ENNReal.ofReal (θ⁻¹ * Real.exp (θ * y)) ∂(P.map Y) := by
        rw [lintegral_map (by fun_prop) hYm]
    _ = ∫⁻ y, ENNReal.ofReal (θ⁻¹ * Real.exp (θ * y)) ∂(P.map (Lv.X (t - s))) := by
        rw [hmap]
    _ = ∫⁻ ω, ENNReal.ofReal (θ⁻¹ * Real.exp (θ * Lv.X (t - s) ω)) ∂P := by
        rw [lintegral_map (by fun_prop) (tl_X_meas Lv _)]
    _ = ENNReal.ofReal (∫ ω, θ⁻¹ * Real.exp (θ * Lv.X (t - s) ω) ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (tl_exp_integrable Lv _ hθ.le).const_mul _
        · exact ae_of_all _ (fun ω => by positivity)
    _ = _ := by
        rw [integral_const_mul, Lv.laplace _ θ hθ.le, NNReal.coe_sub hst]

/-- the expected positive part term after time `s` -/
noncomputable def tlB (Lv : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ v in Ioi (s:ℝ), ENNReal.ofReal (q * Real.exp (-q * v) * max (Lv.X v.toNNReal ω - Lv.X s ω) 0)

lemma tl_g_meas (Lv : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (s : ℝ≥0) :
    Measurable (fun z : Ω × ℝ =>
      ENNReal.ofReal (q * Real.exp (-q * z.2) * max (Lv.X z.2.toNNReal z.1 - Lv.X s z.1) 0)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  exact (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_snd))).mul
    (((tl_joint Lv).sub ((tl_X_meas Lv s).comp measurable_fst)).max measurable_const)

lemma tl_B_meas (Lv : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (s : ℝ≥0) : Measurable (tlB Lv q s) :=
  (tl_g_meas Lv q s).lintegral_prod_right'

lemma tl_cR_nonneg (Lv : SpectrallyNegativeLevy P 𝓕) {x : ℝ} {π : Policy Ω} (hpol : IsPolicy 𝓕 π)
    (ω : Ω) (hω : ∀ t : ℝ≥0, 0 < t → 0 ≤ controlled Lv x π t ω) (v : ℝ) (hv : 0 ≤ v) :
    0 ≤ controlledRight Lv x π v ω := by
  have hX := (tl_rc_real (fun s => Lv.right_continuous ω s) v).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hR := (tl_rc_real (fun s => hpol.2.2.2.2.2.1 ω s) v).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hL := (tl_pathExt_mono (hpol.1 ω) (hpol.2.2.1 ω)).tendsto_rightLim v
  have hT : Tendsto (fun u : ℝ => x + Lv.X u.toNNReal ω - pathExt (fun s => π.L s ω) u +
      π.R u.toNNReal ω) (𝓝[>] v) (𝓝 (controlledRight Lv x π v ω)) :=
    ((tendsto_const_nhds.add hX).sub hL).add hR
  refine ge_of_tendsto hT ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hvu : v < u := hu
  have hu0 : ¬ u < 0 := fun h => by linarith
  have hpos : 0 < u.toNNReal := Real.toNNReal_pos.2 (by linarith)
  have := hω u.toNNReal hpos
  simp only [controlled] at this
  simp only [pathExt, hu0, if_false]
  exact this

lemma tl_path (Lv : SpectrallyNegativeLevy P 𝓕) {x : ℝ} {π : Policy Ω} (hpol : IsPolicy 𝓕 π)
    {q : ℝ} (hq : 0 < q) (ω : Ω) (hω : ∀ t : ℝ≥0, 0 < t → 0 ≤ controlled Lv x π t ω)
    (s : ℝ≥0) :
    discOn q (fun t => π.L t ω) (Ioi (s:ℝ)) ≤
      ENNReal.ofReal (Real.exp (-q * s) * controlledRight Lv x π s ω) + tlB Lv q s ω +
        discOn q (fun t => π.R t ω) (Ioi (s:ℝ)) := by
  have hLm := hpol.1 ω
  have hL0 := hpol.2.2.1 ω
  have hRm := hpol.2.1 ω
  have hR0 := hpol.2.2.2.1 ω
  have hRrc := hpol.2.2.2.2.2.1 ω
  rw [discOn_tail hLm hL0 hq s s.2, discOn_tail hRm hR0 hq s s.2]
  have hVs := tl_cR_nonneg Lv hpol ω hω s s.2
  set Vs := controlledRight Lv x π s ω with hVsdef
  have eS : Vs = x + Lv.X s ω - rlim (fun t => π.L t ω) s + π.R s ω := by
    rw [hVsdef]; simp only [controlledRight, Real.toNNReal_coe]; rfl
  have hRs : rlim (fun t => π.R t ω) s = π.R s ω := rlim_of_rightCont hRm hR0 hRrc s
  have hjm : Measurable (fun v : ℝ => Lv.X v.toNNReal ω) :=
    (tl_joint Lv).comp (measurable_const.prodMk measurable_id)
  have hf1 : Measurable (fun v : ℝ => ENNReal.ofReal (q * Real.exp (-q * v) * Vs)) := by
    fun_prop
  have hf2 : Measurable (fun v : ℝ =>
      ENNReal.ofReal (q * Real.exp (-q * v) * max (Lv.X v.toNNReal ω - Lv.X s ω) 0)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
      ((hjm.sub measurable_const).max measurable_const)
  calc ∫⁻ v in Ioi (s:ℝ), ENNReal.ofReal (q * Real.exp (-q * v) *
          (rlim (fun t => π.L t ω) v - rlim (fun t => π.L t ω) s))
      ≤ ∫⁻ v in Ioi (s:ℝ), (ENNReal.ofReal (q * Real.exp (-q * v) * Vs) +
          ENNReal.ofReal (q * Real.exp (-q * v) * max (Lv.X v.toNNReal ω - Lv.X s ω) 0) +
          ENNReal.ofReal (q * Real.exp (-q * v) *
            (rlim (fun t => π.R t ω) v - rlim (fun t => π.R t ω) s))) := by
        refine setLIntegral_mono' measurableSet_Ioi (fun v hv => ?_)
        have hsv : (s:ℝ) < v := hv
        have hv0 : 0 ≤ v := le_trans s.2 (le_of_lt hsv)
        have hVv := tl_cR_nonneg Lv hpol ω hω v hv0
        have eV : controlledRight Lv x π v ω =
            x + Lv.X v.toNNReal ω - rlim (fun t => π.L t ω) v + π.R v.toNNReal ω := rfl
        rw [eV] at hVv
        have hRv : rlim (fun t => π.R t ω) v = π.R v.toNNReal ω := by
          have := rlim_of_rightCont hRm hR0 hRrc v.toNNReal
          rwa [Real.coe_toNNReal v hv0] at this
        have hRmono : rlim (fun t => π.R t ω) s ≤ rlim (fun t => π.R t ω) v :=
          (rlim_basic hRm hR0).1 (le_of_lt hsv)
        have hkey : rlim (fun t => π.L t ω) v - rlim (fun t => π.L t ω) s ≤
            Vs + max (Lv.X v.toNNReal ω - Lv.X s ω) 0 +
              (rlim (fun t => π.R t ω) v - rlim (fun t => π.R t ω) s) := by
          linarith [le_max_left (Lv.X v.toNNReal ω - Lv.X s ω) 0]
        have hqe : 0 ≤ q * Real.exp (-q * v) := by positivity
        have hM : 0 ≤ max (Lv.X v.toNNReal ω - Lv.X s ω) 0 := le_max_right _ _
        have hΔ : 0 ≤ rlim (fun t => π.R t ω) v - rlim (fun t => π.R t ω) s := sub_nonneg.2 hRmono
        calc ENNReal.ofReal (q * Real.exp (-q * v) *
              (rlim (fun t => π.L t ω) v - rlim (fun t => π.L t ω) s))
            ≤ ENNReal.ofReal (q * Real.exp (-q * v) * Vs +
                q * Real.exp (-q * v) * max (Lv.X v.toNNReal ω - Lv.X s ω) 0 +
                q * Real.exp (-q * v) *
                  (rlim (fun t => π.R t ω) v - rlim (fun t => π.R t ω) s)) := by
              apply ENNReal.ofReal_le_ofReal
              have := mul_le_mul_of_nonneg_left hkey hqe
              linarith
          _ = _ := by
              rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hqe hVs) (mul_nonneg hqe hM))
                (mul_nonneg hqe hΔ), ENNReal.ofReal_add (mul_nonneg hqe hVs) (mul_nonneg hqe hM)]
    _ = (∫⁻ v in Ioi (s:ℝ), ENNReal.ofReal (q * Real.exp (-q * v) * Vs)) +
          tlB Lv q s ω +
          ∫⁻ v in Ioi (s:ℝ), ENNReal.ofReal (q * Real.exp (-q * v) *
            (rlim (fun t => π.R t ω) v - rlim (fun t => π.R t ω) s)) := by
        have hf12 : Measurable (fun v : ℝ => ENNReal.ofReal (q * Real.exp (-q * v) * Vs) +
            ENNReal.ofReal (q * Real.exp (-q * v) * max (Lv.X v.toNNReal ω - Lv.X s ω) 0)) :=
          hf1.add hf2
        rw [lintegral_add_left hf12, lintegral_add_left hf1]
        rfl
    _ = _ := by
        have hI : ∫⁻ v in Ioi (s:ℝ), ENNReal.ofReal (q * Real.exp (-q * v) * Vs) =
            ENNReal.ofReal (Real.exp (-q * s) * Vs) := by
          calc _ = ∫⁻ v in Ioi (s:ℝ), ENNReal.ofReal (q * Vs * Real.exp (-q * v)) :=
                lintegral_congr (fun v => by rw [mul_right_comm])
            _ = ENNReal.ofReal (q * Vs * Real.exp (-q * s) / q) :=
                tl_exp_int hq (s:ℝ) (q * Vs) (mul_nonneg hq.le hVs)
            _ = _ := by congr 1; field_simp
        rw [hI]

lemma tl_B_bound (Lv : SpectrallyNegativeLevy P 𝓕) {q : ℝ} (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ)
    (hp : Lv.triplet.laplaceExponent θ < q) (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, tlB Lv q s ω ∂P ≤
      P A * ENNReal.ofReal (q / (θ * (q - Lv.triplet.laplaceExponent θ)) * Real.exp (-q * s)) := by
  set p := Lv.triplet.laplaceExponent θ with hpdef
  have hqp : 0 < q - p := sub_pos.2 hp
  unfold tlB
  rw [lintegral_lintegral_swap ((tl_g_meas Lv q s).aemeasurable)]
  have hm2 : Measurable (fun v : ℝ =>
      ENNReal.ofReal (q * θ⁻¹ * Real.exp (-p * s) * Real.exp (-(q - p) * v))) := by fun_prop
  calc ∫⁻ v in Ioi (s:ℝ), ∫⁻ ω in A,
          ENNReal.ofReal (q * Real.exp (-q * v) * max (Lv.X v.toNNReal ω - Lv.X s ω) 0) ∂P
      ≤ ∫⁻ v in Ioi (s:ℝ), P A * ENNReal.ofReal (q * θ⁻¹ * Real.exp (-p * s) *
          Real.exp (-(q - p) * v)) := by
        refine setLIntegral_mono' measurableSet_Ioi (fun v hv => ?_)
        have hsv : (s:ℝ) < v := hv
        have hv0 : 0 ≤ v := le_trans s.2 (le_of_lt hsv)
        have hsv' : s ≤ v.toNNReal := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal v hv0]; exact le_of_lt hsv
        have hb := tl_indep_bound Lv hθ s v.toNNReal hsv' A hA
        rw [Real.coe_toNNReal v hv0] at hb
        have hqe : 0 ≤ q * Real.exp (-q * v) := by positivity
        have hmx : Measurable (fun ω => ENNReal.ofReal (max (Lv.X v.toNNReal ω - Lv.X s ω) 0)) :=
          ENNReal.measurable_ofReal.comp (((tl_X_meas Lv _).sub (tl_X_meas Lv _)).max
            measurable_const)
        have hexp : q * Real.exp (-q * v) * (θ⁻¹ * Real.exp ((v - s) * p)) =
            q * θ⁻¹ * Real.exp (-p * s) * Real.exp (-(q - p) * v) := by
          have : Real.exp (-q * v) * Real.exp ((v - s) * p) =
              Real.exp (-p * s) * Real.exp (-(q - p) * v) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          calc q * Real.exp (-q * v) * (θ⁻¹ * Real.exp ((v - s) * p))
              = q * θ⁻¹ * (Real.exp (-q * v) * Real.exp ((v - s) * p)) := by ring
            _ = _ := by rw [this]; ring
        calc ∫⁻ ω in A, ENNReal.ofReal (q * Real.exp (-q * v) *
                max (Lv.X v.toNNReal ω - Lv.X s ω) 0) ∂P
            = ∫⁻ ω in A, ENNReal.ofReal (q * Real.exp (-q * v)) *
                ENNReal.ofReal (max (Lv.X v.toNNReal ω - Lv.X s ω) 0) ∂P := by
              congr 1; funext ω; rw [ENNReal.ofReal_mul hqe]
          _ = ENNReal.ofReal (q * Real.exp (-q * v)) *
                ∫⁻ ω in A, ENNReal.ofReal (max (Lv.X v.toNNReal ω - Lv.X s ω) 0) ∂P :=
              lintegral_const_mul _ hmx
          _ ≤ ENNReal.ofReal (q * Real.exp (-q * v)) *
                (P A * ENNReal.ofReal (θ⁻¹ * Real.exp ((v - s) * p))) := by gcongr
          _ = P A * ENNReal.ofReal (q * θ⁻¹ * Real.exp (-p * s) * Real.exp (-(q - p) * v)) := by
              rw [← hexp, ENNReal.ofReal_mul hqe]; ring
    _ = P A * ∫⁻ v in Ioi (s:ℝ), ENNReal.ofReal (q * θ⁻¹ * Real.exp (-p * s) *
          Real.exp (-(q - p) * v)) := lintegral_const_mul _ hm2
    _ = _ := by
        rw [tl_exp_int hqp (s:ℝ) _ (by positivity)]
        congr 2
        have : Real.exp (-p * s) * Real.exp (-(q - p) * s) = Real.exp (-q * s) := by
          rw [← Real.exp_add]; ring_nf
        calc q * θ⁻¹ * Real.exp (-p * s) * Real.exp (-(q - p) * s) / (q - p)
            = q / (θ * (q - p)) * (Real.exp (-p * s) * Real.exp (-(q - p) * s)) := by
              field_simp
          _ = _ := by rw [this]

lemma tl_sum_split {n : ℕ} (S : Ω → Fin (n + 1)) (hS : ∀ j, MeasurableSet {ω | S ω = j})
    (F : Fin (n + 1) → Ω → ℝ≥0∞) :
    ∫⁻ ω, F (S ω) ω ∂P = ∑ j, ∫⁻ ω in {ω | S ω = j}, F j ω ∂P := by
  have hU : (⋃ j, {ω | S ω = j}) = univ := by ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun j => {ω | S ω = j}) := by
    intro i j hij
    exact Set.disjoint_left.2 (fun ω hi hj => hij ((show S ω = i from hi).symm.trans hj))
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hS hdisj, tsum_fintype]
  refine Finset.sum_congr rfl (fun j _ => setLIntegral_congr_fun (hS j) (fun ω hω => ?_))
  have h : S ω = j := hω
  simp only [h]

theorem tail_bound (Lv : SpectrallyNegativeLevy P 𝓕) {q : ℝ} (hq : 0 < q) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (x : ℝ) (π : Policy Ω), IsAdmissible Lv q x π →
      ∀ (n : ℕ) (τ : Fin (n + 1) → ℝ≥0) (S : Ω → Fin (n + 1)),
        (∀ j, MeasurableSet[𝓕 (τ j)] {ω | S ω = j}) →
        ∫⁻ ω, discOn q (fun t => π.L t ω) (Ioi ((τ (S ω) : ℝ))) ∂P ≤
          ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * (τ (S ω) : ℝ)) *
              controlledRight Lv x π (τ (S ω) : ℝ) ω) ∂P +
            ENNReal.ofReal K₀ * ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * (τ (S ω) : ℝ))) ∂P +
            ∫⁻ ω, discOn q (fun t => π.R t ω) (Ioi ((τ (S ω) : ℝ))) ∂P := by
  obtain ⟨θ, hθ, hp⟩ := tl_theta Lv hq
  have hK0 : 0 ≤ q / (θ * (q - Lv.triplet.laplaceExponent θ)) :=
    div_nonneg hq.le (mul_nonneg hθ.le (sub_pos.2 hp).le)
  refine ⟨q / (θ * (q - Lv.triplet.laplaceExponent θ)), hK0, ?_⟩
  intro x π hπ n τ S hS
  have hpol := hπ.1
  have hSm : ∀ j, MeasurableSet {ω | S ω = j} := fun j => 𝓕.le (τ j) _ (hS j)
  have hSmeas : Measurable S := measurable_to_countable' (fun j => hSm j)
  have hAm : Measurable (fun ω => ENNReal.ofReal (Real.exp (-q * (τ (S ω) : ℝ)) *
      controlledRight Lv x π (τ (S ω) : ℝ) ω)) := by
    have h : Measurable (fun z : Fin (n + 1) × Ω => ENNReal.ofReal (Real.exp (-q * (τ z.1 : ℝ)) *
        controlledRight Lv x π (τ z.1 : ℝ) z.2)) :=
      measurable_from_prod_countable_right (fun j => ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (tl_cR_meas Lv (x := x) hpol (τ j) (τ j).2)) :
          Measurable fun ω => Real.exp (-q * (τ j : ℝ)) * controlledRight Lv x π (τ j) ω))
    exact h.comp (hSmeas.prodMk measurable_id)
  have hBm : Measurable (fun ω => tlB Lv q (τ (S ω)) ω) := by
    have h : Measurable (fun z : Fin (n + 1) × Ω => tlB Lv q (τ z.1) z.2) :=
      measurable_from_prod_countable_right (fun j => tl_B_meas Lv q (τ j))
    exact h.comp (hSmeas.prodMk measurable_id)
  have hBbound : ∫⁻ ω, tlB Lv q (τ (S ω)) ω ∂P ≤
      ENNReal.ofReal (q / (θ * (q - Lv.triplet.laplaceExponent θ))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * (τ (S ω) : ℝ))) ∂P := by
    have e1 := tl_sum_split (P := P) S hSm (fun j ω => tlB Lv q (τ j) ω)
    have e2 := tl_sum_split (P := P) S hSm (fun j _ => ENNReal.ofReal (Real.exp (-q * (τ j : ℝ))))
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    calc ∫⁻ ω in {ω | S ω = j}, tlB Lv q (τ j) ω ∂P
        ≤ P {ω | S ω = j} * ENNReal.ofReal (q / (θ * (q - Lv.triplet.laplaceExponent θ)) *
            Real.exp (-q * (τ j : ℝ))) := tl_B_bound Lv hq hθ hp (τ j) _ (hS j)
      _ = _ := by rw [setLIntegral_const, ENNReal.ofReal_mul hK0]; ring
  calc ∫⁻ ω, discOn q (fun t => π.L t ω) (Ioi ((τ (S ω) : ℝ))) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (-q * (τ (S ω) : ℝ)) *
              controlledRight Lv x π (τ (S ω) : ℝ) ω) + tlB Lv q (τ (S ω)) ω +
            discOn q (fun t => π.R t ω) (Ioi ((τ (S ω) : ℝ)))) ∂P :=
        lintegral_mono_ae (hπ.2.1.mono fun ω hω => tl_path Lv hpol hq ω hω (τ (S ω)))
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * (τ (S ω) : ℝ)) *
              controlledRight Lv x π (τ (S ω) : ℝ) ω) ∂P + ∫⁻ ω, tlB Lv q (τ (S ω)) ω ∂P +
            ∫⁻ ω, discOn q (fun t => π.R t ω) (Ioi ((τ (S ω) : ℝ))) ∂P := by
        have hAB : Measurable (fun ω => ENNReal.ofReal (Real.exp (-q * (τ (S ω) : ℝ)) *
            controlledRight Lv x π (τ (S ω) : ℝ) ω) + tlB Lv q (τ (S ω)) ω) := hAm.add hBm
        rw [lintegral_add_left hAB, lintegral_add_left hAm]
    _ ≤ _ := by gcongr

end AvramDividend.BailOut.VF



/-!
# VF module Step: one-step bound for `g = affine + exponential sum`

Generalizes the sibling mission's `AD3.step_bound` from exponential sums to
`g(y) = α y + β + ∑ a_k e^{k y}`. With `m = E[X_1]` (`psiDerivZero`), `(Γ - q) g(y) =
expSumL a y + α m - q(α y + β)`. Proof: `F(u) = ∑ a_k e^{kz} e^{u(ψ_k - q)} + e^{-qu}(α(z+um)+β)`
has `F(h) = e^{-qh} E[g(z + X_h)]`, `F(0) = g(z)` and `F'(u) = e^{-qu} E[(Γ-q)g(z + X_u)]`, which is
bounded via a pointwise bound and `E X_u = u m`; mean value theorem; the linear-extension tail is
bounded by a Chernoff estimate.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace AvramDividend.BailOut.VF.StepAux

open AvramDividend.BailOut AvramDividend.BailOut.VF

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

lemma Xm (Lv : SpectrallyNegativeLevy P 𝓕) (t : ℝ≥0) : Measurable (Lv.X t) :=
  (Lv.adapted t).mono (𝓕.le t) le_rfl

lemma lap (Lv : SpectrallyNegativeLevy P 𝓕) (t : ℝ≥0) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω => Real.exp (θ * Lv.X t ω)) P ∧
      ∫ ω, Real.exp (θ * Lv.X t ω) ∂P = Real.exp (t * Lv.triplet.laplaceExponent θ) := by
  have h := Lv.laplace t θ hθ
  refine ⟨?_, h⟩
  by_contra hni
  rw [integral_undef hni] at h
  exact (Real.exp_pos _).ne' h.symm

lemma incr_ident (Lv : SpectrallyNegativeLevy P 𝓕) {s t : ℝ≥0} (hst : s ≤ t) :
    IdentDistrib (fun ω => Lv.X t ω - Lv.X s ω) (Lv.X (t - s)) P P :=
  ⟨((Xm Lv t).sub (Xm Lv s)).aemeasurable, (Xm Lv (t - s)).aemeasurable,
    Lv.stationary_increments s t hst⟩

lemma incr_exp (Lv : SpectrallyNegativeLevy P 𝓕) {s t : ℝ≥0} (hst : s ≤ t) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    Integrable (fun ω => Real.exp (θ * (Lv.X t ω - Lv.X s ω))) P ∧
      ∫ ω, Real.exp (θ * (Lv.X t ω - Lv.X s ω)) ∂P =
        Real.exp (((t : ℝ) - s) * Lv.triplet.laplaceExponent θ) := by
  have hid : IdentDistrib (fun ω => Real.exp (θ * (Lv.X t ω - Lv.X s ω)))
      (fun ω => Real.exp (θ * Lv.X (t - s) ω)) P P :=
    (incr_ident Lv hst).comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hl := lap Lv (t - s) hθ
  rw [NNReal.coe_sub hst] at hl
  exact ⟨hid.integrable_iff.mpr hl.1, hid.integral_eq.trans hl.2⟩

lemma incr_sq (Lv : SpectrallyNegativeLevy P 𝓕) {s t : ℝ≥0} (hst : s ≤ t) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    Integrable (fun ω => (Real.exp (θ * (Lv.X t ω - Lv.X s ω)) - 1) ^ 2) P ∧
      ∫ ω, (Real.exp (θ * (Lv.X t ω - Lv.X s ω)) - 1) ^ 2 ∂P =
        Real.exp (((t : ℝ) - s) * Lv.triplet.laplaceExponent (2 * θ)) -
          2 * Real.exp (((t : ℝ) - s) * Lv.triplet.laplaceExponent θ) + 1 := by
  have key : ∀ y : ℝ, (Real.exp (θ * y) - 1) ^ 2 =
      Real.exp ((2 * θ) * y) - 2 * Real.exp (θ * y) + 1 := by
    intro y
    have : Real.exp ((2 * θ) * y) = Real.exp (θ * y) * Real.exp (θ * y) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  have h1 := incr_exp Lv hst hθ
  have h2 := incr_exp Lv hst (show 0 ≤ 2 * θ by linarith)
  have hfun : (fun ω => (Real.exp (θ * (Lv.X t ω - Lv.X s ω)) - 1) ^ 2) =
      fun ω => Real.exp ((2 * θ) * (Lv.X t ω - Lv.X s ω)) -
        2 * Real.exp (θ * (Lv.X t ω - Lv.X s ω)) + 1 := by
    funext ω; exact key _
  have hi2 : Integrable (fun ω => Real.exp ((2 * θ) * (Lv.X t ω - Lv.X s ω)) -
        2 * Real.exp (θ * (Lv.X t ω - Lv.X s ω))) P := h2.1.sub (h1.1.const_mul 2)
  rw [hfun]
  refine ⟨hi2.add (integrable_const 1), ?_⟩
  rw [integral_add hi2 (integrable_const 1),
    integral_sub h2.1 (h1.1.const_mul 2), integral_const_mul, h1.2, h2.2]
  simp

lemma pw (Lv : SpectrallyNegativeLevy P 𝓕) (u : ℝ≥0) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun ω => Real.exp (k * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) P ∧
      ∫ ω, Real.exp (k * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2 ∂P =
        Real.exp ((u : ℝ) * Lv.triplet.laplaceExponent (k + 2)) -
          2 * Real.exp ((u : ℝ) * Lv.triplet.laplaceExponent (k + 1)) +
          Real.exp ((u : ℝ) * Lv.triplet.laplaceExponent k) := by
  have key : ∀ y : ℝ, Real.exp (k * y) * (Real.exp y - 1) ^ 2 =
      Real.exp ((k + 2) * y) - 2 * Real.exp ((k + 1) * y) + Real.exp (k * y) := by
    intro y
    rw [show (k + 2) * y = k * y + y + y by ring, show (k + 1) * y = k * y + y by ring]
    simp only [Real.exp_add]
    ring
  have h0 := lap Lv u hk
  have h1 := lap Lv u (show 0 ≤ k + 1 by linarith)
  have h2 := lap Lv u (show 0 ≤ k + 2 by linarith)
  have hfun : (fun ω => Real.exp (k * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) =
      fun ω => Real.exp ((k + 2) * Lv.X u ω) - 2 * Real.exp ((k + 1) * Lv.X u ω) +
        Real.exp (k * Lv.X u ω) := by
    funext ω; exact key _
  have hi2 : Integrable (fun ω => Real.exp ((k + 2) * Lv.X u ω) -
        2 * Real.exp ((k + 1) * Lv.X u ω)) P := h2.1.sub (h1.1.const_mul 2)
  rw [hfun]
  refine ⟨hi2.add h0.1, ?_⟩
  rw [integral_add hi2 h0.1,
    integral_sub h2.1 (h1.1.const_mul 2), integral_const_mul, h0.2, h1.2, h2.2]

lemma psi_bound (Lv : SpectrallyNegativeLevy P 𝓕) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ : ℝ, 0 ≤ θ → Lv.triplet.laplaceExponent θ ≤ K * (1 + θ ^ 2) := by
  set T := Lv.triplet
  have hint : Integrable (fun y : ℝ => min 1 (y ^ 2)) T.ν := by
    refine ⟨(by fun_prop : Continuous fun y : ℝ => min 1 (y ^ 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => le_min zero_le_one (sq_nonneg y))]
    exact T.ν_levy
  set M : ℝ := ∫ y, min 1 (y ^ 2) ∂T.ν with hMdef
  have hM : 0 ≤ M := integral_nonneg fun y => le_min zero_le_one (sq_nonneg y)
  refine ⟨|T.c| + T.σ ^ 2 / 2 + M, by positivity, fun θ hθ => ?_⟩
  have hneg : ∀ᵐ y ∂T.ν, y < 0 := by
    rw [ae_iff]
    have : {a : ℝ | ¬ a < 0} = Ici 0 := by ext; simp
    rw [this]; exact T.ν_nonneg_support
  have hb : ∀ᵐ y ∂T.ν,
      Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0) ≤ θ ^ 2 * min 1 (y ^ 2) := by
    filter_upwards [hneg] with y hy
    have hx : θ * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ hy.le
    have hexp1 : Real.exp (θ * y) ≤ 1 := Real.exp_le_one_iff.mpr hx
    by_cases h1 : |y| < 1
    · rw [if_pos h1]
      have hy2 : y ^ 2 ≤ 1 := by
        have := abs_lt.mp h1; nlinarith
      rw [min_eq_right hy2]
      have : Real.exp (θ * y) - 1 - θ * y ≤ (θ * y) ^ 2 := by
        by_cases hs : |θ * y| ≤ 1
        · exact (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)).2
        · push Not at hs
          rw [abs_of_nonpos hx] at hs
          nlinarith
      calc _ ≤ (θ * y) ^ 2 := this
        _ = θ ^ 2 * y ^ 2 := by ring
    · rw [if_neg h1, sub_zero]
      have : 0 ≤ θ ^ 2 * min 1 (y ^ 2) :=
        mul_nonneg (sq_nonneg θ) (le_min zero_le_one (sq_nonneg y))
      linarith
  have hI : ∫ y, (Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)) ∂T.ν ≤ θ ^ 2 * M := by
    calc _ ≤ ∫ y, θ ^ 2 * min 1 (y ^ 2) ∂T.ν := by
          by_cases hfi : Integrable (fun y =>
              Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)) T.ν
          · exact integral_mono_ae hfi (hint.const_mul _) hb
          · rw [integral_undef hfi]
            exact integral_nonneg fun y =>
              mul_nonneg (sq_nonneg θ) (le_min zero_le_one (sq_nonneg y))
      _ = θ ^ 2 * M := integral_const_mul _ _
  have hψ : T.laplaceExponent θ = T.c * θ + T.σ ^ 2 * θ ^ 2 / 2 +
      ∫ y, (Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)) ∂T.ν := rfl
  rw [hψ]
  have h1 : T.c * θ ≤ |T.c| * (1 + θ ^ 2) := by
    have : θ ≤ 1 + θ ^ 2 := by nlinarith [sq_nonneg (θ - 1)]
    calc T.c * θ ≤ |T.c| * θ := mul_le_mul_of_nonneg_right (le_abs_self _) hθ
      _ ≤ |T.c| * (1 + θ ^ 2) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  nlinarith [sq_nonneg T.σ, sq_nonneg θ, mul_nonneg hM (sq_nonneg θ)]

/-- independence factorization at time `s` for `𝓕_s`-measurable weights -/
lemma factor (Lv : SpectrallyNegativeLevy P 𝓕) {s t : ℝ≥0} (hst : s ≤ t) (W : Ω → ℝ)
    (hW : Measurable[𝓕 s] W) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ∫ ω, W ω * φ (Lv.X t ω - Lv.X s ω) ∂P =
      (∫ ω, W ω ∂P) * ∫ ω, φ (Lv.X t ω - Lv.X s ω) ∂P := by
  have hind := (Lv.indep_increments s t hst).symm
  have hYc : MeasurableSpace.comap (fun ω => φ (Lv.X t ω - Lv.X s ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω => Lv.X t ω - Lv.X s ω) inferInstance := by
    have : (fun ω => φ (Lv.X t ω - Lv.X s ω)) = φ ∘ (fun ω => Lv.X t ω - Lv.X s ω) := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le
  have hiF : IndepFun W (fun ω => φ (Lv.X t ω - Lv.X s ω)) P :=
    (IndepFun_iff_Indep _ _ P).mpr
      (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hW.comap_le) hYc)
  exact hiF.integral_mul_eq_mul_integral ((hW.mono (𝓕.le s) le_rfl).aestronglyMeasurable)
    ((hφ.comp ((Xm Lv t).sub (Xm Lv s))).aestronglyMeasurable)

lemma intX (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions) (u : ℝ≥0) :
    Integrable (Lv.X u) P := by
  obtain ⟨L, -, -, -, hae, -, -, -, hSt, -, -, -, -⟩ := AvramDividend.BailOut.classical_bridge Lv
  exact (AvramDividend.Classical.avram_ja18_standing_X_integrable_fixedtime L (hSt hL) u).congr
    (hae.mono fun ω h => h u)

lemma mean_add (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions) (s t : ℝ≥0) :
    ∫ ω, Lv.X (s + t) ω ∂P = ∫ ω, Lv.X s ω ∂P + ∫ ω, Lv.X t ω ∂P := by
  have hst : s ≤ s + t := le_add_of_nonneg_right bot_le
  have hid := incr_ident Lv hst
  rw [add_tsub_cancel_left] at hid
  have hiI : Integrable (fun ω => Lv.X (s + t) ω - Lv.X s ω) P :=
    hid.integrable_iff.mpr (intX Lv hL t)
  have heq : (fun ω => Lv.X (s + t) ω) = fun ω => Lv.X s ω + (Lv.X (s + t) ω - Lv.X s ω) := by
    funext ω; ring
  rw [heq, integral_add (intX Lv hL s) hiI, hid.integral_eq]

lemma mean_lin (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions) (u : ℝ≥0) :
    ∫ ω, Lv.X u ω ∂P = (u : ℝ) * Lv.psiDerivZero := by
  set f : ℝ≥0 → ℝ := fun u => ∫ ω, Lv.X u ω ∂P with hf
  have hm : Lv.psiDerivZero = f 1 := rfl
  set g : ℝ≥0 → ℝ := fun u => f u - (u : ℝ) * f 1 with hg
  have gadd : ∀ s t, g (s + t) = g s + g t := by
    intro s t; simp only [hg, hf]; rw [mean_add Lv hL s t]; push_cast; ring
  have g0 : g 0 = 0 := by
    simp only [hg, hf, Lv.X_zero]; simp
  have gnat : ∀ n : ℕ, g (n : ℝ≥0) = 0 := by
    intro n; induction n with
    | zero => simpa using g0
    | succ k ih =>
      rw [Nat.cast_succ, gadd, ih]; simp [hg]
  have gmul : ∀ (n : ℕ) (v : ℝ≥0), g ((n : ℝ≥0) * v) = n * g v := by
    intro n v; induction n with
    | zero => simpa using g0
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, gadd, ih]; push_cast; ring
  -- upper bound on `[0,1]`
  set B : ℝ := Real.exp |Lv.triplet.laplaceExponent 1| + |f 1| with hB
  have gub : ∀ v : ℝ≥0, v ≤ 1 → g v ≤ B := by
    intro v hv
    have h1 := lap Lv v (show (0:ℝ) ≤ 1 by norm_num)
    simp only [one_mul] at h1
    have hfv : f v ≤ Real.exp ((v : ℝ) * Lv.triplet.laplaceExponent 1) := by
      rw [← h1.2]
      exact integral_mono (intX Lv hL v) h1.1 fun ω => by
        have := Real.add_one_le_exp (Lv.X v ω); simp only; linarith
    have hv' : (v : ℝ) ≤ 1 := by exact_mod_cast hv
    have hv0 : (0 : ℝ) ≤ v := v.coe_nonneg
    have he : Real.exp ((v : ℝ) * Lv.triplet.laplaceExponent 1) ≤
        Real.exp |Lv.triplet.laplaceExponent 1| := by
      apply Real.exp_le_exp.mpr
      calc (v : ℝ) * Lv.triplet.laplaceExponent 1 ≤ (v : ℝ) * |Lv.triplet.laplaceExponent 1| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hv0
        _ ≤ 1 * |Lv.triplet.laplaceExponent 1| := mul_le_mul_of_nonneg_right hv' (abs_nonneg _)
        _ = _ := one_mul _
    have : -((v : ℝ) * f 1) ≤ |f 1| := by
      calc -((v : ℝ) * f 1) ≤ |(v : ℝ) * f 1| := neg_le_abs _
        _ = (v : ℝ) * |f 1| := by rw [abs_mul, abs_of_nonneg hv0]
        _ ≤ 1 * |f 1| := mul_le_mul_of_nonneg_right hv' (abs_nonneg _)
        _ = |f 1| := one_mul _
    simp only [hg]; linarith
  have gle : ∀ v : ℝ≥0, g v ≤ 0 := by
    intro v
    by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (B / g v)
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        have hB0 : 0 ≤ B := by positivity
        have := div_nonneg hB0 hpos.le
        simp at hn; linarith
      · exact h
    set w : ℝ≥0 := (n : ℝ≥0) * v
    have hfl : (⌊w⌋₊ : ℝ≥0) ≤ w := Nat.floor_le bot_le
    have hsplit : w = (⌊w⌋₊ : ℝ≥0) + (w - ⌊w⌋₊) := (add_tsub_cancel_of_le hfl).symm
    have hfrac : w - ⌊w⌋₊ ≤ 1 := by
      have := Nat.lt_floor_add_one w
      rw [tsub_le_iff_left]; exact this.le
    have h1 : (n : ℝ) * g v = g (w - ⌊w⌋₊) := by
      rw [← gmul, show (n : ℝ≥0) * v = w from rfl]
      conv_lhs => rw [hsplit]
      rw [gadd, gnat, zero_add]
    have h2 := gub _ hfrac
    rw [← h1] at h2
    rw [div_lt_iff₀ hpos] at hn
    linarith
  have gge : ∀ v : ℝ≥0, 0 ≤ g v := by
    intro v
    have hc : v ≤ (⌈v⌉₊ : ℝ≥0) := Nat.le_ceil v
    have := gadd v (⌈v⌉₊ - v)
    rw [add_tsub_cancel_of_le hc, gnat] at this
    have := gle (⌈v⌉₊ - v)
    linarith
  have := le_antisymm (gle u) (gge u)
  simp only [hg] at this
  rw [hm]; simp only [hf] at this ⊢; linarith

lemma amgm (a δ : ℝ) (hδ : 0 < δ) : 2 * |a| ≤ a ^ 2 / δ + δ := by
  have h : 2 * δ * |a| ≤ a ^ 2 + δ ^ 2 := by
    nlinarith [sq_nonneg (|a| - δ), sq_abs a, abs_nonneg a]
  have : a ^ 2 / δ + δ = (a ^ 2 + δ ^ 2) / δ := by field_simp
  rw [this, le_div_iff₀ hδ]
  linarith

lemma absx (x δ : ℝ) (hδ : 0 < δ) : |x| ≤ (Real.exp x - 1) ^ 2 / δ + δ - x := by
  have h0 : 0 ≤ (Real.exp x - 1) ^ 2 / δ + δ := by positivity
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have h1 := amgm (Real.exp x - 1) δ hδ
    have h2 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    have h3 : |Real.exp x - 1| = Real.exp x - 1 := abs_of_nonneg (by linarith)
    rw [h3] at h1
    linarith
  · rw [abs_of_neg hx]; linarith

lemma gap {r₁ x : ℝ} (hr : 0 < r₁) (hx : r₁ < |x|) :
    (1 - Real.exp (-r₁)) ^ 2 ≤ (Real.exp x - 1) ^ 2 := by
  have h2 : -r₁ + 1 ≤ Real.exp (-r₁) := Real.add_one_le_exp _
  have h4 : Real.exp (-r₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hd : 0 ≤ 1 - Real.exp (-r₁) := by linarith
  have key : 1 - Real.exp (-r₁) ≤ |Real.exp x - 1| := by
    rcases lt_abs.mp hx with h | h
    · have h1 : r₁ + 1 ≤ Real.exp r₁ := Real.add_one_le_exp r₁
      have h3 : Real.exp r₁ < Real.exp x := Real.exp_lt_exp.mpr h
      rw [abs_of_pos (by linarith)]
      linarith
    · have h3 : Real.exp x < Real.exp (-r₁) := Real.exp_lt_exp.mpr (by linarith)
      rw [abs_of_neg (by linarith)]
      linarith
  calc (1 - Real.exp (-r₁)) ^ 2 ≤ |Real.exp x - 1| ^ 2 := pow_le_pow_left₀ hd key 2
    _ = (Real.exp x - 1) ^ 2 := sq_abs _

/-- pointwise bound on `(Γ - q) g (z + x)` -/
lemma P1 (T : LevyTriplet) {q C ε r r₁ c₁ m α β δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hr₁r : r₁ ≤ r) (hr₁1 : r₁ ≤ 1) (hc₁ : 0 ≤ c₁)
    (hgap : ∀ x : ℝ, r₁ < |x| → 1 ≤ c₁ * (Real.exp x - 1) ^ 2)
    {N : ℕ} (a : Fin (N + 1) → ℝ)
    (hgen : ∀ y : ℝ, -r ≤ y → y ≤ C + r → expSumL T q a y + α * m - q * (α * y + β) ≤ ε)
    {z : ℝ} (hz0 : 0 ≤ z) (hzC : z ≤ C) (x : ℝ) :
    expSumL T q a (z + x) + α * m - q * (α * (z + x) + β) ≤
      ε + c₁ * (((∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
          Real.exp (((k : ℕ) : ℝ) * (C + 1))) + (|α * m| + |q * β| + |q * α| * C)) *
          (Real.exp (0 * x) * (Real.exp x - 1) ^ 2) +
        ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
          Real.exp (((k : ℕ) : ℝ) * C) *
          (Real.exp (((k : ℕ) : ℝ) * x) * (Real.exp x - 1) ^ 2)) +
      |q * α| * ((Real.exp (0 * x) * (Real.exp x - 1) ^ 2) / δ + δ - x) := by
  set K₀ := ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
    Real.exp (((k : ℕ) : ℝ) * (C + 1)) with hK₀
  set K₂ := |α * m| + |q * β| + |q * α| * C with hK₂
  set S := ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
    Real.exp (((k : ℕ) : ℝ) * C) *
    (Real.exp (((k : ℕ) : ℝ) * x) * (Real.exp x - 1) ^ 2) with hS
  have hC0 : 0 ≤ C := le_trans hz0 hzC
  have hK0 : 0 ≤ K₀ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hK2 : 0 ≤ K₂ := by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have he0 : Real.exp (0 * x) = 1 := by simp
  rw [he0, one_mul]
  have hP : 0 ≤ (K₀ + K₂) * (Real.exp x - 1) ^ 2 := mul_nonneg (add_nonneg hK0 hK2) (sq_nonneg _)
  have hax := absx x δ hδ
  have hlin : -(q * α * x) ≤ |q * α| * ((Real.exp x - 1) ^ 2 / δ + δ - x) := by
    calc -(q * α * x) ≤ |q * α * x| := neg_le_abs _
      _ = |q * α| * |x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hax (abs_nonneg _)
  have hlin0 : 0 ≤ |q * α| * ((Real.exp x - 1) ^ 2 / δ + δ - x) :=
    mul_nonneg (abs_nonneg _) ((abs_nonneg x).trans hax)
  have hconst : α * m - q * β - q * α * z ≤ K₂ := by
    have h1 : α * m ≤ |α * m| := le_abs_self _
    have h2 : -(q * β) ≤ |q * β| := neg_le_abs _
    have h3 : -(q * α * z) ≤ |q * α| * C := by
      calc -(q * α * z) ≤ |q * α * z| := neg_le_abs _
        _ = |q * α| * z := by rw [abs_mul, abs_of_nonneg hz0]
        _ ≤ |q * α| * C := mul_le_mul_of_nonneg_left hzC (abs_nonneg _)
    simp only [hK₂]; linarith
  have habs : ∀ y, expSumL T q a y ≤ ∑ k : Fin (N + 1),
      |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * y) := by
    intro y; unfold expSumL
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hexpand : expSumL T q a (z + x) + α * m - q * (α * (z + x) + β) =
      expSumL T q a (z + x) + (α * m - q * β - q * α * z) - q * α * x := by ring
  by_cases hx : |x| ≤ r₁
  · obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    have hy := hgen (z + x) (by linarith) (by linarith)
    have : 0 ≤ c₁ * ((K₀ + K₂) * (Real.exp x - 1) ^ 2 + S) := mul_nonneg hc₁ (add_nonneg hP hS0)
    linarith
  · push Not at hx
    have hg := hgap x hx
    have hK2' : K₂ ≤ c₁ * (K₂ * (Real.exp x - 1) ^ 2) := by
      calc K₂ = K₂ * 1 := (mul_one _).symm
        _ ≤ K₂ * (c₁ * (Real.exp x - 1) ^ 2) := mul_le_mul_of_nonneg_left hg hK2
        _ = _ := by ring
    have hE : expSumL T q a (z + x) ≤ c₁ * (K₀ * (Real.exp x - 1) ^ 2) + c₁ * S := by
      by_cases hx1 : x ≤ 1
      · have h1 : expSumL T q a (z + x) ≤ K₀ := (habs _).trans (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) (abs_nonneg _))
        have h2 : K₀ ≤ c₁ * (K₀ * (Real.exp x - 1) ^ 2) := by
          calc K₀ = K₀ * 1 := (mul_one _).symm
            _ ≤ K₀ * (c₁ * (Real.exp x - 1) ^ 2) := mul_le_mul_of_nonneg_left hg hK0
            _ = c₁ * (K₀ * (Real.exp x - 1) ^ 2) := by ring
        have h3 : 0 ≤ c₁ * S := mul_nonneg hc₁ hS0
        linarith
      · push Not at hx1
        have h1 : expSumL T q a (z + x) ≤ c₁ * S := by
          refine (habs _).trans ?_
          rw [hS, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have hk : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
          have e1 : Real.exp (((k : ℕ) : ℝ) * (z + x)) ≤
              Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          calc |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * (z + x))
              ≤ |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
                  (Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x)) :=
                mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
            _ = |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
                  (Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x)) * 1 :=
                (mul_one _).symm
            _ ≤ |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
                  (Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x)) *
                  (c₁ * (Real.exp x - 1) ^ 2) := mul_le_mul_of_nonneg_left hg (by positivity)
            _ = c₁ * (|a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
                  Real.exp (((k : ℕ) : ℝ) * C) *
                  (Real.exp (((k : ℕ) : ℝ) * x) * (Real.exp x - 1) ^ 2)) := by ring
        have := mul_nonneg hc₁ (mul_nonneg hK0 (sq_nonneg (Real.exp x - 1)))
        linarith
    rw [hexpand]
    have : c₁ * ((K₀ + K₂) * (Real.exp x - 1) ^ 2 + S) =
        c₁ * (K₀ * (Real.exp x - 1) ^ 2) + c₁ * S + c₁ * (K₂ * (Real.exp x - 1) ^ 2) := by ring
    linarith

noncomputable def stpQ (T : LevyTriplet) (k u : ℝ) : ℝ :=
  Real.exp (u * T.laplaceExponent (k + 2)) - 2 * Real.exp (u * T.laplaceExponent (k + 1)) +
    Real.exp (u * T.laplaceExponent k)


lemma bddInt {f : Ω → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ B) :
    Integrable f P :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω)

/-- expectation bound on `(Γ - q) g (z + X_u)` -/
lemma M (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q C ε r r₁ c₁ α β δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hr₁r : r₁ ≤ r) (hr₁1 : r₁ ≤ 1) (hc₁ : 0 ≤ c₁)
    (hgap : ∀ x : ℝ, r₁ < |x| → 1 ≤ c₁ * (Real.exp x - 1) ^ 2)
    {N : ℕ} (a : Fin (N + 1) → ℝ)
    (hgen : ∀ y : ℝ, -r ≤ y → y ≤ C + r →
      expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β) ≤ ε)
    {z : ℝ} (hz0 : 0 ≤ z) (hzC : z ≤ C) (u : ℝ≥0) :
    ∑ k : Fin (N + 1), a k * (Lv.triplet.laplaceExponent ((k : ℕ) : ℝ) - q) *
        Real.exp (((k : ℕ) : ℝ) * z) *
        Real.exp ((u : ℝ) * Lv.triplet.laplaceExponent ((k : ℕ) : ℝ)) +
      α * Lv.psiDerivZero - q * (α * (z + (u : ℝ) * Lv.psiDerivZero) + β) ≤
      ε + (c₁ * (((∑ k : Fin (N + 1), |a k * (Lv.triplet.laplaceExponent ((k : ℕ) : ℝ) - q)| *
          Real.exp (((k : ℕ) : ℝ) * (C + 1))) +
          (|α * Lv.psiDerivZero| + |q * β| + |q * α| * C)) * stpQ Lv.triplet 0 u +
        ∑ k : Fin (N + 1), |a k * (Lv.triplet.laplaceExponent ((k : ℕ) : ℝ) - q)| *
          Real.exp (((k : ℕ) : ℝ) * C) * stpQ Lv.triplet ((k : ℕ) : ℝ) u) +
      |q * α| * (stpQ Lv.triplet 0 u / δ + δ - (u : ℝ) * Lv.psiDerivZero)) := by
  set T := Lv.triplet with hT
  set m := Lv.psiDerivZero with hm
  set K₀ := ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
    Real.exp (((k : ℕ) : ℝ) * (C + 1)) with hK₀
  set K₂ := |α * m| + |q * β| + |q * α| * C with hK₂
  have hc : ∀ c : ℝ, ∫ _ : Ω, c ∂P = c := fun c => by simp
  have hlhs_int : ∀ k : Fin (N + 1), Integrable (fun ω => a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
      Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (((k : ℕ) : ℝ) * Lv.X u ω)) P :=
    fun k => (lap Lv u (Nat.cast_nonneg _)).1.const_mul _
  have hfun : (fun ω => expSumL T q a (z + Lv.X u ω)) = fun ω => ∑ k : Fin (N + 1),
      a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) * Real.exp (((k : ℕ) : ℝ) * z) *
        Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) := by
    funext ω; unfold expSumL
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, Real.exp_add]; ring
  have hLint : Integrable (fun ω => expSumL T q a (z + Lv.X u ω)) P := by
    rw [hfun]; exact integrable_finsetSum _ fun k _ => hlhs_int k
  have hL1 : ∫ ω, expSumL T q a (z + Lv.X u ω) ∂P =
      ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
        Real.exp (((k : ℕ) : ℝ) * z) * Real.exp ((u : ℝ) * T.laplaceExponent ((k : ℕ) : ℝ)) := by
    rw [hfun, integral_finsetSum _ (fun k _ => hlhs_int k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, (lap Lv u (Nat.cast_nonneg _)).2]
  have hXi := intX Lv hL u
  have hmean : ∫ ω, Lv.X u ω ∂P = (u : ℝ) * m := mean_lin Lv hL u
  have hLHSfun : (fun ω => expSumL T q a (z + Lv.X u ω) + α * m - q * (α * (z + Lv.X u ω) + β)) =
      fun ω => expSumL T q a (z + Lv.X u ω) +
        ((α * m - q * (α * z + β)) + (-(q * α)) * Lv.X u ω) := by
    funext ω; ring
  have h2i : Integrable (fun ω => (α * m - q * (α * z + β)) + (-(q * α)) * Lv.X u ω) P :=
    (integrable_const _).add (hXi.const_mul _)
  have hLHSint : Integrable
      (fun ω => expSumL T q a (z + Lv.X u ω) + α * m - q * (α * (z + Lv.X u ω) + β)) P := by
    rw [hLHSfun]; exact hLint.add h2i
  have hLHS : ∫ ω, (expSumL T q a (z + Lv.X u ω) + α * m - q * (α * (z + Lv.X u ω) + β)) ∂P =
      ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
        Real.exp (((k : ℕ) : ℝ) * z) * Real.exp ((u : ℝ) * T.laplaceExponent ((k : ℕ) : ℝ)) +
      α * m - q * (α * (z + (u : ℝ) * m) + β) := by
    rw [hLHSfun, integral_add hLint h2i, integral_add (integrable_const _) (hXi.const_mul _),
      integral_const_mul, hmean, hL1, hc]
    ring
  have hpw0 := pw Lv u (le_refl (0 : ℝ))
  have hpwk : ∀ k : Fin (N + 1), _ := fun k => pw Lv u (Nat.cast_nonneg (α := ℝ) (k : ℕ))
  have hSint : Integrable (fun ω => ∑ k : Fin (N + 1),
      |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) P :=
    integrable_finsetSum _ fun k _ => (hpwk k).1.const_mul _
  have hSeq : ∫ ω, (∑ k : Fin (N + 1),
      |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) ∂P =
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) * stpQ T ((k : ℕ) : ℝ) u := by
    rw [integral_finsetSum _ (fun k _ => (hpwk k).1.const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, (hpwk k).2]; rfl
  have hQ0 : ∫ ω, Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2 ∂P = stpQ T 0 u :=
    hpw0.2
  have hI4 : Integrable (fun ω => (K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) P := hpw0.1.const_mul _
  have hA : Integrable (fun ω => (K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) P := hI4.add hSint
  have hI6 : Integrable (fun ω =>
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ) P := hpw0.1.div_const δ
  have hI5 : Integrable (fun ω =>
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ + δ) P :=
    hI6.add (integrable_const δ)
  have hB : Integrable (fun ω =>
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ + δ - Lv.X u ω) P :=
    hI5.sub hXi
  have hI3 : Integrable (fun ω => c₁ * ((K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2))) P :=
    hA.const_mul c₁
  have hI1 : Integrable (fun ω => ε + c₁ * ((K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2))) P :=
    (integrable_const ε).add hI3
  have hI2 : Integrable (fun ω => |q * α| *
      ((Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ + δ - Lv.X u ω)) P :=
    hB.const_mul _
  have hRint : Integrable (fun ω => ε + c₁ * ((K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) +
      |q * α| * ((Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ + δ -
        Lv.X u ω)) P :=
    hI1.add hI2
  calc _ = ∫ ω, (expSumL T q a (z + Lv.X u ω) + α * m - q * (α * (z + Lv.X u ω) + β)) ∂P :=
        hLHS.symm
    _ ≤ ∫ ω, (ε + c₁ * ((K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) +
      |q * α| * ((Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ + δ -
        Lv.X u ω)) ∂P :=
        integral_mono hLHSint hRint fun ω =>
          P1 T hε hδ hr₁r hr₁1 hc₁ hgap a hgen hz0 hzC (Lv.X u ω)
    _ = _ := by
        rw [integral_add hI1 hI2, integral_add (integrable_const ε) hI3, integral_const_mul,
          integral_const_mul, integral_add hI4 hSint, integral_const_mul,
          integral_sub hI5 hXi, integral_add hI6 (integrable_const δ), integral_div, hQ0, hSeq,
          hmean, hc, hc]
        ring

/-- `E[g(z + X_h)] = Phi z` for `g = affExp α β a` -/
noncomputable def Phi (T : LevyTriplet) (α β m h : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (z : ℝ) : ℝ :=
  (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
    Real.exp (h * T.laplaceExponent ((k : ℕ) : ℝ))) + (α * (z + h * m) + β)

lemma MV (T : LevyTriplet) {q ε h₁ α β m : ℝ} (hq : 0 < q) (hε : 0 < ε)
    {N : ℕ} (a : Fin (N + 1) → ℝ) (δ : ℝ → ℝ) {z : ℝ}
    (hM : ∀ u : ℝ, 0 ≤ u → ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
      Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (u * T.laplaceExponent ((k : ℕ) : ℝ)) +
      α * m - q * (α * (z + u * m) + β) ≤ ε + δ u)
    (hδ : ∀ u : ℝ, 0 < u → u < h₁ → |δ u| ≤ ε / 2) {h : ℝ} (hh : 0 < h) (hh1 : h < h₁) :
    Real.exp (-(q * h)) * Phi T α β m h a z - affExp α β a z ≤ h * (3 / 2 * ε) := by
  set F : ℝ → ℝ := fun u => (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
    Real.exp (u * (T.laplaceExponent ((k : ℕ) : ℝ) - q))) +
      Real.exp (-(q * u)) * (α * (z + u * m) + β) with hF
  set F' : ℝ → ℝ := fun u => (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
    (Real.exp (u * (T.laplaceExponent ((k : ℕ) : ℝ) - q)) * (T.laplaceExponent ((k : ℕ) : ℝ) - q))) +
      (Real.exp (-(q * u)) * -(q * 1) * (α * (z + u * m) + β) +
        Real.exp (-(q * u)) * (α * (1 * m))) with hF'
  have hd : ∀ u, HasDerivAt F (F' u) u := by
    intro u
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), HasDerivAt
        (fun u : ℝ => a k * Real.exp (((k : ℕ) : ℝ) * z) *
          Real.exp (u * (T.laplaceExponent ((k : ℕ) : ℝ) - q)))
        (a k * Real.exp (((k : ℕ) : ℝ) * z) *
          (Real.exp (u * (T.laplaceExponent ((k : ℕ) : ℝ) - q)) *
            (T.laplaceExponent ((k : ℕ) : ℝ) - q))) u := by
      intro k _
      have h1 : HasDerivAt (fun u : ℝ => u * (T.laplaceExponent ((k : ℕ) : ℝ) - q))
          (1 * (T.laplaceExponent ((k : ℕ) : ℝ) - q)) u := (hasDerivAt_id' u).mul_const _
      have h2 := (h1.exp).const_mul (a k * Real.exp (((k : ℕ) : ℝ) * z))
      rw [one_mul] at h2
      exact h2
    have he : HasDerivAt (fun u : ℝ => Real.exp (-(q * u))) (Real.exp (-(q * u)) * -(q * 1)) u :=
      ((hasDerivAt_id' u).const_mul q).neg.exp
    have hl : HasDerivAt (fun u : ℝ => α * (z + u * m) + β) (α * (1 * m)) u :=
      ((((hasDerivAt_id' u).mul_const m).const_add z).const_mul α).add_const β
    exact (HasDerivAt.fun_sum hk).add (he.mul hl)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope F F' hh
    (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => hd u)
  have hFh : F h = Real.exp (-(q * h)) * Phi T α β m h a z := by
    have hs : (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
        Real.exp (h * (T.laplaceExponent ((k : ℕ) : ℝ) - q))) =
        Real.exp (-(q * h)) * ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
          Real.exp (h * T.laplaceExponent ((k : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show h * (T.laplaceExponent ((k : ℕ) : ℝ) - q) =
        h * T.laplaceExponent ((k : ℕ) : ℝ) + -(q * h) by ring, Real.exp_add]
      ring
    simp only [hF, Phi]
    rw [hs]; ring
  have hF0 : F 0 = affExp α β a z := by
    simp only [hF, affExp, expSum, zero_mul, Real.exp_zero, mul_one, neg_zero, add_zero,
      mul_zero, one_mul]
    ring
  have hF'ξ : F' ξ = Real.exp (-(q * ξ)) * (∑ k : Fin (N + 1),
      a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
      Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (ξ * T.laplaceExponent ((k : ℕ) : ℝ)) +
      α * m - q * (α * (z + ξ * m) + β)) := by
    have hs : (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
        (Real.exp (ξ * (T.laplaceExponent ((k : ℕ) : ℝ) - q)) *
          (T.laplaceExponent ((k : ℕ) : ℝ) - q))) =
        Real.exp (-(q * ξ)) * ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
          Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (ξ * T.laplaceExponent ((k : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show ξ * (T.laplaceExponent ((k : ℕ) : ℝ) - q) =
        ξ * T.laplaceExponent ((k : ℕ) : ℝ) + -(q * ξ) by ring, Real.exp_add]
      ring
    simp only [hF']
    rw [hs]; ring
  have hbound : F' ξ ≤ 3 / 2 * ε := by
    rw [hF'ξ]
    have h1 := hM ξ hξ.1.le
    have h2 := hδ ξ hξ.1 (hξ.2.trans hh1)
    have hnn : 0 ≤ ε + δ ξ := by linarith [neg_abs_le (δ ξ)]
    have hexp : Real.exp (-(q * ξ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hξ.1])
    calc _ ≤ Real.exp (-(q * ξ)) * (ε + δ ξ) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ ε + δ ξ := mul_le_of_le_one_left hnn hexp
      _ ≤ 3 / 2 * ε := by linarith [le_abs_self (δ ξ)]
  have hdiff : F h - F 0 = h * F' ξ := by
    rw [hξeq, sub_zero]; field_simp
  calc _ = F h - F 0 := by rw [hFh, hF0]
    _ = h * F' ξ := hdiff
    _ ≤ h * (3 / 2 * ε) := mul_le_mul_of_nonneg_left hbound hh.le

lemma Ttail {C s₁ α β : ℝ} {N : ℕ} (a : Fin (N + 1) → ℝ) {z x θ : ℝ} (hz0 : 0 ≤ z)
    (hzC : z ≤ C) (hθ : 0 ≤ θ) :
    |linExt (affExp α β a) (C + 1) s₁ (z + x) - affExp α β a (z + x)| ≤
      (|affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
        ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C)) *
        Real.exp (-θ) * Real.exp (((N : ℝ) + 1 + θ) * x) := by
  set S := ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hC0 : 0 ≤ C := le_trans hz0 hzC
  have hBt : 0 ≤ |affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| + S := by positivity
  unfold linExt
  split_ifs with hle
  · simp only [sub_self, abs_zero]; positivity
  · push Not at hle
    have hx : 1 < x := by linarith
    set m : ℝ := (N : ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith
    have hemx : 1 ≤ Real.exp (m * x) := Real.one_le_exp (by nlinarith)
    have hxle : x ≤ Real.exp (m * x) := by
      have := Real.add_one_le_exp (m * x); nlinarith
    have hg : |expSum a (z + x)| ≤ S * Real.exp (m * x) := by
      unfold expSum
      calc |∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * (z + x))|
          ≤ ∑ k : Fin (N + 1), |a k * Real.exp (((k : ℕ) : ℝ) * (z + x))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (m * x) :=
            Finset.sum_le_sum fun k _ => by
              rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
              have hkN : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp k.2
              nlinarith
        _ = S * Real.exp (m * x) := by rw [hS, Finset.sum_mul]
    have hzx : 0 < z + x := by linarith
    have haff : |affExp α β a (z + x)| ≤ (|α| * (C + 1) + |β| + S) * Real.exp (m * x) := by
      unfold affExp
      have h1 : |α * (z + x) + β + expSum a (z + x)| ≤
          |α| * (z + x) + |β| + |expSum a (z + x)| := by
        calc _ ≤ |α * (z + x) + β| + |expSum a (z + x)| := abs_add_le _ _
          _ ≤ |α * (z + x)| + |β| + |expSum a (z + x)| := by
              linarith [abs_add_le (α * (z + x)) β]
          _ = _ := by rw [abs_mul, abs_of_pos hzx]
      have hCe : C ≤ C * Real.exp (m * x) := le_mul_of_one_le_right hC0 hemx
      have h2 : z + x ≤ (C + 1) * Real.exp (m * x) := by linarith
      have h3 : |α| * (z + x) ≤ |α| * ((C + 1) * Real.exp (m * x)) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h4 : |β| ≤ |β| * Real.exp (m * x) := le_mul_of_one_le_right (abs_nonneg _) hemx
      linarith
    have hmid : |s₁ * (z + x - (C + 1))| ≤ |s₁| * Real.exp (m * x) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_pos (by linarith)]
      linarith
    have hA : |affExp α β a (C + 1)| ≤ |affExp α β a (C + 1)| * Real.exp (m * x) :=
      le_mul_of_one_le_right (abs_nonneg _) hemx
    have htri : |affExp α β a (C + 1) + s₁ * (z + x - (C + 1)) - affExp α β a (z + x)| ≤
        |affExp α β a (C + 1)| + |s₁ * (z + x - (C + 1))| + |affExp α β a (z + x)| := by
      apply abs_le.mpr
      constructor
      · linarith [neg_abs_le (affExp α β a (C + 1)), neg_abs_le (s₁ * (z + x - (C + 1))),
          le_abs_self (affExp α β a (z + x))]
      · linarith [le_abs_self (affExp α β a (C + 1)), le_abs_self (s₁ * (z + x - (C + 1))),
          neg_abs_le (affExp α β a (z + x))]
    have hshift : Real.exp (m * x) ≤ Real.exp (-θ) * Real.exp ((m + θ) * x) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    calc _ ≤ |affExp α β a (C + 1)| + |s₁ * (z + x - (C + 1))| + |affExp α β a (z + x)| := htri
      _ ≤ (|affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| + S) * Real.exp (m * x) := by
          linarith
      _ ≤ (|affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| + S) *
            (Real.exp (-θ) * Real.exp ((m + θ) * x)) :=
          mul_le_mul_of_nonneg_left hshift hBt
      _ = _ := by ring

lemma chernoff {K Bt ε m h : ℝ} (hK : 0 ≤ K) (hBt : 0 ≤ Bt) (hε : 0 < ε)
    (hm : 0 ≤ m) (hh : 0 < h) (hh1 : h ≤ 1)
    (hh2 : h ≤ ε / (48 * (Bt + 1) * Real.exp (K * (1 + 2 * m ^ 2) + 2 * K)))
    {ψv : ℝ} (hψv : ψv ≤ K * (1 + (m + (Real.sqrt h)⁻¹) ^ 2)) :
    Bt * Real.exp (-(Real.sqrt h)⁻¹) * Real.exp (h * ψv) ≤ h * (ε / 2) := by
  set θ := (Real.sqrt h)⁻¹ with hθdef
  have hθ0 : 0 < θ := inv_pos.mpr (Real.sqrt_pos.mpr hh)
  have hθ2 : θ ^ 2 * h = 1 := by
    rw [hθdef, inv_pow, Real.sq_sqrt hh.le]; field_simp
  set K₁ := K * (1 + 2 * m ^ 2) + 2 * K with hK₁
  have hexp1 : h * ψv ≤ K₁ := by
    have hsq : (m + θ) ^ 2 ≤ 2 * m ^ 2 + 2 * θ ^ 2 := by nlinarith [sq_nonneg (m - θ)]
    have hKm : 0 ≤ K * (1 + 2 * m ^ 2) := by positivity
    calc h * ψv ≤ h * (K * (1 + (m + θ) ^ 2)) := mul_le_mul_of_nonneg_left hψv hh.le
      _ ≤ h * (K * (1 + 2 * m ^ 2 + 2 * θ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hK) hh.le
      _ = h * (K * (1 + 2 * m ^ 2)) + 2 * K * (θ ^ 2 * h) := by ring
      _ ≤ K₁ := by
          rw [hθ2]
          nlinarith [mul_le_mul_of_nonneg_right hh1 hKm]
  have hexpθ : Real.exp (-θ) ≤ 24 * h ^ 2 := by
    have h4 := Real.pow_div_factorial_le_exp θ hθ0.le 4
    norm_num [Nat.factorial] at h4
    have hθ4 : h ^ 2 * θ ^ 4 = 1 := by
      rw [show h ^ 2 * θ ^ 4 = (θ ^ 2 * h) ^ 2 by ring, hθ2]; norm_num
    have h1 : 1 ≤ 24 * h ^ 2 * Real.exp θ := by
      calc (1 : ℝ) = 24 * h ^ 2 * (θ ^ 4 / 24) := by rw [← hθ4]; ring
        _ ≤ 24 * h ^ 2 * Real.exp θ := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hE : Real.exp (-θ) * Real.exp θ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-θ) = Real.exp (-θ) * 1 := by ring
      _ ≤ Real.exp (-θ) * (24 * h ^ 2 * Real.exp θ) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 24 * h ^ 2 * (Real.exp (-θ) * Real.exp θ) := by ring
      _ = 24 * h ^ 2 := by rw [hE, mul_one]
  have hden : 0 < 48 * (Bt + 1) * Real.exp K₁ := by positivity
  have hh2' : h * (48 * (Bt + 1) * Real.exp K₁) ≤ ε := (le_div_iff₀ hden).mp hh2
  have heK : 0 < Real.exp K₁ := Real.exp_pos _
  calc Bt * Real.exp (-θ) * Real.exp (h * ψv) ≤ Bt * (24 * h ^ 2) * Real.exp K₁ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexpθ hBt) (Real.exp_le_exp.mpr hexp1)
          (Real.exp_pos _).le (by positivity)
    _ ≤ (Bt + 1) * (24 * h ^ 2) * Real.exp K₁ := by
        have : 0 ≤ 24 * h ^ 2 * Real.exp K₁ := by positivity
        nlinarith
    _ = h * (24 * (Bt + 1) * Real.exp K₁ * h) := by ring
    _ ≤ h * (ε / 2) := mul_le_mul_of_nonneg_left (by nlinarith) hh.le


end AvramDividend.BailOut.VF.StepAux

namespace AvramDividend.BailOut.VF.StepAux

open AvramDividend.BailOut AvramDividend.BailOut.VF

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

lemma expect_eq (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {C : ℝ} (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) {s t : ℝ≥0} (hst : s < t)
    {V Z : Ω → ℝ} (hV : Measurable[𝓕 s] V) (hZ : Measurable[𝓕 s] Z)
    (hV01 : ∀ ω, V ω = 0 ∨ V ω = 1) (hZb : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ C) :
    Integrable (fun ω => V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) P ∧
    ∫ ω, V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P =
      ∫ ω, V ω * Phi Lv.triplet α β Lv.psiDerivZero ((t : ℝ) - s) a (Z ω) ∂P ∧
    Integrable (fun ω => V ω * Phi Lv.triplet α β Lv.psiDerivZero ((t : ℝ) - s) a (Z ω)) P ∧
    Integrable (fun ω => V ω * affExp α β a (Z ω)) P := by
  set T := Lv.triplet with hT
  set mm := Lv.psiDerivZero with hmm
  have hVm : Measurable V := hV.mono (𝓕.le s) le_rfl
  have hZm : Measurable Z := hZ.mono (𝓕.le s) le_rfl
  have hΔm : Measurable (fun ω => Lv.X t ω - Lv.X s ω) :=
    (StepAux.Xm Lv t).sub (StepAux.Xm Lv s)
  have hV1 : ∀ ω, |V ω| ≤ 1 := fun ω => by rcases hV01 ω with h | h <;> simp [h]
  have hVint : Integrable V P := bddInt hVm hV1
  -- the weights `V e^{kZ}`
  have hWm : ∀ k : Fin (N + 1),
      Measurable[𝓕 s] (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) :=
    fun k => hV.mul (Real.measurable_exp.comp (measurable_const.mul hZ))
  have hWb : ∀ k : Fin (N + 1), ∀ ω, |V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)| ≤
      Real.exp (((k : ℕ) : ℝ) * C) := by
    intro k ω
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |V ω| * Real.exp (((k : ℕ) : ℝ) * Z ω) ≤ 1 * Real.exp (((k : ℕ) : ℝ) * C) :=
        mul_le_mul (hV1 ω) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hZb ω).2 (Nat.cast_nonneg _))) (Real.exp_pos _).le
          zero_le_one
      _ = _ := one_mul _
  have hWmeas : ∀ k : Fin (N + 1),
      Measurable (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) :=
    fun k => (hWm k).mono (𝓕.le s) le_rfl
  have hWint : ∀ k : Fin (N + 1),
      Integrable (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) P := fun k =>
    bddInt (hWmeas k) (hWb k)
  have hAm : Measurable (fun ω => V ω * (α * Z ω + β)) :=
    hVm.mul ((measurable_const.mul hZm).add measurable_const)
  have hAb : ∀ ω, |V ω * (α * Z ω + β)| ≤ |α| * C + |β| := by
    intro ω; rw [abs_mul]
    have h1 : |α * Z ω + β| ≤ |α| * C + |β| := by
      calc |α * Z ω + β| ≤ |α * Z ω| + |β| := abs_add_le _ _
        _ = |α| * Z ω + |β| := by rw [abs_mul, abs_of_nonneg (hZb ω).1]
        _ ≤ |α| * C + |β| := by nlinarith [abs_nonneg α, (hZb ω).2]
    calc |V ω| * |α * Z ω + β| ≤ 1 * (|α| * C + |β|) :=
        mul_le_mul (hV1 ω) h1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hAint : Integrable (fun ω => V ω * (α * Z ω + β)) P := bddInt hAm hAb
  -- increments
  have hprod : ∀ k : Fin (N + 1), Integrable (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
      Real.exp (((k : ℕ) : ℝ) * (Lv.X t ω - Lv.X s ω))) P := fun k =>
    (incr_exp Lv hst.le (Nat.cast_nonneg (α := ℝ) (k : ℕ))).1.bdd_mul
      (hWmeas k).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb k ω)
  have hstep : ∀ k : Fin (N + 1), ∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
      Real.exp (((k : ℕ) : ℝ) * (Lv.X t ω - Lv.X s ω)) ∂P =
      (∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P) *
        Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ)) := by
    intro k
    rw [factor Lv hst.le _ (hWm k) (fun x => Real.exp (((k : ℕ) : ℝ) * x)) (by fun_prop),
      (incr_exp Lv hst.le (Nat.cast_nonneg (α := ℝ) (k : ℕ))).2]
  have hΔint : Integrable (fun ω => Lv.X t ω - Lv.X s ω) P :=
    (incr_ident Lv hst.le).integrable_iff.mpr (intX Lv hL _)
  have hmeanΔ : ∫ ω, (Lv.X t ω - Lv.X s ω) ∂P = ((t : ℝ) - s) * mm := by
    rw [(incr_ident Lv hst.le).integral_eq, mean_lin Lv hL, NNReal.coe_sub hst.le]
  have hVΔ : ∫ ω, V ω * (Lv.X t ω - Lv.X s ω) ∂P = (∫ ω, V ω ∂P) * (((t : ℝ) - s) * mm) := by
    rw [← hmeanΔ]; exact factor Lv hst.le V hV (fun x => x) measurable_id
  have hVΔint : Integrable (fun ω => V ω * (Lv.X t ω - Lv.X s ω)) P :=
    hΔint.bdd_mul hVm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hV1 ω)
  -- `E[V g(Z + Δ)]`
  have hsumA : Integrable (fun ω => ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
      Real.exp (((k : ℕ) : ℝ) * (Lv.X t ω - Lv.X s ω)))) P :=
    integrable_finsetSum _ fun k _ => (hprod k).const_mul _
  have hfunA : (fun ω => V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) = fun ω =>
      (V ω * (α * Z ω + β) + α * (V ω * (Lv.X t ω - Lv.X s ω))) +
      ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
        Real.exp (((k : ℕ) : ℝ) * (Lv.X t ω - Lv.X s ω))) := by
    funext ω
    have e : V ω * expSum a (Z ω + (Lv.X t ω - Lv.X s ω)) =
        ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
          Real.exp (((k : ℕ) : ℝ) * (Lv.X t ω - Lv.X s ω))) := by
      unfold expSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_add, Real.exp_add]; ring
    rw [← e]; unfold affExp; ring
  have hA2 : Integrable (fun ω => V ω * (α * Z ω + β) + α * (V ω * (Lv.X t ω - Lv.X s ω))) P :=
    hAint.add (hVΔint.const_mul α)
  have hintA : Integrable (fun ω => V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) P := by
    rw [hfunA]; exact hA2.add hsumA
  have hEA : ∫ ω, V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P =
      (∫ ω, V ω * (α * Z ω + β) ∂P + α * ((∫ ω, V ω ∂P) * (((t : ℝ) - s) * mm))) +
      ∑ k : Fin (N + 1), a k * ((∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P) *
        Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ))) := by
    rw [hfunA, integral_add hA2 hsumA, integral_add hAint (hVΔint.const_mul α),
      integral_const_mul, hVΔ, integral_finsetSum _ (fun k _ => (hprod k).const_mul _)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, hstep k]
  -- `E[V Φ(Z)]`
  have hsumΦ : Integrable (fun ω => ∑ k : Fin (N + 1), a k * (V ω *
      Real.exp (((k : ℕ) : ℝ) * Z ω) *
      Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ)))) P :=
    integrable_finsetSum _ fun k _ => ((hWint k).mul_const _).const_mul _
  have hfunΦ : (fun ω => V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω)) = fun ω =>
      (V ω * (α * Z ω + β) + (α * (((t : ℝ) - s) * mm)) * V ω) +
      ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
        Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ))) := by
    funext ω
    have e : V ω * ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * Z ω) *
        Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ)) =
        ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
          Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [← e]; unfold Phi; ring
  have hΦ2 : Integrable (fun ω => V ω * (α * Z ω + β) + (α * (((t : ℝ) - s) * mm)) * V ω) P :=
    hAint.add (hVint.const_mul _)
  have hintΦ : Integrable (fun ω => V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω)) P := by
    rw [hfunΦ]; exact hΦ2.add hsumΦ
  have hEΦ : ∫ ω, V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω) ∂P =
      (∫ ω, V ω * (α * Z ω + β) ∂P + (α * (((t : ℝ) - s) * mm)) * ∫ ω, V ω ∂P) +
      ∑ k : Fin (N + 1), a k * ((∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P) *
        Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ))) := by
    rw [hfunΦ, integral_add hΦ2 hsumΦ, integral_add hAint (hVint.const_mul _),
      integral_const_mul, integral_finsetSum _ (fun k _ => ((hWint k).mul_const _).const_mul _)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_mul_const]
  have hEAΦ : ∫ ω, V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P =
      ∫ ω, V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω) ∂P := by
    rw [hEA, hEΦ]; ring
  -- `E[V g(Z)]`
  have hsumg : Integrable (fun ω =>
      ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω))) P :=
    integrable_finsetSum _ fun k _ => (hWint k).const_mul _
  have hfung : (fun ω => V ω * affExp α β a (Z ω)) = fun ω =>
      V ω * (α * Z ω + β) + ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) := by
    funext ω
    have e : V ω * expSum a (Z ω) =
        ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) := by
      unfold expSum; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [← e]; unfold affExp; ring
  have hintg : Integrable (fun ω => V ω * affExp α β a (Z ω)) P := by
    rw [hfung]; exact hAint.add hsumg
  exact ⟨hintA, hEAΦ, hintΦ, hintg⟩

lemma main_part (T : LevyTriplet) {q C ε h₁ mm : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (δf : ℝ → ℝ)
    (hMb : ∀ z : ℝ, 0 ≤ z → z ≤ C → ∀ u : ℝ, 0 ≤ u →
      ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
        Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (u * T.laplaceExponent ((k : ℕ) : ℝ)) +
        α * mm - q * (α * (z + u * mm) + β) ≤ ε + δf u)
    (hδb : ∀ u : ℝ, 0 < u → u < h₁ → |δf u| ≤ ε / 2) {s t : ℝ≥0} (hh : 0 < (t : ℝ) - s)
    (hh1 : (t : ℝ) - s < h₁) {V Z : Ω → ℝ}
    (hV01 : ∀ ω, V ω = 0 ∨ V ω = 1) (hZb : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ C)
    (hintΦ : Integrable (fun ω => V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω)) P)
    (hintg : Integrable (fun ω => V ω * affExp α β a (Z ω)) P) :
    Real.exp (-(q * ((t : ℝ) - s))) *
      ∫ ω, V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω) ∂P -
      ∫ ω, V ω * affExp α β a (Z ω) ∂P ≤ ((t : ℝ) - s) * (3 / 2 * ε) := by
  have hpt : ∀ ω, V ω * (Real.exp (-(q * ((t : ℝ) - s))) *
      Phi T α β mm ((t : ℝ) - s) a (Z ω) - affExp α β a (Z ω)) ≤
      ((t : ℝ) - s) * (3 / 2 * ε) := by
    intro ω
    rcases hV01 ω with h0 | h1
    · rw [h0, zero_mul]; positivity
    · rw [h1, one_mul]
      exact MV T hq hε a δf (hMb (Z ω) (hZb ω).1 (hZb ω).2) hδb hh hh1
  have hfunC : (fun ω => V ω * (Real.exp (-(q * ((t : ℝ) - s))) *
      Phi T α β mm ((t : ℝ) - s) a (Z ω) - affExp α β a (Z ω))) = fun ω =>
      Real.exp (-(q * ((t : ℝ) - s))) * (V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω)) -
        V ω * affExp α β a (Z ω) := by
    funext ω; ring
  have hintC : Integrable (fun ω => V ω * (Real.exp (-(q * ((t : ℝ) - s))) *
      Phi T α β mm ((t : ℝ) - s) a (Z ω) - affExp α β a (Z ω))) P := by
    rw [hfunC]; exact (hintΦ.const_mul _).sub hintg
  have hmain : Real.exp (-(q * ((t : ℝ) - s))) *
      ∫ ω, V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω) ∂P -
      ∫ ω, V ω * affExp α β a (Z ω) ∂P ≤ ((t : ℝ) - s) * (3 / 2 * ε) := by
    have := integral_mono hintC (integrable_const _) hpt
    rw [hfunC, integral_sub (hintΦ.const_mul _) hintg, integral_const_mul] at this
    simpa using this
  exact hmain

lemma tail_part (Lv : SpectrallyNegativeLevy P 𝓕) {q C ε K : ℝ} (hq : 0 < q) (hC : 0 < C) (hε : 0 < ε)
    (hK0 : 0 ≤ K) (hK : ∀ θ : ℝ, 0 ≤ θ → Lv.triplet.laplaceExponent θ ≤ K * (1 + θ ^ 2))
    (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (s₁ : ℝ) {s t : ℝ≥0} (hst : s < t)
    (hh2 : (t : ℝ) - s < min 1 (ε / (48 * ((|affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
      ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C)) + 1) *
      Real.exp (K * (1 + 2 * ((N : ℝ) + 1) ^ 2) + 2 * K))))
    {V Z : Ω → ℝ} (hV : Measurable[𝓕 s] V) (hZ : Measurable[𝓕 s] Z)
    (hV01 : ∀ ω, V ω = 0 ∨ V ω = 1) (hZb : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ C) :
    Integrable (fun ω => V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)))) P ∧
    Real.exp (-(q * ((t : ℝ) - s))) * ∫ ω, V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) ∂P ≤
      ((t : ℝ) - s) * (ε / 2) := by
  set T := Lv.triplet with hT
  set mN : ℝ := (N : ℝ) + 1 with hmN
  have hm0 : 0 ≤ mN := by positivity
  have hBt0 : 0 ≤ |affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
      ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) := by
    have : 0 ≤ ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    positivity
  set Bt : ℝ := |affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
      ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) with hBt
  have hst' : (s : ℝ) < t := hst
  have hh : 0 < (t : ℝ) - s := sub_pos.mpr hst'
  have hVm : Measurable V := hV.mono (𝓕.le s) le_rfl
  have hZm : Measurable Z := hZ.mono (𝓕.le s) le_rfl
  have hΔm : Measurable (fun ω => Lv.X t ω - Lv.X s ω) :=
    (Xm Lv t).sub (Xm Lv s)
  have hV1 : ∀ ω, |V ω| ≤ 1 := fun ω => by rcases hV01 ω with h | h <;> simp [h]
  have hgc : Continuous (affExp α β a) := by
    have : affExp α β a = fun y => α * y + β + expSum a y := rfl
    rw [this]; unfold expSum; fun_prop
  have hGm : Measurable (linExt (affExp α β a) (C + 1) s₁) := by
    unfold linExt
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      hgc.measurable (by fun_prop)
  set θ : ℝ := (Real.sqrt ((t : ℝ) - s))⁻¹ with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hTb : ∀ θ' : ℝ, 0 ≤ θ' → ∀ ω, |V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)))| ≤
      Bt * Real.exp (-θ') * Real.exp ((mN + θ') * (Lv.X t ω - Lv.X s ω)) := by
    intro θ' hθ' ω
    rw [abs_mul]
    calc _ ≤ 1 * (Bt * Real.exp (-θ') * Real.exp ((mN + θ') * (Lv.X t ω - Lv.X s ω))) :=
          mul_le_mul (hV1 ω) (Ttail a (hZb ω).1 (hZb ω).2 hθ') (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hTm : Measurable (fun ω => V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)))) :=
    hVm.mul ((hGm.comp (hZm.add hΔm)).sub (hgc.measurable.comp (hZm.add hΔm)))
  have hTint : Integrable (fun ω => V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)))) P :=
    ((incr_exp Lv hst.le (show 0 ≤ mN + 0 by linarith)).1.const_mul
      (Bt * Real.exp (-0))).mono' hTm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hTb 0 le_rfl ω)
  have hTle : ∫ ω, V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) ∂P ≤
      Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * T.laplaceExponent (mN + θ)) := by
    have hi := incr_exp Lv hst.le (show 0 ≤ mN + θ by positivity)
    calc _ ≤ ∫ ω, Bt * Real.exp (-θ) * Real.exp ((mN + θ) * (Lv.X t ω - Lv.X s ω)) ∂P :=
          integral_mono hTint (hi.1.const_mul _) fun ω => (le_abs_self _).trans (hTb θ hθ0 ω)
      _ = _ := by rw [integral_const_mul, hi.2]
  have hchern := chernoff hK0 hBt0 hε hm0 hh (hh2.le.trans (min_le_left _ _))
    (hh2.le.trans (min_le_right _ _)) (hK (mN + θ) (by positivity))
  refine ⟨hTint, ?_⟩
  have hBnd0 : 0 ≤ Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * T.laplaceExponent (mN + θ)) :=
    mul_nonneg (mul_nonneg hBt0 (Real.exp_pos _).le) (Real.exp_pos _).le
  have hexp1 : Real.exp (-(q * ((t : ℝ) - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc _ ≤ Real.exp (-(q * ((t : ℝ) - s))) *
        (Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * T.laplaceExponent (mN + θ))) :=
        mul_le_mul_of_nonneg_left hTle (Real.exp_pos _).le
    _ ≤ Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * T.laplaceExponent (mN + θ)) :=
        mul_le_of_le_one_left hBnd0 hexp1
    _ ≤ _ := hchern

end AvramDividend.BailOut.VF.StepAux


namespace AvramDividend.BailOut.VF

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem step_affine (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {C ε r : ℝ} (hC : 0 < C) (hε : 0 < ε) (hr : 0 < r)
    (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ)
    (hgen : ∀ y : ℝ, -r ≤ y → y ≤ C + r →
      expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β) ≤ ε)
    (s₁ : ℝ) :
    StepProp Lv q C ε (affExp α β a) (linExt (affExp α β a) (C + 1) s₁) := by
  obtain ⟨K, hK0, hK⟩ := StepAux.psi_bound Lv
  set T := Lv.triplet with hT
  set mm := Lv.psiDerivZero with hmm
  set r₁ : ℝ := min r 1 with hr₁def
  have hr₁0 : 0 < r₁ := lt_min hr one_pos
  have hd0 : 0 < 1 - Real.exp (-r₁) := by
    have := Real.exp_lt_exp.mpr (show -r₁ < 0 by linarith)
    rw [Real.exp_zero] at this; linarith
  set c₁ : ℝ := ((1 - Real.exp (-r₁)) ^ 2)⁻¹ with hc₁def
  have hc₁ : 0 ≤ c₁ := by positivity
  have hgap : ∀ x : ℝ, r₁ < |x| → 1 ≤ c₁ * (Real.exp x - 1) ^ 2 := by
    intro x hx
    have h1 := StepAux.gap hr₁0 hx
    calc (1 : ℝ) = c₁ * (1 - Real.exp (-r₁)) ^ 2 := by
          rw [hc₁def, inv_mul_cancel₀ (by positivity)]
      _ ≤ c₁ * (Real.exp x - 1) ^ 2 := mul_le_mul_of_nonneg_left h1 hc₁
  set K₀ := ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
    Real.exp (((k : ℕ) : ℝ) * (C + 1)) with hK₀
  set K₂ := |α * mm| + |q * β| + |q * α| * C with hK₂
  set δ : ℝ := ε / (4 * (|q * α| + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδε : |q * α| * δ ≤ ε / 4 := by
    have h4 : δ * (4 * (|q * α| + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [abs_nonneg (q * α)]
  set δf : ℝ → ℝ := fun u => c₁ * ((K₀ + K₂) * StepAux.stpQ T 0 u +
    ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
      Real.exp (((k : ℕ) : ℝ) * C) * StepAux.stpQ T ((k : ℕ) : ℝ) u) +
    |q * α| * (StepAux.stpQ T 0 u / δ + δ - u * mm) with hδf
  have hδc : Continuous δf := by simp only [hδf, StepAux.stpQ]; fun_prop
  have hQ0 : ∀ k : ℝ, StepAux.stpQ T k 0 = 0 := fun k => by norm_num [StepAux.stpQ]
  have hδ0 : δf 0 = |q * α| * δ := by simp only [hδf, hQ0]; simp
  obtain ⟨h₁, hh₁, hh₁'⟩ := Metric.continuousAt_iff.mp hδc.continuousAt (ε / 4) (by linarith)
  have hδb : ∀ u : ℝ, 0 < u → u < h₁ → |δf u| ≤ ε / 2 := by
    intro u hu hu1
    have := hh₁' (x := u) (by rw [Real.dist_eq, sub_zero, abs_of_pos hu]; exact hu1)
    rw [Real.dist_eq, hδ0] at this
    have h0 : 0 ≤ |q * α| * δ := by positivity
    calc |δf u| = |(δf u - |q * α| * δ) + |q * α| * δ| := by ring_nf
      _ ≤ |δf u - |q * α| * δ| + |(|q * α| * δ)| := abs_add_le _ _
      _ ≤ ε / 2 := by rw [abs_of_nonneg h0]; linarith
  have hBt0 : 0 ≤ |affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
      ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) := by
    have : 0 ≤ ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    positivity
  set h₂ : ℝ := min 1 (ε / (48 * ((|affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
      ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C)) + 1) *
      Real.exp (K * (1 + 2 * ((N : ℝ) + 1) ^ 2) + 2 * K))) with hh₂def
  have hh₂ : 0 < h₂ := lt_min one_pos (by positivity)
  have hMb : ∀ z : ℝ, 0 ≤ z → z ≤ C → ∀ u : ℝ, 0 ≤ u →
      ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
        Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (u * T.laplaceExponent ((k : ℕ) : ℝ)) +
        α * mm - q * (α * (z + u * mm) + β) ≤ ε + δf u := fun z hz0 hzC u hu =>
    StepAux.M Lv hL hε hδ (min_le_left r 1) (min_le_right r 1) hc₁ hgap a hgen hz0 hzC ⟨u, hu⟩
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, ?_⟩
  intro s t hst hlt V Z hV hZ hV01 hZb
  have hst' : (s : ℝ) < t := hst
  have hh : 0 < (t : ℝ) - s := sub_pos.mpr hst'
  have hh1 : (t : ℝ) - s < h₁ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hh2 : (t : ℝ) - s < h₂ := lt_of_lt_of_le hlt (min_le_right _ _)
  obtain ⟨hintA, hEAΦ, hintΦ, hintg⟩ := StepAux.expect_eq Lv hL α β a hst hV hZ hV01 hZb
  have hmain := StepAux.main_part T hq hε α β a δf hMb hδb hh hh1 hV01 hZb hintΦ hintg
  obtain ⟨hTint, htail⟩ := StepAux.tail_part Lv hq hC hε hK0 hK α β a s₁ hst hh2 hV hZ hV01 hZb
  have hfull : (fun ω => V ω * linExt (affExp α β a) (C + 1) s₁ (Z ω + (Lv.X t ω - Lv.X s ω))) =
      fun ω => V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)) +
        V ω * (linExt (affExp α β a) (C + 1) s₁
        (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) := by
    funext ω; ring
  refine ⟨by rw [hfull]; exact hintA.add hTint, ?_⟩
  rw [hfull, integral_add hintA hTint, hEAΦ, mul_add]
  linarith


/-- Lower version (apply `step_affine` to `-g`). -/
theorem step_affine_lower (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {C ε r : ℝ} (hC : 0 < C) (hε : 0 < ε) (hr : 0 < r)
    (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ)
    (hgen : ∀ y : ℝ, -r ≤ y → y ≤ C + r →
      -ε ≤ expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β))
    (s₁ : ℝ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (s t : ℝ≥0), s < t → (t : ℝ) - s < h₀ →
      ∀ (V Z : Ω → ℝ), Measurable[𝓕 s] V → Measurable[𝓕 s] Z →
        (∀ ω, V ω = 0 ∨ V ω = 1) → (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ C) →
        Integrable (fun ω => V ω * linExt (affExp α β a) (C + 1) s₁
          (Z ω + (Lv.X t ω - Lv.X s ω))) P ∧
        -(((t : ℝ) - s) * (2 * ε)) ≤
          Real.exp (-(q * ((t : ℝ) - s))) *
            ∫ ω, V ω * linExt (affExp α β a) (C + 1) s₁ (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P -
          ∫ ω, V ω * affExp α β a (Z ω) ∂P := by
  have hnL : ∀ y, expSumL Lv.triplet q (fun k => -a k) y = -expSumL Lv.triplet q a y := by
    intro y; unfold expSumL; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hnS : ∀ y, expSum (fun k => -a k) y = -expSum a y := by
    intro y; unfold expSum; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hnA : ∀ y, affExp (-α) (-β) (fun k => -a k) y = -affExp α β a y := by
    intro y; unfold affExp; rw [hnS]; ring
  have hnG : ∀ y, linExt (affExp (-α) (-β) (fun k => -a k)) (C + 1) (-s₁) y =
      -linExt (affExp α β a) (C + 1) s₁ y := by
    intro y; unfold linExt; split_ifs <;> simp only [hnA] <;> ring
  obtain ⟨h₀, hh₀, H⟩ := step_affine Lv hL hq hC hε hr (-α) (-β) (fun k => -a k)
    (fun y hy1 hy2 => by
      have e : expSumL Lv.triplet q (fun k => -a k) y + -α * Lv.psiDerivZero -
          q * (-α * y + -β) =
          -(expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β)) := by
        rw [hnL]; ring
      rw [e]; linarith [hgen y hy1 hy2]) (-s₁)
  refine ⟨h₀, hh₀, fun s t hst hlt V Z hV hZ hV01 hZb => ?_⟩
  obtain ⟨hi, hle⟩ := H s t hst hlt V Z hV hZ hV01 hZb
  simp only [hnG, hnA, mul_neg, integral_neg] at hi hle
  refine ⟨?_, by linarith⟩
  refine hi.neg.congr (ae_of_all _ fun ω => ?_)
  simp

end AvramDividend.BailOut.VF



/-!
# VF module Approx: construction of the approximant `g = φ y + β + expSum`

Generic, reusable pieces (also intended for the Theorem 1 / double-barrier proof):
* `approx_affine_core`: a `C²` function that is affine (`α y + β`) on a left half-line is
  approximated in `C²` on `(-∞, M]` by `α y + β + expSum a` (sibling lemma
  `AD3.exists_expSum_C2_approx`, platform d0cf3922 `AvramDividend.Classical.expSum_C2_approx_left_support`,
  applied to `F - α y - β`).
* `generator_close`: the generator of a `C²` function with `|D|,|D'|,|D''| ≤ η` on `(-∞, M]` is
  `≤ η · genConst` at points `y ≤ M` (jumps are downward).
* `generator_affExp`: generator of `affExp` = `expSumL + α E[X_1]` (needs `E[X_1] = c + ∫_{y≤-1} y ν(dy)`,
  i.e. `ψ'(0+) = E X_1`; and `e^{ky}` has generator `ψ(k) e^{ky}`).

Bail-out specific: `approx_bailout`. Suggested construction (coordinator): shift `w_r(y)=w(y+r)`,
`A(y) = w 0 + φ (y + r)` (so `w_r = A` on `y ≤ -r`), smooth cutoff `χ` (`0` on `(-∞,-r+δ]`, `1` on
`[-r+2δ,∞)`, `χ' ≥ 0`), `F = χ w_r + (1-χ) A`: `C²` on `ℝ`; `F = w_r` on `[-r+2δ,∞)`;
`F' = χ w_r' + (1-χ)φ + χ'(w_r - A) ≤ φ` (as `w_r ≤ A`); `F = φ y + (w 0 + φ r)` on `y ≤ -r+δ`;
`0 ≤ F - w_r ≤ 2(φ-1)δ` supported in `[-r,-r+2δ]`, so for `y ≥ -r/4`,
`(Γ-q)F(y) ≤ (Γ-q)w(y+r) + 2(φ-1)δ·ν(-∞,-r/2] ≤ 2(φ-1)δ·ν(-∞,-r/2]`.
Then approximate `F` by `affExp φ β a` (`approx_affine_core`, `M = C + 2`), and return `r/4`.
(Alternative with exact comparison: `F(y) = w_r(y₀) + ∫_{y₀}^y (χ w_r' + (1-χ)φ)`, which is `≤ w_r`.)
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VF

namespace VFA

namespace ApproxAux

lemma deriv_eq_zero_of_lt {F : ℝ → ℝ} {R : ℝ} (hR : ∀ y ≤ R, F y = 0) {y : ℝ} (hy : y < R) :
    deriv F y = 0 := by
  have h : F =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [Iio_mem_nhds hy] with z hz using hR z (le_of_lt hz)
  rw [h.deriv_eq]; simp

lemma deriv2_eq_zero_of_lt {F : ℝ → ℝ} {R : ℝ} (hR : ∀ y ≤ R, F y = 0) {y : ℝ} (hy : y < R) :
    deriv (deriv F) y = 0 := by
  have h : deriv F =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [Iio_mem_nhds hy] with z hz using deriv_eq_zero_of_lt hR hz
  rw [h.deriv_eq]; simp

lemma hasDerivAt_G0 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) (u : ℝ) :
    HasDerivAt (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v))
      (if u ≤ 0 then 0 else deriv F (Real.log u) / u) u := by
  by_cases hu : u ≤ 0
  · rw [if_pos hu]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v)) =ᶠ[𝓝 u] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        exact hR _ (le_of_lt ((Real.log_lt_iff_lt_exp h).2 hv))
    exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq hE
  · push Not at hu
    rw [if_neg (not_le.2 hu)]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v)) =ᶠ[𝓝 u]
        fun v => F (Real.log v) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hd : HasDerivAt (fun v => F (Real.log v)) (deriv F (Real.log u) * u⁻¹) u :=
      ((hF.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp u
        (Real.hasDerivAt_log hu.ne')
    rw [div_eq_mul_inv]
    exact hd.congr_of_eventuallyEq hE

lemma hasDerivAt_G1 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) (u : ℝ) :
    HasDerivAt (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v)
      (if u ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log u) - deriv F (Real.log u)) / u ^ 2) u := by
  by_cases hu : u ≤ 0
  · rw [if_pos hu]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v) =ᶠ[𝓝 u]
        fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        rw [deriv_eq_zero_of_lt hR ((Real.log_lt_iff_lt_exp h).2 hv), zero_div]
    exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq hE
  · push Not at hu
    rw [if_neg (not_le.2 hu)]
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v) =ᶠ[𝓝 u]
        fun v => deriv F (Real.log v) / v := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hdiff : Differentiable ℝ (deriv F) := by
      have := hF.differentiable_iteratedDeriv 1 (by norm_num)
      rwa [iteratedDeriv_one] at this
    have hd : HasDerivAt (fun v => deriv F (Real.log v)) (deriv (deriv F) (Real.log u) * u⁻¹) u :=
      (hdiff.differentiableAt.hasDerivAt).comp u (Real.hasDerivAt_log hu.ne')
    have hq := hd.div (hasDerivAt_id' u) hu.ne'
    have hval : (deriv (deriv F) (Real.log u) * u⁻¹ * u - deriv F (Real.log u) * 1) / u ^ 2 =
        (iteratedDeriv 2 F (Real.log u) - deriv F (Real.log u)) / u ^ 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      congr 1
      field_simp
    rw [hval] at hq
    exact hq.congr_of_eventuallyEq hE

lemma continuous_G2 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (hR : ∀ y ≤ R, F y = 0) :
    Continuous (fun v : ℝ => if v ≤ 0 then 0 else
      (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u ≤ 0
  · have hE : (fun v : ℝ => if v ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) =ᶠ[𝓝 u]
        fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (Real.exp_pos R))] with v hv
      split_ifs with h
      · rfl
      · push Not at h
        have hl : Real.log v < R := (Real.log_lt_iff_lt_exp h).2 hv
        rw [iteratedDeriv_succ, iteratedDeriv_one, deriv2_eq_zero_of_lt hR hl,
          deriv_eq_zero_of_lt hR hl]
        simp
    exact continuousAt_const.congr hE.symm
  · push Not at hu
    have hE : (fun v : ℝ => if v ≤ 0 then 0 else
        (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) =ᶠ[𝓝 u]
        fun v => (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [if_neg (not_le.2 hv)]
    have hc2 : Continuous (iteratedDeriv 2 F) := hF.continuous_iteratedDeriv 2 le_rfl
    have hc1 : Continuous (deriv F) := by
      have := hF.continuous_iteratedDeriv 1 (by norm_num)
      rwa [iteratedDeriv_one] at this
    have hlog : ContinuousAt Real.log u := Real.continuousAt_log hu.ne'
    have hc : ContinuousAt
        (fun v => (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2) u :=
      ((hc2.continuousAt.comp hlog).sub (hc1.continuousAt.comp hlog)).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 hu.ne')
    exact hc.congr hE.symm

end ApproxAux

/-- `C²` approximation on `(-∞, M]` of a `C²` function vanishing near `-∞` by exponential sums -/
theorem exists_expSum_C2_approx (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (R : ℝ)
    (hR : ∀ y ≤ R, F y = 0) (M η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ), ∀ y ≤ M,
      |F y - expSum a y| ≤ η ∧ |deriv F y - deriv (expSum a) y| ≤ η ∧
        |iteratedDeriv 2 F y - iteratedDeriv 2 (expSum a) y| ≤ η := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp M := ⟨_, rfl⟩
  have hEpos : 0 < E := hE ▸ Real.exp_pos M
  obtain ⟨G0, hG0⟩ : ∃ G : ℝ → ℝ, G = fun v : ℝ => if v ≤ 0 then 0 else F (Real.log v) :=
    ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G : ℝ → ℝ,
      G = fun v : ℝ => if v ≤ 0 then 0 else deriv F (Real.log v) / v := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G : ℝ → ℝ, G = fun v : ℝ => if v ≤ 0 then 0 else
      (iteratedDeriv 2 F (Real.log v) - deriv F (Real.log v)) / v ^ 2 := ⟨_, rfl⟩
  have hd0 : ∀ u, HasDerivAt G0 (G1 u) u := by
    intro u; rw [hG0, hG1]; exact ApproxAux.hasDerivAt_G0 hF hR u
  have hd1 : ∀ u, HasDerivAt G1 (G2 u) u := by
    intro u; rw [hG1, hG2]; exact ApproxAux.hasDerivAt_G1 hF hR u
  have hc2 : Continuous G2 := by rw [hG2]; exact ApproxAux.continuous_G2 hF hR
  have hG0z : G0 0 = 0 := by rw [hG0]; simp
  have hG1z : G1 0 = 0 := by rw [hG1]; simp
  -- identities for `F` in terms of `G`
  have hFid0 : ∀ y, F y = G0 (Real.exp y) := by
    intro y; rw [hG0]; simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
  have hFid1 : ∀ y, deriv F y = G1 (Real.exp y) * Real.exp y := by
    intro y; rw [hG1]
    simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
    field_simp
  have hFid2 : ∀ y, iteratedDeriv 2 F y =
      G2 (Real.exp y) * Real.exp y ^ 2 + G1 (Real.exp y) * Real.exp y := by
    intro y; rw [hG1, hG2]
    simp only [not_le.2 (Real.exp_pos y), if_false, Real.log_exp]
    field_simp
    ring
  -- polynomial approximation of `G2`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = η / (2 * E ^ 2 + 1) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hεeq : ε * (2 * E ^ 2 + 1) = η := by rw [hε]; field_simp
  let G2map : C(Icc (0:ℝ) E, ℝ) := ⟨fun t => G2 t.1, hc2.comp continuous_subtype_val⟩
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_continuousMap 0 E G2map ε hεpos
  have hQ_pt : ∀ t ∈ Icc (0 : ℝ) E, |Q.eval t - G2 t| ≤ ε := by
    intro t ht
    have hle := ContinuousMap.norm_coe_le_norm (Q.toContinuousMapOn (Icc 0 E) - G2map) ⟨t, ht⟩
    have hval : (Q.toContinuousMapOn (Icc 0 E) - G2map) ⟨t, ht⟩ = Q.eval t - G2 t := by
      simp [G2map, Polynomial.toContinuousMapOn]
    rw [hval, Real.norm_eq_abs] at hle
    exact le_of_lt (lt_of_le_of_lt hle hQ)
  -- antiderivatives
  set n := Q.natDegree with hn
  obtain ⟨P1, hP1def⟩ : ∃ P : Polynomial ℝ, P = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (Q.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1) := ⟨_, rfl⟩
  obtain ⟨P0, hP0def⟩ : ∃ P : Polynomial ℝ, P = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (Q.coeff k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * Polynomial.X ^ (k + 2) :=
    ⟨_, rfl⟩
  have hP1 : Polynomial.derivative P1 = Q := by
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow]
    rw [hP1def, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
    congr 2
    push_cast
    field_simp
  have hP0 : Polynomial.derivative P0 = P1 := by
    rw [hP1def, hP0def, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.derivative_C_mul_X_pow, show k + 2 - 1 = k + 1 by omega]
    congr 2
    push_cast
    field_simp
  have hP1z : P1.eval 0 = 0 := by
    rw [hP1def, Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun k _ => by simp
  have hP0z : P0.eval 0 = 0 := by
    rw [hP0def, Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun k _ => by simp
  -- error bounds on `[0, E]`
  have hD1 : ∀ u ∈ Icc (0:ℝ) E, |G1 u - P1.eval u| ≤ ε * u := by
    intro u hu
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun v => G1 v - P1.eval v)
      (f' := fun v => G2 v - Q.eval v) (C := ε)
      (fun x _ => ((hd1 x).sub (by simpa [hP1] using P1.hasDerivAt x)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact hQ_pt x (Ico_subset_Icc_self hx)) u hu
    simpa [hP1z, hG1z, Real.norm_eq_abs] using h
  have hD0 : ∀ u ∈ Icc (0:ℝ) E, |G0 u - P0.eval u| ≤ ε * E * u := by
    intro u hu
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun v => G0 v - P0.eval v)
      (f' := fun v => G1 v - P1.eval v) (C := ε * E)
      (fun x _ => ((hd0 x).sub (by simpa [hP0] using P0.hasDerivAt x)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        have hx' := Ico_subset_Icc_self hx
        exact (hD1 x hx').trans
          (mul_le_mul_of_nonneg_left hx'.2 hεpos.le)) u hu
    simpa [hP0z, hG0z, Real.norm_eq_abs] using h
  -- the exponential sum
  set N := P0.natDegree with hN
  refine ⟨N, fun k => P0.coeff k, ?_⟩
  have hexp : expSum (fun k : Fin (N + 1) => P0.coeff k) = fun y => P0.eval (Real.exp y) := by
    funext y
    unfold expSum
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Real.exp_nat_mul]
  have hg1 : ∀ y, HasDerivAt (fun y => P0.eval (Real.exp y))
      (P1.eval (Real.exp y) * Real.exp y) y := by
    intro y
    have h := (P0.hasDerivAt (Real.exp y)).comp y (Real.hasDerivAt_exp y)
    rw [hP0] at h
    exact h
  have hderiv_g : deriv (fun y => P0.eval (Real.exp y)) =
      fun y => P1.eval (Real.exp y) * Real.exp y := funext fun y => (hg1 y).deriv
  have hg2 : ∀ y, HasDerivAt (fun y => P1.eval (Real.exp y) * Real.exp y)
      (Q.eval (Real.exp y) * Real.exp y * Real.exp y + P1.eval (Real.exp y) * Real.exp y) y := by
    intro y
    have h1 := (P1.hasDerivAt (Real.exp y)).comp y (Real.hasDerivAt_exp y)
    rw [hP1] at h1
    exact h1.mul (Real.hasDerivAt_exp y)
  have hiter_g : ∀ y, iteratedDeriv 2 (fun y => P0.eval (Real.exp y)) y =
      Q.eval (Real.exp y) * Real.exp y * Real.exp y + P1.eval (Real.exp y) * Real.exp y := by
    intro y
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_g]
    exact (hg2 y).deriv
  intro y hy
  rw [hexp]
  have hu0 : 0 < Real.exp y := Real.exp_pos y
  have huE : Real.exp y ≤ E := hE ▸ Real.exp_le_exp.2 hy
  have huI : Real.exp y ∈ Icc (0:ℝ) E := ⟨hu0.le, huE⟩
  set u := Real.exp y with hu
  have b0 := hD0 u huI
  have b1 := hD1 u huI
  have b2 : |Q.eval u - G2 u| ≤ ε := hQ_pt u huI
  have hE2 : 0 ≤ ε * E ^ 2 := by positivity
  have hεE : ε * E ^ 2 ≤ η := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hFid0]
    calc |G0 u - P0.eval u| ≤ ε * E * u := b0
      _ ≤ ε * E * E := mul_le_mul_of_nonneg_left huE (by positivity)
      _ = ε * E ^ 2 := by ring
      _ ≤ η := hεE
  · rw [hFid1, hderiv_g]
    simp only
    rw [← hu]
    calc |G1 u * u - P1.eval u * u| = |G1 u - P1.eval u| * u := by
          rw [← sub_mul, abs_mul, abs_of_pos hu0]
      _ ≤ ε * u * u := mul_le_mul_of_nonneg_right b1 hu0.le
      _ ≤ ε * E * E := by
          have : u * u ≤ E * E := mul_le_mul huE huE hu0.le hEpos.le
          nlinarith
      _ = ε * E ^ 2 := by ring
      _ ≤ η := hεE
  · rw [hFid2, hiter_g]
    rw [← hu]
    have hrw : G2 u * u ^ 2 + G1 u * u - (Q.eval u * u * u + P1.eval u * u) =
        (G2 u - Q.eval u) * u ^ 2 + (G1 u - P1.eval u) * u := by ring
    rw [hrw]
    have hA : |(G2 u - Q.eval u) * u ^ 2| ≤ ε * E ^ 2 := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (by positivity : (0:ℝ) ≤ u ^ 2)]
      have : u ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hu0.le huE 2
      calc |Q.eval u - G2 u| * u ^ 2 ≤ ε * u ^ 2 :=
            mul_le_mul_of_nonneg_right b2 (by positivity)
        _ ≤ ε * E ^ 2 := mul_le_mul_of_nonneg_left this hεpos.le
    have hB : |(G1 u - P1.eval u) * u| ≤ ε * E ^ 2 := by
      rw [abs_mul, abs_of_pos hu0]
      calc |G1 u - P1.eval u| * u ≤ ε * u * u := mul_le_mul_of_nonneg_right b1 hu0.le
        _ ≤ ε * E ^ 2 := by
          have : u * u ≤ E * E := mul_le_mul huE huE hu0.le hEpos.le
          nlinarith
    calc |(G2 u - Q.eval u) * u ^ 2 + (G1 u - P1.eval u) * u|
        ≤ |(G2 u - Q.eval u) * u ^ 2| + |(G1 u - P1.eval u) * u| := abs_add_le _ _
      _ ≤ ε * E ^ 2 + ε * E ^ 2 := add_le_add hA hB
      _ ≤ η := by nlinarith



open AvramDividend.BailOut

section MLsec

lemma ae_neg (T : LevyTriplet) : ∀ᵐ z ∂T.ν, z < 0 := by
  rw [ae_iff]
  have : {a : ℝ | ¬ a < 0} = Ici 0 := by ext a; simp
  rw [this]; exact T.ν_nonneg_support

lemma minInt (T : LevyTriplet) : Integrable (fun z : ℝ => min 1 (z ^ 2)) T.ν := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => le_min zero_le_one (sq_nonneg z))]
  exact T.ν_levy

lemma minInt_eq (T : LevyTriplet) :
    ∫ z, min 1 (z ^ 2) ∂T.ν = (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => le_min zero_le_one (sq_nonneg z))
    (by fun_prop)]

/-- integrability and size of a function dominated by `K min(1,z²)` -/
lemma int_of_le_min (T : LevyTriplet) (f : ℝ → ℝ) (hf : AEStronglyMeasurable f T.ν) (K : ℝ)
    (hb : ∀ᵐ z ∂T.ν, |f z| ≤ K * min 1 (z ^ 2)) :
    Integrable f T.ν ∧ |∫ z, f z ∂T.ν| ≤ K * (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν).toReal := by
  have hi : Integrable f T.ν :=
    Integrable.mono' ((minInt T).const_mul K) hf (by simpa [Real.norm_eq_abs] using hb)
  refine ⟨hi, ?_⟩
  rw [← minInt_eq, ← integral_const_mul]
  calc |∫ z, f z ∂T.ν| ≤ ∫ z, |f z| ∂T.ν := abs_integral_le_integral_abs
    _ ≤ ∫ z, K * min 1 (z ^ 2) ∂T.ν := integral_mono_ae hi.abs ((minInt T).const_mul K) hb

lemma nu_Iic_lt_top (T : LevyTriplet) {s : ℝ} (hs : 0 < s) : T.ν (Iic (-s)) < ⊤ := by
  have hm : 0 < min 1 (s ^ 2) := lt_min one_pos (by positivity)
  have hle : ENNReal.ofReal (min 1 (s ^ 2)) * T.ν (Iic (-s)) ≤
      ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν := by
    calc ENNReal.ofReal (min 1 (s ^ 2)) * T.ν (Iic (-s))
        = ∫⁻ _ in Iic (-s), ENNReal.ofReal (min 1 (s ^ 2)) ∂T.ν := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Iic (-s), ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν := by
            apply setLIntegral_mono' measurableSet_Iic
            intro y hy
            apply ENNReal.ofReal_le_ofReal
            apply min_le_min_left
            have h1 : s ≤ -y := by linarith [Set.mem_Iic.mp hy]
            nlinarith
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hpos : ENNReal.ofReal (min 1 (s ^ 2)) ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h, ENNReal.mul_top hpos] at hle
  exact absurd (lt_of_le_of_lt hle T.ν_levy) (lt_irrefl _)

lemma exp_slope_bound (x θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    |(Real.exp (θ * x) - 1) / θ| ≤ |x| * (2 + Real.exp x) := by
  have h1 : θ * x ≤ Real.exp (θ * x) - 1 := by linarith [Real.add_one_le_exp (θ * x)]
  have he := Real.exp_pos (θ * x)
  have h2 : Real.exp (θ * x) - 1 ≤ θ * x * Real.exp (θ * x) := by
    have h := Real.add_one_le_exp (-(θ * x))
    have hm : Real.exp (-(θ * x)) * Real.exp (θ * x) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have hex := Real.exp_pos x
  rw [abs_div, abs_of_pos hθ, div_le_iff₀ hθ]
  rcases le_or_gt 0 x with hx | hx
  · have h3 : Real.exp (θ * x) ≤ Real.exp x := Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonneg (by nlinarith), abs_of_nonneg hx]
    nlinarith [mul_nonneg hθ.le hx]
  · have h3 : Real.exp (θ * x) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    rw [abs_of_nonpos (by linarith), abs_of_neg hx]
    nlinarith

lemma tendsto_exp_slope (x : ℝ) :
    Tendsto (fun θ : ℝ => (Real.exp (θ * x) - 1) / θ) (𝓝[>] 0) (𝓝 x) := by
  have hd : HasDerivAt (fun θ : ℝ => Real.exp (θ * x)) x 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const x).exp
    simpa using this
  have ht := hd.tendsto_slope_zero_right
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  simp [div_eq_inv_mul]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

lemma mean_formula (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions) :
    Integrable (fun z : ℝ => if |z| < 1 then 0 else z) Lv.triplet.ν ∧
      Lv.psiDerivZero = Lv.triplet.c + ∫ z, (if |z| < 1 then 0 else z) ∂Lv.triplet.ν := by
  set T := Lv.triplet with hT
  set m := Lv.psiDerivZero with hm
  have hXm : Measurable (Lv.X 1) := (Lv.adapted 1).mono (𝓕.le 1) le_rfl
  have hX1 : Integrable (Lv.X 1) P := hL.2.2
  have hlap : ∀ θ : ℝ, 0 ≤ θ → ∫ ω, Real.exp (θ * Lv.X 1 ω) ∂P = Real.exp (T.laplaceExponent θ) := by
    intro θ hθ; have := Lv.laplace 1 θ hθ; simpa using this
  have hexpint : ∀ θ : ℝ, 0 ≤ θ → Integrable (fun ω => Real.exp (θ * Lv.X 1 ω)) P := by
    intro θ hθ
    by_contra h
    have := integral_undef h
    rw [hlap θ hθ] at this
    exact (Real.exp_pos _).ne' this
  -- step a
  have ha : Tendsto (fun θ => (Real.exp (T.laplaceExponent θ) - 1) / θ) (𝓝[>] 0) (𝓝 m) := by
    have hbd : Integrable (fun ω => |Lv.X 1 ω| * (2 + Real.exp (Lv.X 1 ω))) P := by
      refine Integrable.mono' ((hX1.abs.const_mul 2).add ((hexpint 2 (by norm_num)).add
        (integrable_const (1:ℝ)))) (by fun_prop) (Eventually.of_forall fun ω => ?_)
      set x := Lv.X 1 ω
      have hex := Real.exp_pos x
      have hk : |x| * Real.exp x ≤ Real.exp (2 * x) + 1 := by
        rw [show 2 * x = x + x by ring, Real.exp_add]
        rcases le_or_gt 0 x with hx | hx
        · rw [abs_of_nonneg hx]; nlinarith [Real.add_one_le_exp x]
        · rw [abs_of_neg hx]
          have h := Real.add_one_le_exp (-x)
          have hmul : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (-x)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      nlinarith [abs_nonneg x]
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (fun ω => |Lv.X 1 ω| * (2 + Real.exp (Lv.X 1 ω)))
      (F := fun θ ω => (Real.exp (θ * Lv.X 1 ω) - 1) / θ) (f := fun ω => Lv.X 1 ω)
      (l := 𝓝[>] (0:ℝ)) (Eventually.of_forall fun θ => by fun_prop)
      (by
        filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
        exact Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact exp_slope_bound _ θ hθ.1 hθ.2)
      hbd (Eventually.of_forall fun ω => tendsto_exp_slope _)
    refine hdct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    rw [integral_div, integral_sub (hexpint θ (le_of_lt hθ)) (integrable_const 1), hlap θ (le_of_lt hθ)]
    simp
  -- step b
  have hb : Tendsto (fun θ => T.laplaceExponent θ / θ) (𝓝[>] 0) (𝓝 m) := by
    have hu : Tendsto (fun θ => Real.exp (T.laplaceExponent θ)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      have := (h0.mul ha).const_add 1
      rw [zero_mul, add_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have : θ ≠ 0 := ne_of_gt hθ
      field_simp; ring
    have hlow : Tendsto (fun θ => (Real.exp (T.laplaceExponent θ) - 1) / θ /
        Real.exp (T.laplaceExponent θ)) (𝓝[>] 0) (𝓝 m) := by
      have := ha.div hu one_ne_zero; rwa [div_one] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow ha ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ' : (0:ℝ) < θ := hθ
      set p := T.laplaceExponent θ
      have hep := Real.exp_pos p
      have h := Real.add_one_le_exp (-p)
      have hmul : Real.exp (-p) * Real.exp p = 1 := by rw [← Real.exp_add]; simp
      have key : Real.exp p - 1 ≤ p * Real.exp p := by
        nlinarith [mul_le_mul_of_nonneg_right h hep.le]
      rw [div_div, div_le_div_iff₀ (by positivity) hθ']
      nlinarith [mul_le_mul_of_nonneg_left key hθ'.le]
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ' : (0:ℝ) < θ := hθ
      exact div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (T.laplaceExponent θ)]) hθ'.le
  -- step c: decomposition
  set I := (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν).toReal with hI
  have hIn : 0 ≤ I := ENNReal.toReal_nonneg
  let A : ℝ → ℝ → ℝ := fun θ z => if |z| < 1 then Real.exp (θ * z) - 1 - θ * z else 0
  let B : ℝ → ℝ → ℝ := fun θ z => if |z| < 1 then 0 else Real.exp (θ * z) - 1
  have hAm : ∀ θ, AEStronglyMeasurable (A θ) T.ν := fun θ =>
    (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
      measurable_const).aestronglyMeasurable
  have hBm : ∀ θ, Measurable (B θ) := fun θ =>
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const (by fun_prop)
  have hAb : ∀ θ, 0 < θ → θ ≤ 1 → Integrable (A θ) T.ν ∧ |∫ z, A θ z ∂T.ν| ≤ θ ^ 2 * I := by
    intro θ hθ hθ1
    refine int_of_le_min T _ (hAm θ) _ (Eventually.of_forall fun z => ?_)
    simp only [A]
    split_ifs with hz
    · have hz2 : z ^ 2 < 1 := by nlinarith [abs_nonneg z, sq_abs z]
      rw [min_eq_right hz2.le]
      have hθz : |θ * z| ≤ 1 := by
        rw [abs_mul, abs_of_pos hθ]; nlinarith [abs_nonneg z]
      calc |Real.exp (θ * z) - 1 - θ * z| ≤ (θ * z) ^ 2 := Real.abs_exp_sub_one_sub_id_le hθz
        _ = θ ^ 2 * z ^ 2 := by ring
    · simp; positivity
  have hBb : ∀ θ, 0 < θ → Integrable (B θ) T.ν := by
    intro θ hθ
    refine (int_of_le_min T _ (hBm θ).aestronglyMeasurable 1 ?_).1
    filter_upwards [ae_neg T] with z hz
    simp only [B]
    split_ifs with h1
    · simp; positivity
    · have h1' : 1 ≤ z ^ 2 := by
        push Not at h1; nlinarith [sq_abs z, abs_nonneg z]
      rw [min_eq_left h1', one_mul]
      have he : Real.exp (θ * z) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      rw [abs_of_nonpos (by linarith)]; linarith [Real.exp_pos (θ * z)]
  have hψ : ∀ θ, 0 < θ → θ ≤ 1 → T.laplaceExponent θ / θ =
      T.c + T.σ ^ 2 * θ / 2 + (∫ z, A θ z ∂T.ν) / θ + (∫ z, B θ z ∂T.ν) / θ := by
    intro θ hθ hθ1
    have hsplit : (fun z => Real.exp (θ * z) - 1 - (if |z| < 1 then θ * z else 0)) =
        fun z => A θ z + B θ z := by
      funext z; simp only [A, B]; split_ifs <;> ring
    unfold LevyTriplet.laplaceExponent
    rw [hsplit, integral_add (hAb θ hθ hθ1).1 (hBb θ hθ)]
    field_simp
    ring
  have hBlim : Tendsto (fun θ => (∫ z, B θ z ∂T.ν) / θ) (𝓝[>] 0) (𝓝 (m - T.c)) := by
    have hAlim : Tendsto (fun θ => (∫ z, A θ z ∂T.ν) / θ) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun θ : ℝ => θ * I) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
        simpa using this.mul_const I
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hθ.1, div_le_iff₀ hθ.1]
      nlinarith [(hAb θ hθ.1 hθ.2).2]
    have hσ : Tendsto (fun θ : ℝ => T.σ ^ 2 * θ / 2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (this.const_mul (T.σ ^ 2)).div_const 2
    have := ((hb.sub_const T.c).sub hσ).sub hAlim
    rw [sub_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
    rw [hψ θ hθ.1 hθ.2]; ring
  -- step d
  set b : ℝ → ℝ := fun z => if |z| < 1 then 0 else z with hbdef
  have hbm : Measurable b := Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    measurable_const measurable_id
  have hptw : ∀ z, Tendsto (fun θ => B θ z / θ) (𝓝[>] 0) (𝓝 (b z)) := by
    intro z
    simp only [B, b]
    split_ifs
    · simp
    · exact tendsto_exp_slope z
  have hBbd : ∀ θ, 0 < θ → ∀ᵐ z ∂T.ν, |B θ z / θ| ≤ |b z| := by
    intro θ hθ
    filter_upwards [ae_neg T] with z hz
    simp only [B, b]
    split_ifs
    · simp
    · have he : Real.exp (θ * z) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      have h1 := Real.add_one_le_exp (θ * z)
      rw [abs_div, abs_of_pos hθ, div_le_iff₀ hθ, abs_of_nonpos (by linarith), abs_of_neg hz]
      nlinarith
  have hbneg : ∀ᵐ z ∂T.ν, b z ≤ 0 := by
    filter_upwards [ae_neg T] with z hz
    simp only [b]; split_ifs <;> linarith
  have hbint : Integrable b T.ν := by
    refine ⟨hbm.aestronglyMeasurable, ?_⟩
    -- Fatou along θ_n = 1/(n+1)
    set θs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hθs
    have hθpos : ∀ n, 0 < θs n := fun n => by simp only [θs]; positivity
    have hθt : Tendsto θs atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hθpos)
    set f : ℕ → ℝ → ℝ≥0∞ := fun n z => ENNReal.ofReal (-(B (θs n) z / θs n)) with hf
    have hfm : ∀ n, Measurable (f n) := fun n => ((hBm _).div_const _).neg.ennreal_ofReal
    have hfat := lintegral_liminf_le (μ := T.ν) (u := atTop) hfm
    have hlim1 : ∀ᵐ z ∂T.ν, liminf (fun n => f n z) atTop = ENNReal.ofReal (-(b z)) :=
      Eventually.of_forall fun z =>
        (ENNReal.continuous_ofReal.tendsto _ |>.comp ((hptw z).comp hθt).neg).liminf_eq
    have hBnonpos : ∀ θ, 0 < θ → ∀ᵐ z ∂T.ν, B θ z / θ ≤ 0 := by
      intro θ hθ
      filter_upwards [ae_neg T] with z hz
      simp only [B]
      split_ifs
      · simp
      · have he : Real.exp (θ * z) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hθ.le
    have hint_eq : ∀ n, ∫⁻ z, f n z ∂T.ν = ENNReal.ofReal (-((∫ z, B (θs n) z ∂T.ν) / θs n)) := by
      intro n
      rw [← integral_div, ← integral_neg]
      have key := ofReal_integral_eq_lintegral_ofReal (μ := T.ν)
        (f := fun z => -(B (θs n) z / θs n)) ((hBb _ (hθpos n)).div_const _).neg ?_
      · rw [key]; try simp only [hf]
      · filter_upwards [hBnonpos _ (hθpos n)] with z hz
        simp only [Pi.zero_apply]; linarith
    have hlim2 : Tendsto (fun n => ∫⁻ z, f n z ∂T.ν) atTop (𝓝 (ENNReal.ofReal (-(m - T.c)))) := by
      simp_rw [hint_eq]
      exact ENNReal.continuous_ofReal.tendsto _ |>.comp ((hBlim.comp hθt).neg)
    rw [lintegral_congr_ae hlim1, hlim2.liminf_eq] at hfat
    have hfin : ∫⁻ z, ‖b z‖ₑ ∂T.ν < ⊤ := by
      rw [lintegral_congr_ae (g := fun z => ENNReal.ofReal (-(b z)))]
      · exact lt_of_le_of_lt hfat ENNReal.ofReal_lt_top
      · filter_upwards [hbneg] with z hz
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonpos hz]
    exact hfin
  have hbd2 : ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂T.ν, ‖B θ z / θ‖ ≤ |b z| := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    filter_upwards [hBbd θ hθ] with z hz
    rwa [Real.norm_eq_abs]
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun z => |b z|)
    (F := fun θ z => B θ z / θ) (f := b) (l := 𝓝[>] (0:ℝ))
    (Eventually.of_forall fun θ => ((hBm θ).div_const θ).aestronglyMeasurable)
    hbd2 hbint.abs (Eventually.of_forall hptw)
  have heq : (fun θ => (∫ z, B θ z ∂T.ν) / θ) = fun θ => ∫ z, B θ z / θ ∂T.ν := by
    funext θ; rw [integral_div]
  rw [heq] at hBlim
  have := tendsto_nhds_unique hBlim hdct
  exact ⟨hbint, by linarith⟩


lemma taylor_bound (D : ℝ → ℝ) (hD : ContDiff ℝ 2 D) (y z η : ℝ) (hz : z ≤ 0)
    (hb : ∀ t ∈ Icc (y + z) y, |iteratedDeriv 2 D t| ≤ η) :
    |D (y + z) - D y - deriv D y * z| ≤ η * z ^ 2 := by
  have hD1 : Differentiable ℝ D := hD.differentiable (by norm_num)
  have hD2 : Differentiable ℝ (deriv D) := by
    have := hD.differentiable_iteratedDeriv 1 (by norm_num); rwa [iteratedDeriv_one] at this
  have hdd : ∀ t, deriv (deriv D) t = iteratedDeriv 2 D t := by
    intro t; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hs : Convex ℝ (Icc (y + z) y) := convex_Icc _ _
  have hyz : y + z ≤ y := by linarith
  have hmem : y ∈ Icc (y + z) y := ⟨hyz, le_rfl⟩
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hb y hmem)
  have step1 : ∀ t ∈ Icc (y + z) y, ‖deriv D t - deriv D y‖ ≤ η * |z| := by
    intro t ht
    have h := hs.norm_image_sub_le_of_norm_deriv_le (f := deriv D) (C := η)
      (fun x _ => hD2 x) (fun x hx => by rw [hdd, Real.norm_eq_abs]; exact hb x hx) hmem ht
    have h2 : ‖t - y‖ ≤ |z| := by
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos hz]; linarith [ht.1]
    exact h.trans (mul_le_mul_of_nonneg_left h2 hη)
  have hh : ∀ t, HasDerivAt (fun t => D t - deriv D y * t) (deriv D t - deriv D y) t := by
    intro t
    have h2 : HasDerivAt (fun x => D x - deriv D y * x) (deriv D t - deriv D y * 1) t :=
      (hD1 t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul (deriv D y))
    simpa only [mul_one] using h2
  have h := hs.norm_image_sub_le_of_norm_deriv_le (f := fun t => D t - deriv D y * t)
    (C := η * |z|) (fun x _ => (hh x).differentiableAt)
    (fun x hx => by rw [(hh x).deriv]; exact step1 x hx) hmem ⟨le_rfl, hyz⟩
  simp only [Real.norm_eq_abs] at h
  have e1 : D (y + z) - deriv D y * (y + z) - (D y - deriv D y * y) =
      D (y + z) - D y - deriv D y * z := by ring
  rw [e1, show y + z - y = z by ring] at h
  have e2 : |z| * |z| = z ^ 2 := by rw [abs_mul_abs_self]; ring
  calc _ ≤ η * |z| * |z| := h
    _ = η * z ^ 2 := by rw [mul_assoc, e2]

theorem generator_close_core (T : LevyTriplet) (D : ℝ → ℝ) (hD : ContDiff ℝ 2 D) (M η : ℝ)
    (hb : ∀ y : ℝ, y ≤ M → |D y| ≤ η ∧ |deriv D y| ≤ η ∧ |iteratedDeriv 2 D y| ≤ η)
    (y : ℝ) (hy : y ≤ M) :
    Integrable (fun z => D (y + z) - D y - (if |z| < 1 then deriv D y * z else 0)) T.ν ∧
      |generator T D y| ≤ η * genConst T := by
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hb y hy).1
  set f : ℝ → ℝ := fun z => D (y + z) - D y - (if |z| < 1 then deriv D y * z else 0) with hf
  have hc : Continuous D := hD.continuous
  have hfm : AEStronglyMeasurable f T.ν :=
    (Measurable.sub (Measurable.sub (hc.measurable.comp (measurable_const.add measurable_id))
      measurable_const) (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      (by fun_prop) measurable_const)).aestronglyMeasurable
  have hbnd : ∀ᵐ z ∂T.ν, |f z| ≤ (2 * η) * min 1 (z ^ 2) := by
    filter_upwards [ae_neg T] with z hz
    simp only [f]
    split_ifs with h1
    · have hz2 : z ^ 2 < 1 := by nlinarith [abs_nonneg z, sq_abs z]
      rw [min_eq_right hz2.le]
      have := taylor_bound D hD y z η hz.le (fun t ht => (hb t (by linarith [ht.2])).2.2)
      nlinarith [sq_nonneg z]
    · have h1' : 1 ≤ z ^ 2 := by push Not at h1; nlinarith [sq_abs z, abs_nonneg z]
      rw [min_eq_left h1', sub_zero, mul_one]
      obtain ⟨a1, a2⟩ := abs_le.mp (hb (y + z) (by linarith)).1
      obtain ⟨b1, b2⟩ := abs_le.mp (hb y hy).1
      rw [abs_le]; constructor <;> linarith
  obtain ⟨hint, habs⟩ := int_of_le_min T f hfm (2 * η) hbnd
  refine ⟨hint, ?_⟩
  have t1 : |T.σ ^ 2 / 2 * iteratedDeriv 2 D y| ≤ T.σ ^ 2 / 2 * η := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hb y hy).2.2 (by positivity)
  have t2 : |T.c * deriv D y| ≤ |T.c| * η := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb y hy).2.1 (abs_nonneg _)
  have hIn : 0 ≤ (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.ν).toReal := ENNReal.toReal_nonneg
  unfold generator genConst
  have h3 := abs_add_three (T.σ ^ 2 / 2 * iteratedDeriv 2 D y) (T.c * deriv D y) (∫ z, f z ∂T.ν)
  nlinarith

lemma hasDerivAt_expk (k t : ℝ) :
    HasDerivAt (fun t => Real.exp (k * t)) (k * Real.exp (k * t)) t := by
  have := ((hasDerivAt_id t).const_mul k).exp
  simpa [mul_comm] using this

lemma deriv_expk (k : ℝ) : deriv (fun t => Real.exp (k * t)) = fun t => k * Real.exp (k * t) := by
  funext t; exact (hasDerivAt_expk k t).deriv

lemma iter2_expk (k t : ℝ) :
    iteratedDeriv 2 (fun t => Real.exp (k * t)) t = k ^ 2 * Real.exp (k * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_expk]
  rw [((hasDerivAt_expk k t).const_mul k).deriv]; ring

lemma lapInt (T : LevyTriplet) (θ : ℝ) (hθ : 0 ≤ θ) :
    Integrable (fun z => Real.exp (θ * z) - 1 - (if |z| < 1 then θ * z else 0)) T.ν := by
  have hcd : ContDiff ℝ 2 (fun t => Real.exp (θ * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  refine (int_of_le_min T (fun z => Real.exp (θ * z) - 1 - (if |z| < 1 then θ * z else 0))
    (Measurable.sub (by fun_prop)
    (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
      measurable_const)).aestronglyMeasurable (θ ^ 2 + 1) ?_).1
  filter_upwards [ae_neg T] with z hz
  split_ifs with h1
  · have hz2 : z ^ 2 < 1 := by nlinarith [abs_nonneg z, sq_abs z]
    rw [min_eq_right hz2.le]
    have := taylor_bound (fun t => Real.exp (θ * t)) hcd 0 z (θ ^ 2) hz.le (fun t ht => by
      rw [iter2_expk, abs_of_nonneg (by positivity)]
      have : Real.exp (θ * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := ht.2; nlinarith
      nlinarith [sq_nonneg θ])
    simp only [zero_add, mul_zero, Real.exp_zero, deriv_expk, mul_one] at this
    nlinarith [sq_nonneg z]
  · have h1' : 1 ≤ z ^ 2 := by push Not at h1; nlinarith [sq_abs z, abs_nonneg z]
    rw [min_eq_left h1', sub_zero, mul_one]
    have he : Real.exp (θ * z) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    rw [abs_of_nonpos (by linarith)]; nlinarith [Real.exp_pos (θ * z), sq_nonneg θ]


lemma expSum_contDiff {N : ℕ} (a : Fin (N + 1) → ℝ) : ContDiff ℝ 2 (expSum a) := by
  unfold expSum
  apply ContDiff.sum
  intro k _
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

lemma affExp_contDiff (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) : ContDiff ℝ 2 (affExp α β a) := by
  have : affExp α β a = fun y => α * y + β + expSum a y := rfl
  rw [this]
  exact ((contDiff_const.mul contDiff_id).add contDiff_const).add (expSum_contDiff a)

lemma hasDerivAt_expSum {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    HasDerivAt (expSum a)
      (∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * t))) t := by
  have h1 : HasDerivAt (∑ k ∈ Finset.univ, fun z => a k * Real.exp (((k : ℕ) : ℝ) * z))
      (∑ k ∈ Finset.univ, a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * t))) t :=
    HasDerivAt.sum (fun k _ => (hasDerivAt_expk _ t).const_mul (a k))
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  show expSum a z = (∑ k ∈ Finset.univ, fun z => a k * Real.exp (((k : ℕ) : ℝ) * z)) z
  rw [Finset.sum_apply]; rfl

lemma deriv_expSum {N : ℕ} (a : Fin (N + 1) → ℝ) :
    deriv (expSum a) = fun t =>
      ∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * t)) := by
  funext t; exact (hasDerivAt_expSum a t).deriv

lemma iter2_expSum {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    iteratedDeriv 2 (expSum a) t =
      ∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) ^ 2 * Real.exp (((k : ℕ) : ℝ) * t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_expSum]
  have h1 : HasDerivAt (∑ k ∈ Finset.univ,
      fun z => (a k * ((k : ℕ) : ℝ)) * Real.exp (((k : ℕ) : ℝ) * z))
      (∑ k ∈ Finset.univ, (a k * ((k : ℕ) : ℝ)) * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * t))) t :=
    HasDerivAt.sum (fun k _ => (hasDerivAt_expk _ t).const_mul (a k * ((k : ℕ) : ℝ)))
  have h2 := h1.congr_of_eventuallyEq (f₁ := fun t =>
      ∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * t)))
    (Eventually.of_forall fun z => by
      rw [Finset.sum_apply]; apply Finset.sum_congr rfl; intro k _; ring)
  rw [h2.deriv]
  apply Finset.sum_congr rfl; intro k _; ring

lemma deriv_affExp (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) :
    deriv (affExp α β a) = fun t => α + deriv (expSum a) t := by
  funext t
  have h : HasDerivAt (fun y => α * y + β + expSum a y) (α * 1 + deriv (expSum a) t) t :=
    (((hasDerivAt_id' t).const_mul α).add_const β).add
      (hasDerivAt_expSum a t).differentiableAt.hasDerivAt
  show deriv (fun y => α * y + β + expSum a y) t = _
  rw [h.deriv]; ring

lemma iter2_affExp (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    iteratedDeriv 2 (affExp α β a) t = iteratedDeriv 2 (expSum a) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, deriv_affExp]
  exact deriv_const_add α

theorem generator_affExp_core {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    (q α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) :
    Integrable (fun z => affExp α β a (y + z) - affExp α β a y -
        (if |z| < 1 then deriv (affExp α β a) y * z else 0)) Lv.triplet.ν ∧
      generator Lv.triplet (affExp α β a) y - q * affExp α β a y =
        expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β) := by
  obtain ⟨hbint, hmean⟩ := mean_formula Lv hL
  have hlapI : ∀ k : Fin (N + 1), Integrable (fun z => Real.exp (((k : ℕ) : ℝ) * z) - 1 -
      (if |z| < 1 then ((k : ℕ) : ℝ) * z else 0)) Lv.triplet.ν :=
    fun k => lapInt _ _ (Nat.cast_nonneg _)
  have hI : ∀ z, affExp α β a (y + z) - affExp α β a y -
      (if |z| < 1 then deriv (affExp α β a) y * z else 0) =
      α * (if |z| < 1 then 0 else z) + ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
        (Real.exp (((k : ℕ) : ℝ) * z) - 1 - (if |z| < 1 then ((k : ℕ) : ℝ) * z else 0)) := by
    intro z
    have hs1 : ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * (y + z)) =
        ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) * Real.exp (((k : ℕ) : ℝ) * z) := by
      apply Finset.sum_congr rfl; intro k _; rw [mul_add, Real.exp_add]; ring
    rw [deriv_affExp, deriv_expSum]
    simp only [affExp, expSum]
    split_ifs with h
    · have hR : ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
          (Real.exp (((k : ℕ) : ℝ) * z) - 1 - ((k : ℕ) : ℝ) * z) =
          ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) * Real.exp (((k : ℕ) : ℝ) * z) -
          ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) -
          z * ∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * y)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hs1, hR]; ring
    · have hR : ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
          (Real.exp (((k : ℕ) : ℝ) * z) - 1 - 0) =
          ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) * Real.exp (((k : ℕ) : ℝ) * z) -
          ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hs1, hR]; ring
  have hsumI : Integrable (fun z => ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
      (Real.exp (((k : ℕ) : ℝ) * z) - 1 - (if |z| < 1 then ((k : ℕ) : ℝ) * z else 0)))
      Lv.triplet.ν :=
    integrable_finsetSum _ (fun k _ => (hlapI k).const_mul _)
  have hfun := funext hI
  refine ⟨by rw [hfun]; exact (hbint.const_mul α).add hsumI, ?_⟩
  have hgenI : ∫ z, (affExp α β a (y + z) - affExp α β a y -
      (if |z| < 1 then deriv (affExp α β a) y * z else 0)) ∂Lv.triplet.ν =
      α * ∫ z, (if |z| < 1 then 0 else z) ∂Lv.triplet.ν +
        ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
          ∫ z, (Real.exp (((k : ℕ) : ℝ) * z) - 1 - (if |z| < 1 then ((k : ℕ) : ℝ) * z else 0))
            ∂Lv.triplet.ν := by
    rw [hfun, integral_add (hbint.const_mul α) hsumI, integral_const_mul,
      integral_finsetSum _ (fun k _ => (hlapI k).const_mul _)]
    simp only [integral_const_mul]
  have hexpL : expSumL Lv.triplet q a y =
      Lv.triplet.σ ^ 2 / 2 * (∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) ^ 2 *
        Real.exp (((k : ℕ) : ℝ) * y))) +
      Lv.triplet.c * (∑ k : Fin (N + 1), a k * (((k : ℕ) : ℝ) * Real.exp (((k : ℕ) : ℝ) * y))) +
      (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y) *
          ∫ z, (Real.exp (((k : ℕ) : ℝ) * z) - 1 - (if |z| < 1 then ((k : ℕ) : ℝ) * z else 0))
            ∂Lv.triplet.ν) -
      q * (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * y)) := by
    unfold expSumL LevyTriplet.laplaceExponent
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [generator, hgenI, iter2_affExp, iter2_expSum, deriv_affExp, deriv_expSum, hexpL, hmean]
  simp only [affExp, expSum]
  ring

end MLsec

theorem approx_affine_core_core (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (α β R₀ : ℝ)
    (hR : ∀ y : ℝ, y ≤ R₀ → F y = α * y + β) (M η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ), ∀ y : ℝ, y ≤ M →
      |F y - affExp α β a y| ≤ η ∧ |deriv F y - deriv (affExp α β a) y| ≤ η ∧
        |iteratedDeriv 2 F y - iteratedDeriv 2 (affExp α β a) y| ≤ η := by
  set G : ℝ → ℝ := fun y => F y - (α * y + β) with hG
  have hGc : ContDiff ℝ 2 G := hF.sub ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hdG : deriv G = fun t => deriv F t - α := by
    funext t
    have h : HasDerivAt (fun y => F y - (α * y + β)) (deriv F t - α * 1) t :=
      ((hFd t).hasDerivAt.sub (((hasDerivAt_id' t).const_mul α).add_const β))
    show deriv (fun y => F y - (α * y + β)) t = _
    rw [h.deriv]; ring
  have hd2G : ∀ t, iteratedDeriv 2 G t = iteratedDeriv 2 F t := by
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hdG]
    exact deriv_sub_const α
  obtain ⟨N, a, ha⟩ := exists_expSum_C2_approx G hGc R₀ (fun y hy => by simp [hG, hR y hy]) M η hη
  refine ⟨N, a, fun y hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := ha y hy
  refine ⟨?_, ?_, ?_⟩
  · have e : F y - affExp α β a y = G y - expSum a y := by simp only [hG, affExp]; ring
    rw [e]; exact h1
  · simp only [hdG] at h2
    simp only [deriv_affExp]
    have e : deriv F y - (α + deriv (expSum a) y) = deriv F y - α - deriv (expSum a) y := by ring
    rw [e]; exact h2
  · rw [iter2_affExp, ← hd2G]; exact h3

/-- additivity of the generator on `C²` functions with integrable jump integrands -/
lemma gen_add (T : LevyTriplet) (f D : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hD : ContDiff ℝ 2 D) (y : ℝ)
    (hfi : Integrable (fun z => f (y + z) - f y - (if |z| < 1 then deriv f y * z else 0)) T.ν)
    (hDi : Integrable (fun z => D (y + z) - D y - (if |z| < 1 then deriv D y * z else 0)) T.ν) :
    generator T (f + D) y = generator T f y + generator T D y := by
  have hd : deriv (f + D) y = deriv f y + deriv D y :=
    deriv_add (hf.differentiable (by norm_num) y) (hD.differentiable (by norm_num) y)
  have h2 : iteratedDeriv 2 (f + D) y = iteratedDeriv 2 f y + iteratedDeriv 2 D y :=
    iteratedDeriv_add hf.contDiffAt hD.contDiffAt
  have hint : ∫ z, ((f + D) (y + z) - (f + D) y - (if |z| < 1 then deriv (f + D) y * z else 0)) ∂T.ν =
      (∫ z, (f (y + z) - f y - (if |z| < 1 then deriv f y * z else 0)) ∂T.ν) +
      ∫ z, (D (y + z) - D y - (if |z| < 1 then deriv D y * z else 0)) ∂T.ν := by
    rw [← integral_add hfi hDi]
    congr 1; funext z; rw [hd]; split_ifs <;> simp only [Pi.add_apply] <;> ring
  rw [generator, generator, generator, hint, hd, h2]; ring

/-- smooth cutoff: `0` on `(-∞, -r+δ]`, `1` on `[-r+2δ, ∞)` -/
noncomputable def cut (r δ t : ℝ) : ℝ := Real.smoothTransition ((t + r - δ) / δ)

lemma cut_contDiff (r δ : ℝ) : ContDiff ℝ 2 (cut r δ) := by
  unfold cut
  exact (Real.smoothTransition.contDiff (n := 2)).comp
    (((contDiff_id.add contDiff_const).sub contDiff_const).div_const _)

lemma cut_zero {r δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -r + δ) : cut r δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

lemma cut_one {r δ t : ℝ} (hδ : 0 < δ) (ht : -r + 2 * δ ≤ t) : cut r δ t = 1 := by
  unfold cut
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hδ]; linarith

lemma cut_mono {r δ : ℝ} (hδ : 0 < δ) : Monotone (cut r δ) := fun u v huv =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)

lemma cut_nonneg (r δ t : ℝ) : 0 ≤ cut r δ t := Real.smoothTransition.nonneg _

lemma cut_le_one (r δ t : ℝ) : cut r δ t ≤ 1 := Real.smoothTransition.le_one _

lemma w_facts (φ : ℝ) (w : ℝ → ℝ) (hcont : Continuous w)
    (hext : ∀ x : ℝ, x ≤ 0 → w x = w 0 + φ * x)
    (hC2 : ContDiffOn ℝ 2 w (Set.Ioi 0))
    (hslope : ∀ x : ℝ, 0 < x → 1 ≤ deriv w x ∧ deriv w x ≤ φ) :
    (∀ u v : ℝ, u ≤ v → w v - φ * v ≤ w u - φ * u) ∧
    (∀ u v : ℝ, 0 ≤ u → u ≤ v → v - u ≤ w v - w u) := by
  have hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ w x := fun x hx =>
    (hC2.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by norm_num)
  have hA : AntitoneOn (fun s => w s - φ * s) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (hcont.sub (continuous_const.mul continuous_id)).continuousOn
    · intro x hx; rw [interior_Ici] at hx
      exact ((hdiff x hx).sub ((hasDerivAt_id' x).differentiableAt.const_mul φ)).differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx
      have h : HasDerivAt (fun s => w s - φ * s) (deriv w x - φ * 1) x :=
        (hdiff x hx).hasDerivAt.sub ((hasDerivAt_id' x).const_mul φ)
      show deriv (fun s => w s - φ * s) x ≤ 0
      rw [h.deriv]; linarith [(hslope x hx).2]
  have hM : MonotoneOn (fun s => w s - s) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (hcont.sub continuous_id).continuousOn
    · intro x hx; rw [interior_Ici] at hx
      exact ((hdiff x hx).sub (hasDerivAt_id' x).differentiableAt).differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx
      have h : HasDerivAt (fun s => w s - s) (deriv w x - 1) x :=
        (hdiff x hx).hasDerivAt.sub (hasDerivAt_id' x)
      show 0 ≤ deriv (fun s => w s - s) x
      rw [h.deriv]; linarith [(hslope x hx).1]
  refine ⟨fun u v huv => ?_, fun u v hu huv => ?_⟩
  · rcases le_total v 0 with hv | hv
    · rw [hext v hv, hext u (huv.trans hv)]; linarith
    · rcases le_total u 0 with hu | hu
      · have h1 : w v - φ * v ≤ w 0 - φ * 0 := hA (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv) hv
        rw [hext u hu]; linarith
      · exact hA (mem_Ici.mpr hu) (mem_Ici.mpr hv) huv
  · have h1 : w u - u ≤ w v - v := hM (mem_Ici.mpr hu) (mem_Ici.mpr (hu.trans huv)) huv
    linarith

theorem approx_bailout_core {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ) (w : ℝ → ℝ) (hcont : Continuous w)
    (hext : ∀ x : ℝ, x ≤ 0 → w x = w 0 + φ * x)
    (hC2 : ContDiffOn ℝ 2 w (Set.Ioi 0))
    (hslope : ∀ x : ℝ, 0 < x → 1 ≤ deriv w x ∧ deriv w x ≤ φ)
    (hdom : ∀ x : ℝ, 0 < x → Integrable (fun y => w (x + y) - w x -
      (if |y| < 1 then deriv w x * y else 0)) Lv.triplet.ν)
    (hgen : ∀ x : ℝ, 0 < x → generator Lv.triplet w x - q * w x ≤ 0)
    (C : ℝ) (hC : 0 < C) (x : ℝ) (hx : 0 ≤ x) (hxC : x ≤ C) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (r β : ℝ) (N : ℕ) (a : Fin (N + 1) → ℝ), 0 < r ∧ r ≤ 1 ∧
      affExp φ β a x ≤ w x + ε ∧
      |affExp φ β a 0| ≤ |w 0| + φ + 1 ∧
      (∀ u v : ℝ, u ≤ v → v ≤ C + 1 →
        affExp φ β a v - affExp φ β a u ≤ (φ + ε) * (v - u)) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ C + 1 →
        (1 - ε) * (v - u) ≤ affExp φ β a v - affExp φ β a u) ∧
      (∀ y : ℝ, -r ≤ y → y ≤ C + r →
        expSumL Lv.triplet q a y + φ * Lv.psiDerivZero - q * (φ * y + β) ≤ ε) := by
  obtain ⟨hAnti, hMono⟩ := w_facts φ w hcont hext hC2 hslope
  have hφ0 : 0 < φ := by linarith
  -- constants
  set r : ℝ := min 1 (ε / (4 * φ)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrφ : φ * r ≤ ε / 4 := by
    have h1 : r ≤ ε / (4 * φ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  set K₁ : ℝ := (Lv.triplet.ν (Iic (-(r / 2)))).toReal with hK₁
  have hK₁0 : 0 ≤ K₁ := ENNReal.toReal_nonneg
  set δ : ℝ := min (r / 8) (ε / (8 * φ * (K₁ + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 8 := min_le_left _ _
  have hδK : 2 * (φ - 1) * δ * K₁ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (8 * φ * (K₁ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hδ0.le hK₁0, mul_pos hδ0 hφ0]
  have hgc0 : 0 ≤ genConst Lv.triplet := by
    unfold genConst
    have := ENNReal.toReal_nonneg (a := ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂Lv.triplet.ν)
    have := abs_nonneg Lv.triplet.c
    have := sq_nonneg Lv.triplet.σ
    linarith
  set η : ℝ := min (ε / 4) (ε / (4 * (genConst Lv.triplet + q + 1))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (div_pos hε (by linarith))
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hηg : η * (genConst Lv.triplet + q) ≤ ε / 4 := by
    have h1 : η ≤ ε / (4 * (genConst Lv.triplet + q + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith
  have hφδ : 0 ≤ 2 * (φ - 1) * δ := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hδ0.le
  -- the smoothed candidate
  set β : ℝ := w 0 + φ * r with hβ
  set F : ℝ → ℝ := fun t => cut r δ t * w (t + r) + (1 - cut r δ t) * (φ * t + β) with hF
  have hFleft : ∀ t : ℝ, t ≤ -r + δ → F t = φ * t + β := by
    intro t ht; simp only [hF, cut_zero hδ0 ht]; ring
  have hFright : ∀ t : ℝ, -r + 2 * δ ≤ t → F t = w (t + r) := by
    intro t ht; simp only [hF, cut_one hδ0 ht]; ring
  have hFc : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro t0
    by_cases h : -r < t0
    · have hwr : ContDiffAt ℝ 2 (fun t => w (t + r)) t0 :=
        (hC2.contDiffAt (Ioi_mem_nhds (by linarith : (0:ℝ) < t0 + r))).comp t0
          (contDiffAt_id.add contDiffAt_const)
      have hχc : ContDiffAt ℝ 2 (cut r δ) t0 := (cut_contDiff r δ).contDiffAt
      exact (hχc.mul hwr).add ((contDiffAt_const.sub hχc).mul
        ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const))
    · push Not at h
      apply ((contDiff_const.mul contDiff_id).add contDiff_const :
        ContDiff ℝ 2 (fun t : ℝ => φ * t + β)).contDiffAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show t0 < -r + δ by linarith)] with z hz
      exact hFleft z hz.le
  have hFd : Differentiable ℝ F := hFc.differentiable (by norm_num)
  have hFcont : Continuous F := hFc.continuous
  have hFeq : ∀ y : ℝ, -r + 2 * δ < y → F =ᶠ[𝓝 y] fun t => w (t + r) := by
    intro y hy
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact hFright z (le_of_lt hz)
  have hdF : ∀ y : ℝ, -r + 2 * δ < y → deriv F y = deriv w (y + r) := fun y hy =>
    (hFeq y hy).deriv_eq.trans (deriv_comp_add_const w r y)
  -- `D(t) = w(t+r) - (φ t + β) ≤ 0` and is antitone
  have hDle : ∀ t : ℝ, w (t + r) - (φ * t + β) ≤ 0 := by
    intro t
    rcases le_total (t + r) 0 with h | h
    · rw [hext _ h, hβ]; linarith
    · have := hAnti 0 (t + r) h
      rw [hβ]; linarith
  have hDanti : ∀ u v : ℝ, u ≤ v → w (v + r) - (φ * v + β) ≤ w (u + r) - (φ * u + β) := by
    intro u v huv
    have := hAnti (u + r) (v + r) (by linarith)
    linarith
  have hEanti : Antitone (fun t => F t - (φ * t + β)) := by
    intro u v huv
    show F v - (φ * v + β) ≤ F u - (φ * u + β)
    have hu : F u - (φ * u + β) = cut r δ u * (w (u + r) - (φ * u + β)) := by simp only [hF]; ring
    have hv : F v - (φ * v + β) = cut r δ v * (w (v + r) - (φ * v + β)) := by simp only [hF]; ring
    rw [hu, hv]
    have h1 : cut r δ u ≤ cut r δ v := cut_mono hδ0 huv
    have h0 : 0 ≤ cut r δ u := cut_nonneg r δ u
    have hDv := hDle v
    have hDu := hDanti u v huv
    nlinarith [mul_le_mul_of_nonpos_right h1 hDv, mul_le_mul_of_nonneg_left hDu h0]
  have hdFle : ∀ z : ℝ, deriv F z ≤ φ := by
    intro z
    have h1 := hEanti.deriv_nonpos (x := z)
    have h2 : deriv (fun t => F t - (φ * t + β)) z = deriv F z - φ := by
      have h : HasDerivAt (fun t => F t - (φ * t + β)) (deriv F z - φ * 1) z :=
        (hFd z).hasDerivAt.sub (((hasDerivAt_id' z).const_mul φ).add_const β)
      rw [h.deriv]; ring
    linarith
  -- `0 ≤ F t - w(t+r) ≤ 2(φ-1)δ`
  have hFw : ∀ t : ℝ, 0 ≤ F t - w (t + r) ∧ F t - w (t + r) ≤ 2 * (φ - 1) * δ := by
    intro t
    have hexp : F t - w (t + r) = (1 - cut r δ t) * -(w (t + r) - (φ * t + β)) := by
      simp only [hF]; ring
    have hc0 := cut_nonneg r δ t
    have hc1 := cut_le_one r δ t
    have hD0 := hDle t
    rw [hexp]
    have hnD : 0 ≤ -(w (t + r) - (φ * t + β)) := by linarith
    refine ⟨mul_nonneg (by linarith) hnD, ?_⟩
    rcases le_total (-r + 2 * δ) t with h' | h'
    · rw [cut_one hδ0 h']; linarith
    · have hle : (1 - cut r δ t) * -(w (t + r) - (φ * t + β)) ≤ -(w (t + r) - (φ * t + β)) := by
        nlinarith
      have hb2 : -(w (t + r) - (φ * t + β)) ≤ 2 * (φ - 1) * δ := by
        rcases le_total (t + r) 0 with h | h
        · rw [hext _ h, hβ]; linarith
        · have := hMono 0 (t + r) le_rfl h
          rw [hβ]
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ φ - 1) (by linarith : (0:ℝ) ≤ 2 * δ - (t + r))]
      linarith
  -- the exponential-sum approximation
  obtain ⟨N, a, ha⟩ := approx_affine_core_core F hFc φ β (-r + δ) hFleft (C + 2) η hη0
  have hgc : ContDiff ℝ 2 (affExp φ β a) := affExp_contDiff φ β a
  have hgd : Differentiable ℝ (affExp φ β a) := hgc.differentiable (by norm_num)
  refine ⟨r / 4, β, N, a, by positivity, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · -- value at `x`
    have h1 := (ha x (by linarith)).1
    rw [hFright x (by linarith)] at h1
    have h2 := hAnti x (x + r) (by linarith)
    obtain ⟨h1a, h1b⟩ := abs_le.mp h1
    linarith
  · -- value at `0`
    have h1 := (ha 0 (by linarith)).1
    rw [hFright 0 (by linarith), zero_add] at h1
    have h2 := hAnti 0 r hr0.le
    have h3 := hMono 0 r le_rfl hr0.le
    obtain ⟨h1a, h1b⟩ := abs_le.mp h1
    have h4 := neg_abs_le (w 0)
    have h5 := le_abs_self (w 0)
    have h6 : φ * r ≤ φ * 1 := mul_le_mul_of_nonneg_left hr1 hφ0.le
    rw [abs_le]; constructor <;> linarith
  · -- upper slope
    intro u v huv hv
    have hder : ∀ z ∈ interior (Iic (C + 1)), deriv (affExp φ β a) z ≤ φ + ε := by
      intro z hz
      rw [interior_Iic] at hz
      have hz' : z < C + 1 := hz
      have h1 := (ha z (by linarith)).2.1
      obtain ⟨h1a, h1b⟩ := abs_le.mp h1
      linarith [hdFle z]
    exact (convex_Iic (C + 1)).image_sub_le_mul_sub_of_deriv_le hgd.continuous.continuousOn
      hgd.differentiableOn hder u (mem_Iic.mpr (huv.trans hv)) v (mem_Iic.mpr hv) huv
  · -- lower slope
    intro u v hu huv hv
    have hder : ∀ z ∈ interior (Icc 0 (C + 1)), 1 - ε ≤ deriv (affExp φ β a) z := by
      intro z hz
      rw [interior_Icc] at hz
      have h1 := (ha z (by linarith [hz.2])).2.1
      rw [hdF z (by linarith [hz.1])] at h1
      have h3 := (hslope (z + r) (by linarith [hz.1])).1
      obtain ⟨h1a, h1b⟩ := abs_le.mp h1
      linarith
    exact (convex_Icc (0 : ℝ) (C + 1)).mul_sub_le_image_sub_of_le_deriv
      hgd.continuous.continuousOn hgd.differentiableOn hder u ⟨hu, by linarith⟩ v
      ⟨by linarith, hv⟩ huv
  · -- generator bound
    intro y hy1 hy2
    have hyF : -r + 2 * δ < y := by linarith
    have hyM : y ≤ C + 2 := by linarith
    have hyr : 0 < y + r := by linarith
    obtain ⟨hgi, hgeq⟩ := generator_affExp_core Lv hL q φ β a y
    set D : ℝ → ℝ := affExp φ β a - F with hD
    have hDc : ContDiff ℝ 2 D := hgc.sub hFc
    have hDb : ∀ z : ℝ, z ≤ C + 2 → |D z| ≤ η ∧ |deriv D z| ≤ η ∧ |iteratedDeriv 2 D z| ≤ η := by
      intro z hz
      obtain ⟨b1, b2, b3⟩ := ha z hz
      refine ⟨?_, ?_, ?_⟩
      · simp only [hD, Pi.sub_apply]; rw [abs_sub_comm]; exact b1
      · have hd : deriv D z = deriv (affExp φ β a) z - deriv F z := deriv_sub (hgd z) (hFd z)
        rw [hd, abs_sub_comm]; exact b2
      · have hd : iteratedDeriv 2 D z = iteratedDeriv 2 (affExp φ β a) z - iteratedDeriv 2 F z :=
          iteratedDeriv_sub hgc.contDiffAt hFc.contDiffAt
        rw [hd, abs_sub_comm]; exact b3
    obtain ⟨hDi, hDgen⟩ := generator_close_core Lv.triplet D hDc (C + 2) η hDb y hyM
    have hwi := hdom (y + r) hyr
    have hFy : F y = w (y + r) := hFright y hyF.le
    have hdFy : deriv F y = deriv w (y + r) := hdF y hyF
    have h2Fy : iteratedDeriv 2 F y = iteratedDeriv 2 w (y + r) := by
      rw [(hFeq y hyF).iteratedDeriv_eq 2, iteratedDeriv_comp_add_const]
    set e : ℝ → ℝ := fun z => F (y + z) - w (y + z + r) with he
    have hecont : Continuous e :=
      (hFcont.comp (continuous_const_add y)).sub
        (hcont.comp ((continuous_const_add y).add continuous_const))
    have hebd : ∀ z : ℝ, e z ≤ (Iic (-(r / 2))).indicator (fun _ => 2 * (φ - 1) * δ) z := by
      intro z
      by_cases hz : z ≤ -(r / 2)
      · rw [indicator_of_mem (show z ∈ Iic (-(r / 2)) from hz)]; exact (hFw (y + z)).2
      · rw [indicator_of_notMem (show z ∉ Iic (-(r / 2)) from fun h => hz h)]
        push Not at hz
        have : F (y + z) = w (y + z + r) := hFright (y + z) (by linarith)
        simp only [he]; linarith
    have hindI : Integrable ((Iic (-(r / 2))).indicator (fun _ => 2 * (φ - 1) * δ)) Lv.triplet.ν :=
      (integrableOn_const (nu_Iic_lt_top Lv.triplet (half_pos hr0)).ne).integrable_indicator
        measurableSet_Iic
    have hei : Integrable e Lv.triplet.ν :=
      Integrable.mono' hindI hecont.aestronglyMeasurable (ae_of_all _ fun z => by
        have h0 : 0 ≤ e z := (hFw (y + z)).1
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hebd z)
    have heint : ∫ z, e z ∂Lv.triplet.ν ≤ 2 * (φ - 1) * δ * K₁ := by
      calc ∫ z, e z ∂Lv.triplet.ν
          ≤ ∫ z, (Iic (-(r / 2))).indicator (fun _ => 2 * (φ - 1) * δ) z ∂Lv.triplet.ν :=
            integral_mono hei hindI hebd
        _ = Lv.triplet.ν.real (Iic (-(r / 2))) • (2 * (φ - 1) * δ) :=
            integral_indicator_const _ measurableSet_Iic
        _ = 2 * (φ - 1) * δ * K₁ := by
            rw [smul_eq_mul, show Lv.triplet.ν.real (Iic (-(r / 2))) = K₁ from rfl]; ring
    have hIF : (fun z => F (y + z) - F y - (if |z| < 1 then deriv F y * z else 0)) =
        fun z => (w (y + r + z) - w (y + r) - (if |z| < 1 then deriv w (y + r) * z else 0)) + e z := by
      funext z; rw [hFy, hdFy]; simp only [he]
      have : y + r + z = y + z + r := by ring
      rw [this]; ring
    have hFi : Integrable (fun z => F (y + z) - F y - (if |z| < 1 then deriv F y * z else 0))
        Lv.triplet.ν := by
      rw [hIF]; exact hwi.add hei
    have hgenF : generator Lv.triplet F y = generator Lv.triplet w (y + r) + ∫ z, e z ∂Lv.triplet.ν := by
      rw [generator, generator, hIF, integral_add hwi hei, h2Fy, hdFy]; ring
    have hadd := gen_add Lv.triplet F D hFc hDc y hFi hDi
    have hFD : F + D = affExp φ β a := by
      funext t; simp only [hD, Pi.add_apply, Pi.sub_apply]; ring
    rw [hFD] at hadd
    have hval : affExp φ β a y = F y + D y := by simp only [hD, Pi.sub_apply]; ring
    have hgw := hgen (y + r) hyr
    obtain ⟨d1, d2⟩ := abs_le.mp (hDb y hyM).1
    have hqD : q * (-η) ≤ q * D y := mul_le_mul_of_nonneg_left d1 hq.le
    have hgD := le_abs_self (generator Lv.triplet D y)
    have hqF : q * F y = q * w (y + r) := by rw [hFy]
    have hqv : q * affExp φ β a y = q * F y + q * D y := by rw [hval]; ring
    linarith

end VFA


open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem approx_affine_core (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (α β R₀ : ℝ)
    (hR : ∀ y : ℝ, y ≤ R₀ → F y = α * y + β) (M η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ), ∀ y : ℝ, y ≤ M →
      |F y - affExp α β a y| ≤ η ∧ |deriv F y - deriv (affExp α β a) y| ≤ η ∧
        |iteratedDeriv 2 F y - iteratedDeriv 2 (affExp α β a) y| ≤ η :=
  VFA.approx_affine_core_core F hF α β R₀ hR M η hη

theorem generator_close (T : LevyTriplet) (D : ℝ → ℝ) (hD : ContDiff ℝ 2 D) (M η : ℝ)
    (hb : ∀ y : ℝ, y ≤ M → |D y| ≤ η ∧ |deriv D y| ≤ η ∧ |iteratedDeriv 2 D y| ≤ η)
    (y : ℝ) (hy : y ≤ M) :
    Integrable (fun z => D (y + z) - D y - (if |z| < 1 then deriv D y * z else 0)) T.ν ∧
      |generator T D y| ≤ η * genConst T :=
  VFA.generator_close_core T D hD M η hb y hy

theorem generator_affExp (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    (q α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (y : ℝ) :
    Integrable (fun z => affExp α β a (y + z) - affExp α β a y -
        (if |z| < 1 then deriv (affExp α β a) y * z else 0)) Lv.triplet.ν ∧
      generator Lv.triplet (affExp α β a) y - q * affExp α β a y =
        expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β) :=
  VFA.generator_affExp_core Lv hL q α β a y

theorem approx_bailout (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    (w : ℝ → ℝ) (hcont : Continuous w)
    (hext : ∀ x : ℝ, x ≤ 0 → w x = w 0 + φ * x)
    (hC2 : ContDiffOn ℝ 2 w (Set.Ioi 0))
    (hslope : ∀ x : ℝ, 0 < x → 1 ≤ deriv w x ∧ deriv w x ≤ φ)
    (hdom : ∀ x : ℝ, 0 < x →
      Integrable (fun y => w (x + y) - w x - (if |y| < 1 then deriv w x * y else 0))
        Lv.triplet.ν)
    (hgen : ∀ x : ℝ, 0 < x → generator Lv.triplet w x - q * w x ≤ 0)
    (C : ℝ) (hC : 0 < C) (x : ℝ) (hx : 0 ≤ x) (hxC : x ≤ C) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (r β : ℝ) (N : ℕ) (a : Fin (N + 1) → ℝ), 0 < r ∧ r ≤ 1 ∧
      affExp φ β a x ≤ w x + ε ∧
      |affExp φ β a 0| ≤ |w 0| + φ + 1 ∧
      (∀ u v : ℝ, u ≤ v → v ≤ C + 1 → affExp φ β a v - affExp φ β a u ≤ (φ + ε) * (v - u)) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ C + 1 →
        (1 - ε) * (v - u) ≤ affExp φ β a v - affExp φ β a u) ∧
      (∀ y : ℝ, -r ≤ y → y ≤ C + r →
        expSumL Lv.triplet q a y + φ * Lv.psiDerivZero - q * (φ * y + β) ≤ ε) :=
  VFA.approx_bailout_core Lv hL hq hφ w hcont hext hC2 hslope hdom hgen C hC x hx hxC ε hε hε1

end AvramDividend.BailOut.VF



/-!
# VF module Grid: time-grid telescoping for a fixed approximant `g`

Grid `t_j = jT/n`, `U_j = V_{t_j+} = controlledRight Lv x π t_j` (`≥ 0` a.s., `𝓕_{t_j}`-measurable by
`rlim_measurable` + right-continuity of the filtration), `I_j = 1{U_i ≤ C ∀ i ≤ j}`,
`J` = first index with `U_J > C`, `S = t_{min(J,n)}`, `G = linExt g (C+1) 1`.
`U_{j+1} = U_j + ΔX_j + ΔR_j - ΔL_j` (`ΔL_j = L_{t_{j+1}+} - L_{t_j+}`, `R` right-continuous), so
`G(U_{j+1}) ≤ G(U_j+ΔX_j) + (φ+η)ΔR_j - (1-η)ΔL_j` (upper slope on `ℝ`, lower slope on `[0,∞)`).
Apply `StepProp` with `V = I_j`, `Z = I_j U_j`; telescope; `g(U_0) ≤ g(x) - (1-η) L_{0+}`.
Cells: `discOn_cell` (`e^{-qt_{j+1}}ΔL ≥ e^{-qh} e^{-qt_j}ΔL ≥ e^{-qh}·disc(L,(t_j,t_{j+1}])`,
`e^{-qt_{j+1}}ΔR ≤ disc(R,(t_j,t_{j+1}])`). After `S`: `tail_bound` and
`G(U_S) ≥ G(0) + (1-η)U_S`, so the reserve terms cancel. Remainder:
`(|g 0| + K₀)·E e^{-qS} ≤ (|g 0| + K₀)(e^{-qT} + P(exceedSet))`. Integrability: `R_T ≤ e^{qT}·disc(R)`,
`L_{T+} ≤ x + X_T + R_T`, `E|X_T| < ∞`.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VF.GridAux

open AvramDividend.BailOut AvramDividend.BailOut.VF

lemma linExt_eq_of_le {g : ℝ → ℝ} {M s y : ℝ} (h : y ≤ M) : linExt g M s y = g y := by
  simp [linExt, h]

lemma linExt_eq_of_lt {g : ℝ → ℝ} {M s y : ℝ} (h : M < y) : linExt g M s y = g M + s * (y - M) := by
  simp [linExt, not_le.mpr h]

lemma G_upper {g : ℝ → ℝ} {M κ : ℝ} (hκ : 1 ≤ κ)
    (hg : ∀ u v : ℝ, u ≤ v → v ≤ M → g v - g u ≤ κ * (v - u)) :
    ∀ u v : ℝ, u ≤ v → linExt g M 1 v - linExt g M 1 u ≤ κ * (v - u) := by
  intro u v huv
  by_cases hv : v ≤ M
  · rw [linExt_eq_of_le hv, linExt_eq_of_le (huv.trans hv)]; exact hg u v huv hv
  · push Not at hv
    rw [linExt_eq_of_lt hv]
    by_cases hu : u ≤ M
    · rw [linExt_eq_of_le hu]
      have := hg u M hu le_rfl
      nlinarith [mul_nonneg (sub_nonneg.2 hκ) (sub_nonneg.2 hv.le)]
    · push Not at hu
      rw [linExt_eq_of_lt hu]
      nlinarith [mul_nonneg (sub_nonneg.2 hκ) (sub_nonneg.2 huv)]

lemma G_lower {g : ℝ → ℝ} {M lam : ℝ} (hlam : lam ≤ 1)
    (hg : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ M → lam * (v - u) ≤ g v - g u) :
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → lam * (v - u) ≤ linExt g M 1 v - linExt g M 1 u := by
  intro u v hu0 huv
  by_cases hv : v ≤ M
  · rw [linExt_eq_of_le hv, linExt_eq_of_le (huv.trans hv)]; exact hg u v hu0 huv hv
  · push Not at hv
    rw [linExt_eq_of_lt hv]
    by_cases hu : u ≤ M
    · rw [linExt_eq_of_le hu]
      have := hg u M hu0 hu le_rfl
      nlinarith [mul_nonneg (sub_nonneg.2 hlam) (sub_nonneg.2 hv.le)]
    · push Not at hu
      rw [linExt_eq_of_lt hu]
      nlinarith [mul_nonneg (sub_nonneg.2 hlam) (sub_nonneg.2 huv)]

lemma pathExt_mono {A : ℝ≥0 → ℝ} (hA : Monotone A) (hA0 : A 0 = 0) : Monotone (pathExt A) := by
  intro s t hst
  unfold pathExt
  by_cases ht : t < 0
  · have hs : s < 0 := lt_of_le_of_lt hst ht
    simp [hs, ht]
  · by_cases hs : s < 0
    · simp only [hs, ht, if_true, if_false]
      have := hA (bot_le : (⊥ : ℝ≥0) ≤ t.toNNReal)
      rwa [show (⊥ : ℝ≥0) = 0 from rfl, hA0] at this
    · simp only [hs, ht, if_false]; exact hA (Real.toNNReal_le_toNNReal hst)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma cr_nonneg (Lv : SpectrallyNegativeLevy P 𝓕) {q x : ℝ} {π : Policy Ω}
    (hπ : IsAdmissible Lv q x π) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → 0 ≤ controlledRight Lv x π t ω := by
  filter_upwards [hπ.2.1] with ω hω t ht
  have hLm : Monotone (fun s => π.L s ω) := hπ.1.1 ω
  have hL0 : π.L 0 ω = 0 := hπ.1.2.2.1 ω
  have hmono := pathExt_mono hLm hL0
  have h1 := hmono.tendsto_rightLim t
  have hmap : Tendsto Real.toNNReal (𝓝[>] t) (𝓝[≥] t.toNNReal) :=
    continuous_real_toNNReal.continuousWithinAt.tendsto_nhdsWithin
      (fun s hs => Real.toNNReal_le_toNNReal (le_of_lt hs))
  have hX : Tendsto (fun s : ℝ => Lv.X s.toNNReal ω) (𝓝[>] t) (𝓝 (Lv.X t.toNNReal ω)) :=
    (Lv.right_continuous ω t.toNNReal).tendsto.comp hmap
  have hR : Tendsto (fun s : ℝ => π.R s.toNNReal ω) (𝓝[>] t) (𝓝 (π.R t.toNNReal ω)) :=
    (hπ.1.2.2.2.2.2.1 ω t.toNNReal).tendsto.comp hmap
  have hlim : Tendsto (fun s : ℝ => x + Lv.X s.toNNReal ω - pathExt (fun s => π.L s ω) s +
      π.R s.toNNReal ω) (𝓝[>] t) (𝓝 (controlledRight Lv x π t ω)) :=
    ((tendsto_const_nhds.add hX).sub h1).add hR
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := lt_of_le_of_lt ht hs
  have : pathExt (fun s => π.L s ω) s = π.L s.toNNReal ω := by
    simp [pathExt, not_lt.mpr hs0.le]
  rw [this]
  exact hω s.toNNReal (Real.toNNReal_pos.mpr hs0)

/-- grid decomposition of the discounted integral -/
lemma disc_grid {A : ℝ≥0 → ℝ} (hA : Monotone A) (hA0 : A 0 = 0) (q h : ℝ) (hh : 0 ≤ h) (k : ℕ) :
    discountedIntegral q A = ENNReal.ofReal (rlim A 0) +
      (∑ j ∈ Finset.range k, discOn q A (Ioc ((j : ℕ) * h) (((j + 1 : ℕ) : ℝ) * h))) +
      discOn q A (Ioi ((k : ℕ) * h)) := by
  obtain ⟨hs1, hs2, hs3⟩ := discOn_split hA hA0 q
  have hcells : ∀ m : ℕ, discOn q A (Ioc 0 ((m : ℕ) * h)) =
      ∑ j ∈ Finset.range m, discOn q A (Ioc ((j : ℕ) * h) (((j + 1 : ℕ) : ℝ) * h)) := by
    intro m
    induction m with
    | zero => simp [discOn]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact hs2 0 _ _ (by positivity) (by push_cast; nlinarith)
  rw [hs1 ((k : ℕ) * h) (by positivity), hs3, hcells k]

end AvramDividend.BailOut.VF.GridAux

namespace AvramDividend.BailOut.VF

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

set_option maxHeartbeats 1000000 in
theorem grid_bound (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (C x ε η T : ℝ), 0 < C → 0 ≤ x → x ≤ C → 0 < ε → 0 < η → η < 1 →
      0 < T → ∀ (g : ℝ → ℝ),
      (∀ u v : ℝ, u ≤ v → v ≤ C + 1 → g v - g u ≤ (φ + η) * (v - u)) →
      (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ C + 1 → (1 - η) * (v - u) ≤ g v - g u) →
      StepProp Lv q C ε g (linExt g (C + 1) 1) →
      ∀ π : Policy Ω, IsAdmissible Lv q x π →
      (∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P) ≠ ⊤ →
      ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((1 - η) * Real.exp (-(q * (T / n)))) *
            ∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P ≤
          ENNReal.ofReal (g x + (φ + η) * (∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P).toReal +
            2 * ε * T + (|g 0| + K₀) * (Real.exp (-(q * T)) + (P (exceedSet Lv x π T C)).toReal)) := by
  classical
  obtain ⟨K₀, hK₀, htail⟩ := tail_bound Lv hq
  refine ⟨K₀, hK₀, ?_⟩
  intro C x ε η T hC hx hxC hε hη hη1 hT g hgup hglo hstep π hπ hDR
  obtain ⟨h₀, hh₀, hSP⟩ := hstep
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ T / n < h₀ := by
    have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    have h2 : ∀ᶠ n : ℕ in atTop, T / n < h₀ := by
      have : Tendsto (fun n : ℕ => T / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact this.eventually (gt_mem_nhds hh₀)
    exact h1.and h2
  filter_upwards [hev] with n ⟨hn1, hnh⟩
  -- basic notation
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = T / n := ⟨_, rfl⟩
  rw [← hh_def]
  rw [← hh_def] at hnh
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hhpos : 0 < h := by rw [hh_def]; exact div_pos hT hnpos
  have hnh_eq : (n:ℝ) * h = T := by rw [hh_def]; field_simp
  let τ : ℕ → ℝ≥0 := fun j : ℕ => ⟨(j:ℝ) * h, by positivity⟩
  have hτc : ∀ j : ℕ, ((τ j : ℝ≥0) : ℝ) = (j:ℝ) * h := fun j => rfl
  have hτmono : ∀ i j, i ≤ j → τ i ≤ τ j := by
    intro i j hij
    rw [← NNReal.coe_le_coe, hτc, hτc]
    have : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact mul_le_mul_of_nonneg_right this hhpos.le
  have hτcast : ∀ j : ℕ, ((j:ℝ) * h).toNNReal = τ j := fun j => Real.toNNReal_coe (r := τ j)
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun j : ℕ => Real.exp (-q * ((j:ℝ) * h)) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.exp (-(q * h)) := ⟨_, rfl⟩
  rw [← hρ]
  have he0 : ∀ j, 0 ≤ e j := fun j => by rw [he]; exact (Real.exp_pos _).le
  have he1 : ∀ j, e j ≤ 1 := fun j => by
    rw [he]; apply Real.exp_le_one_iff.mpr
    have : 0 ≤ (j:ℝ) * h := by positivity
    nlinarith
  have hρpos : 0 < ρ := by rw [hρ]; exact Real.exp_pos _
  have hρ1 : ρ ≤ 1 := by rw [hρ]; apply Real.exp_le_one_iff.mpr; nlinarith
  have hesucc : ∀ j, e (j+1) = e j * ρ := by
    intro j; rw [he, hρ]; simp only; rw [← Real.exp_add]; congr 1; push_cast; ring
  have he_zero : e 0 = 1 := by rw [he]; simp
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = linExt g (C + 1) 1 := ⟨_, rfl⟩
  rw [← hG] at hSP
  have hGup : ∀ a b : ℝ, a ≤ b → G b - G a ≤ (φ + η) * (b - a) := by
    rw [hG]; exact GridAux.G_upper (by linarith) hgup
  have hGlo : ∀ a b : ℝ, 0 ≤ a → a ≤ b → (1 - η) * (b - a) ≤ G b - G a := by
    rw [hG]; exact GridAux.G_lower (by linarith) hglo
  have hGg : ∀ y, y ≤ C + 1 → G y = g y := fun y hy => by rw [hG]; exact GridAux.linExt_eq_of_le hy
  -- policy facts
  have hπpol := hπ.1
  have hLmono : ∀ ω, Monotone (fun t => π.L t ω) := hπpol.1
  have hRmono : ∀ ω, Monotone (fun t => π.R t ω) := hπpol.2.1
  have hL0 : ∀ ω, π.L 0 ω = 0 := hπpol.2.2.1
  have hR0 : ∀ ω, π.R 0 ω = 0 := hπpol.2.2.2.1
  have hRrc : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun s => π.R s ω) (Ici t) t := hπpol.2.2.2.2.2.1
  have hLad : Adapted 𝓕 π.L := hπpol.2.2.2.2.2.2.1
  have hRad : Adapted 𝓕 π.R := hπpol.2.2.2.2.2.2.2
  -- processes on the grid
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℕ → Ω → ℝ, Lp = fun (j : ℕ) ω => rlim (fun s => π.L s ω) ((j:ℝ) * h) :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Ω → ℝ, u = fun (j : ℕ) ω => controlledRight Lv x π ((j:ℝ) * h) ω :=
    ⟨_, rfl⟩
  have hu_eq : ∀ j ω, u j ω = x + Lv.X (τ j) ω - Lp j ω + π.R (τ j) ω := by
    intro j ω
    rw [hu, hLp]
    show controlledRight Lv x π ((j:ℝ) * h) ω = _
    unfold controlledRight
    rw [hτcast j]
    rfl
  have hLp0 : ∀ j ω, 0 ≤ Lp j ω := fun j ω => by
    rw [hLp]; exact (rlim_basic (hLmono ω) (hL0 ω)).2.1 _
  have hdl0 : ∀ j ω, 0 ≤ Lp (j+1) ω - Lp j ω := fun j ω => by
    rw [hLp]; simp only
    have := (rlim_basic (hLmono ω) (hL0 ω)).1
    apply sub_nonneg.mpr; apply this
    have : (j:ℝ) ≤ ((j+1 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_right this hhpos.le
  have hdr0 : ∀ j ω, 0 ≤ π.R (τ (j+1)) ω - π.R (τ j) ω := fun j ω =>
    sub_nonneg.mpr (hRmono ω (hτmono j (j+1) (Nat.le_succ j)))
  have hτ0 : τ 0 = 0 := by rw [← NNReal.coe_inj, hτc]; simp
  have hu0eq : ∀ ω, u 0 ω = x - Lp 0 ω := by
    intro ω; rw [hu_eq, hτ0, Lv.X_zero, hR0]; ring
  have husucc : ∀ j ω, u (j+1) ω = u j ω + (Lv.X (τ (j+1)) ω - Lv.X (τ j) ω) +
      (π.R (τ (j+1)) ω - π.R (τ j) ω) - (Lp (j+1) ω - Lp j ω) := by
    intro j ω; rw [hu_eq, hu_eq]; ring
  -- measurability of the grid reserve
  have hmeasLp : ∀ j, Measurable[𝓕 (τ j)] (Lp j) := by
    intro j
    have := rlim_measurable π.L hLmono hL0 hLad Lv.filtration_right_continuous (τ j)
    rw [hLp]; exact this
  have hmeasu : ∀ j, Measurable[𝓕 (τ j)] (u j) := by
    intro j
    have hX : Measurable[𝓕 (τ j)] (Lv.X (τ j)) := Lv.adapted (τ j)
    have hR : Measurable[𝓕 (τ j)] (π.R (τ j)) := hRad (τ j)
    have : u j = fun ω => x + Lv.X (τ j) ω - Lp j ω + π.R (τ j) ω := funext (hu_eq j)
    rw [this]
    exact ((measurable_const.add hX).sub (hmeasLp j)).add hR
  have hmeasu' : ∀ j, Measurable (u j) := fun j => (hmeasu j).mono (𝓕.le _) le_rfl
  have hmeasLp' : ∀ j, Measurable (Lp j) := fun j => (hmeasLp j).mono (𝓕.le _) le_rfl
  have hmeasR' : ∀ j, Measurable (π.R (τ j)) := fun j => (hRad (τ j)).mono (𝓕.le _) le_rfl
  -- the stopping index
  have hex : ∀ ω, ∃ k : ℕ, n ≤ k ∨ C < u k ω := fun ω => ⟨n, Or.inl le_rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Ω → ℕ, σ = fun ω => Nat.find (hex ω) := ⟨_, rfl⟩
  have hσle : ∀ ω, σ ω ≤ n := fun ω => by rw [hσ]; exact Nat.find_min' (hex ω) (Or.inl le_rfl)
  have hσlt : ∀ ω j, j < σ ω ↔ j < n ∧ ∀ i ≤ j, u i ω ≤ C := by
    intro ω j
    rw [hσ]
    show j < Nat.find (hex ω) ↔ _
    rw [Nat.lt_find_iff]
    constructor
    · intro H
      refine ⟨?_, fun i hi => ?_⟩
      · have := H j le_rfl; push Not at this; exact this.1
      · have := H i hi; push Not at this; exact this.2
    · rintro ⟨hj, hu'⟩ m hm
      push Not
      exact ⟨lt_of_le_of_lt hm hj, hu' m hm⟩
  have hσspec : ∀ ω, n ≤ σ ω ∨ C < u (σ ω) ω := fun ω => by rw [hσ]; exact Nat.find_spec (hex ω)
  have hsetlt : ∀ j, MeasurableSet[𝓕 (τ j)] {ω | j < σ ω} := by
    intro j
    have : {ω | j < σ ω} = {_ω | j < n} ∩ ⋂ i ∈ Finset.range (j+1), {ω | u i ω ≤ C} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
      rw [hσlt]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => h2 i (by omega)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => h2 i (by omega)⟩
    rw [this]
    refine MeasurableSet.inter (MeasurableSet.const _) ?_
    refine Finset.measurableSet_biInter _ (fun i hi => ?_)
    have hi' : i ≤ j := by simp at hi; omega
    exact (𝓕.mono (hτmono i j hi')) _ (measurableSet_le (hmeasu i) measurable_const)
  have hseteq : ∀ k, MeasurableSet[𝓕 (τ k)] {ω | σ ω = k} := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : {ω | σ ω = 0} = {ω | 0 < σ ω}ᶜ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_compl_iff]; omega
      rw [this]; exact (hsetlt 0).compl
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
      have : {ω | σ ω = m+1} = {ω | m < σ ω} \ {ω | m + 1 < σ ω} := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_diff]; omega
      rw [this]
      exact ((𝓕.mono (hτmono m (m+1) (Nat.le_succ m))) _ (hsetlt m)).diff (hsetlt (m+1))
  have hσmeas : Measurable σ := measurable_to_countable' (fun k => 𝓕.le (τ k) _ (hseteq k))
  -- indicator, clipped position
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Ω → ℝ, V = fun j ω => if j < σ ω then (1:ℝ) else 0 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → Ω → ℝ, Z = fun j ω => max 0 (min (u j ω) C) := ⟨_, rfl⟩
  have hVm : ∀ j, Measurable[𝓕 (τ j)] (V j) := fun j => by
    rw [hV]; exact Measurable.ite (hsetlt j) measurable_const measurable_const
  have hVm' : ∀ j, Measurable (V j) := fun j => (hVm j).mono (𝓕.le _) le_rfl
  have hZm : ∀ j, Measurable[𝓕 (τ j)] (Z j) := fun j => by
    rw [hZ]; exact measurable_const.max ((hmeasu j).min measurable_const)
  have hV01 : ∀ j ω, V j ω = 0 ∨ V j ω = 1 := fun j ω => by
    rw [hV]; simp only; split_ifs <;> simp
  have hV0 : ∀ j ω, 0 ≤ V j ω := fun j ω => by rcases hV01 j ω with h | h <;> rw [h] <;> norm_num
  have hZbd : ∀ j ω, 0 ≤ Z j ω ∧ Z j ω ≤ C := fun j ω => by
    rw [hZ]; exact ⟨le_max_left _ _, max_le hC.le (min_le_right _ _)⟩
  have sumV : ∀ ω (a : ℕ → ℝ), ∑ j ∈ Finset.range n, V j ω * a j =
      ∑ j ∈ Finset.range (σ ω), a j := by
    intro ω a
    have hsub : Finset.range (σ ω) ⊆ Finset.range n := Finset.range_mono (hσle ω)
    rw [← Finset.sum_subset hsub (f := fun j => V j ω * a j) (fun j _ hj' => by
      have : ¬ j < σ ω := by simpa using hj'
      simp [hV, this])]
    exact Finset.sum_congr rfl (fun j hj => by simp [hV, Finset.mem_range.1 hj])
  -- continuity of g on [0, C+1]
  have hglip : ∀ a b : ℝ, a ∈ Icc (0:ℝ) (C+1) → b ∈ Icc (0:ℝ) (C+1) →
      |g a - g b| ≤ (φ + η) * |a - b| := by
    intro a b ha hb
    rcases le_total a b with hab | hab
    · have h1 := hgup a b hab hb.2
      have h2 := hglo a b ha.1 hab hb.2
      have h3 : 0 ≤ (1 - η) * (b - a) := mul_nonneg (by linarith) (by linarith)
      rw [abs_sub_comm (g a), abs_of_nonneg (by linarith), abs_sub_comm a,
        abs_of_nonneg (by linarith)]
      exact h1
    · have h1 := hgup b a hab ha.2
      have h2 := hglo b a hb.1 hab ha.2
      have h3 : 0 ≤ (1 - η) * (a - b) := mul_nonneg (by linarith) (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact h1
  have hgcont : ContinuousOn g (Icc 0 (C+1)) := by
    have hK : (0:ℝ) ≤ φ + η := by linarith
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨φ + η, hK⟩) ?_).continuousOn
    intro a ha b hb
    rw [Real.dist_eq, Real.dist_eq]
    exact hglip a b ha hb
  have hgc : Continuous (fun y => g (max 0 (min y C))) :=
    hgcont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      (fun y => ⟨le_max_left _ _, max_le (by linarith) ((min_le_right _ _).trans (by linarith))⟩)
  have hVgZ : ∀ j, Integrable (fun ω => V j ω * g (Z j ω)) P := by
    intro j
    have hgZm : Measurable (fun ω => g (Z j ω)) := by
      rw [hZ]; exact hgc.measurable.comp (hmeasu' j)
    refine Integrable.of_bound ((hVm' j).mul hgZm).aestronglyMeasurable
      (|g 0| + (φ + η) * (C + 1)) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hV1 : |V j ω| ≤ 1 := by rcases hV01 j ω with h | h <;> simp [h]
    have hg1 : |g (Z j ω)| ≤ |g 0| + (φ + η) * (C + 1) := by
      have hZ1 := hZbd j ω
      have := hglip (Z j ω) 0 ⟨hZ1.1, by linarith⟩ ⟨le_rfl, by linarith⟩
      have h2 : |Z j ω - 0| ≤ C + 1 := by rw [sub_zero, abs_of_nonneg hZ1.1]; linarith
      have h3 := abs_sub_abs_le_abs_sub (g (Z j ω)) (g 0)
      have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ φ + η)
      linarith
    calc |V j ω| * |g (Z j ω)| ≤ 1 * (|g 0| + (φ + η) * (C + 1)) :=
          mul_le_mul hV1 hg1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  -- one-step property on each cell
  have hstepj : ∀ j, Integrable (fun ω => V j ω * G (Z j ω + (Lv.X (τ (j+1)) ω - Lv.X (τ j) ω))) P ∧
      ρ * ∫ ω, V j ω * G (Z j ω + (Lv.X (τ (j+1)) ω - Lv.X (τ j) ω)) ∂P -
        ∫ ω, V j ω * g (Z j ω) ∂P ≤ h * (2 * ε) := by
    intro j
    have hd : ((τ (j+1) : ℝ≥0) : ℝ) - (τ j : ℝ) = h := by rw [hτc, hτc]; push_cast; ring
    have hlt : τ j < τ (j+1) := by rw [← NNReal.coe_lt_coe, ← sub_pos, hd]; exact hhpos
    obtain ⟨hi, hineq⟩ := hSP (τ j) (τ (j+1)) hlt (by rw [hd]; exact hnh) (V j) (Z j) (hVm j)
      (hZm j) (hV01 j) (hZbd j)
    refine ⟨hi, ?_⟩
    rw [hd] at hineq
    rw [hρ]; exact hineq
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Ω → ℝ, M = fun j ω => e j * (ρ * (V j ω *
      G (Z j ω + (Lv.X (τ (j+1)) ω - Lv.X (τ j) ω))) - V j ω * g (Z j ω)) := ⟨_, rfl⟩
  have hMint : ∀ j, Integrable (M j) P := fun j => by
    rw [hM]; exact (((hstepj j).1.const_mul ρ).sub (hVgZ j)).const_mul (e j)
  have hMle : ∀ j, ∫ ω, M j ω ∂P ≤ h * (2 * ε) := by
    intro j
    rw [hM]; simp only
    rw [integral_const_mul, integral_sub ((hstepj j).1.const_mul ρ) (hVgZ j), integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (hstepj j).2 (he0 j)
    have hh2 : 0 ≤ h * (2 * ε) := by positivity
    have h2 : e j * (h * (2 * ε)) ≤ h * (2 * ε) := by nlinarith [he1 j]
    linarith
  have heσm : Measurable (fun ω => e (σ ω)) := measurable_from_nat.comp hσmeas
  have heσint : Integrable (fun ω => e (σ ω)) P :=
    Integrable.of_bound heσm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (he0 _)]; exact he1 _)
  -- injections on the grid
  obtain ⟨B, hB⟩ : ∃ B : Ω → ℝ, B = fun ω => ∑ j ∈ Finset.range n,
      V j ω * (e (j+1) * (π.R (τ (j+1)) ω - π.R (τ j) ω)) := ⟨_, rfl⟩
  have hBm : Measurable B := by
    rw [hB]
    exact Finset.measurable_sum _ (fun j _ => (hVm' j).mul
      (measurable_const.mul ((hmeasR' (j+1)).sub (hmeasR' j))))
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω => by
    rw [hB]; exact Finset.sum_nonneg (fun j _ => mul_nonneg (hV0 j ω) (mul_nonneg (he0 _) (hdr0 j ω)))
  have hBs : ∀ ω, B ω = ∑ j ∈ Finset.range (σ ω), e (j+1) * (π.R (τ (j+1)) ω - π.R (τ j) ω) := by
    intro ω
    have := sumV ω (fun j => e (j+1) * (π.R (τ (j+1)) ω - π.R (τ j) ω))
    rw [hB]; exact this
  -- dividends on the grid
  obtain ⟨A, hA⟩ : ∃ A : Ω → ℝ, A = fun ω => Lp 0 ω + ∑ j ∈ Finset.range n,
      V j ω * (e j * (Lp (j+1) ω - Lp j ω)) := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P1 : Ω → ℝ, P1 = fun ω => (1 - η) * (Lp 0 ω + ∑ j ∈ Finset.range n,
      V j ω * (e (j+1) * (Lp (j+1) ω - Lp j ω))) := ⟨_, rfl⟩
  have hAm : Measurable A := by
    rw [hA]
    exact (hmeasLp' 0).add (Finset.measurable_sum _ (fun j _ => (hVm' j).mul
      (measurable_const.mul ((hmeasLp' (j+1)).sub (hmeasLp' j)))))
  have hP1m : Measurable P1 := by
    rw [hP1]
    exact measurable_const.mul ((hmeasLp' 0).add (Finset.measurable_sum _ (fun j _ => (hVm' j).mul
      (measurable_const.mul ((hmeasLp' (j+1)).sub (hmeasLp' j))))))
  have hP1nn : ∀ ω, 0 ≤ P1 ω := fun ω => by
    rw [hP1]
    exact mul_nonneg (by linarith) (add_nonneg (hLp0 0 ω) (Finset.sum_nonneg (fun j _ =>
      mul_nonneg (hV0 j ω) (mul_nonneg (he0 _) (hdl0 j ω)))))
  -- pathwise decomposition of the discounted dividends and injections
  have hDLp : ∀ ω, discountedIntegral q (fun t => π.L t ω) ≤ ENNReal.ofReal (A ω) +
      discOn q (fun t => π.L t ω) (Ioi ((σ ω : ℕ) * h)) := by
    intro ω
    rw [GridAux.disc_grid (hLmono ω) (hL0 ω) q h hhpos.le (σ ω)]
    gcongr
    have hcell : ∀ j ∈ Finset.range (σ ω), discOn q (fun t => π.L t ω)
        (Ioc ((j:ℕ) * h) (((j+1 : ℕ):ℝ) * h)) ≤ ENNReal.ofReal (e j * (Lp (j+1) ω - Lp j ω)) := by
      intro j _
      have := (discOn_cell (hLmono ω) (hL0 ω) hq.le ((j:ℕ) * h) (((j+1:ℕ):ℝ) * h) (by positivity)
        (by push_cast; nlinarith)).2
      rw [he, hLp]; exact this
    have hr0 : rlim (fun t => π.L t ω) 0 = Lp 0 ω := by rw [hLp]; simp
    have hsA : A ω = Lp 0 ω + ∑ j ∈ Finset.range (σ ω), e j * (Lp (j+1) ω - Lp j ω) := by
      have := sumV ω (fun j => e j * (Lp (j+1) ω - Lp j ω))
      rw [hA]; exact congrArg (Lp 0 ω + ·) this
    rw [hr0, hsA, ENNReal.ofReal_add (hLp0 0 ω) (Finset.sum_nonneg (fun j _ =>
      mul_nonneg (he0 j) (hdl0 j ω))), ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      mul_nonneg (he0 j) (hdl0 j ω))]
    gcongr with j hj
    exact hcell j hj
  have hDRp : ∀ ω, ENNReal.ofReal (B ω) + discOn q (fun t => π.R t ω) (Ioi ((σ ω : ℕ) * h)) ≤
      discountedIntegral q (fun t => π.R t ω) := by
    intro ω
    rw [GridAux.disc_grid (hRmono ω) (hR0 ω) q h hhpos.le (σ ω)]
    gcongr
    rw [hBs ω, ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (he0 _) (hdr0 j ω))]
    refine le_trans ?_ le_add_self
    gcongr with j hj
    have := (discOn_cell (hRmono ω) (hR0 ω) hq.le ((j:ℕ) * h) (((j+1:ℕ):ℝ) * h) (by positivity)
      (by push_cast; nlinarith)).1
    have hr1 : rlim (fun t => π.R t ω) (((j+1:ℕ):ℝ) * h) = π.R (τ (j+1)) ω :=
      rlim_of_rightCont (hRmono ω) (hR0 ω) (hRrc ω) (τ (j+1))
    have hr2 : rlim (fun t => π.R t ω) ((j:ℕ) * h) = π.R (τ j) ω :=
      rlim_of_rightCont (hRmono ω) (hR0 ω) (hRrc ω) (τ j)
    rw [hr1, hr2] at this
    rw [he]; exact this
  -- good paths: the controlled reserve is nonnegative on the grid
  have hgood : ∀ᵐ ω ∂P, ∀ j, 0 ≤ u j ω := by
    filter_upwards [GridAux.cr_nonneg Lv hπ] with ω hω j
    rw [hu]; exact hω _ (by positivity)
  -- pathwise inequality
  have hpath : ∀ᵐ ω ∂P, P1 ω + (1 - η) * (e (σ ω) * u (σ ω) ω) ≤
      g x + |g 0| * e (σ ω) + ∑ j ∈ Finset.range n, M j ω + (φ + η) * B ω := by
    filter_upwards [hgood] with ω hω
    have hZu : ∀ j < σ ω, Z j ω = u j ω := by
      intro j hj
      have := ((hσlt ω j).1 hj).2 j le_rfl
      rw [hZ]; simp only
      rw [min_eq_left this, max_eq_right (hω j)]
    have hterm : ∀ j ∈ Finset.range (σ ω), e (j+1) * G (u (j+1) ω) - e j * G (u j ω) ≤
        (φ + η) * (e (j+1) * (π.R (τ (j+1)) ω - π.R (τ j) ω)) -
        (1 - η) * (e (j+1) * (Lp (j+1) ω - Lp j ω)) +
        e j * (ρ * G (u j ω + (Lv.X (τ (j+1)) ω - Lv.X (τ j) ω)) - g (u j ω)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hujC : u j ω ≤ C := ((hσlt ω j).1 hj).2 j le_rfl
      have hGu : G (u j ω) = g (u j ω) := hGg _ (by linarith)
      obtain ⟨w, hw⟩ : ∃ w, w = u j ω + (Lv.X (τ (j+1)) ω - Lv.X (τ j) ω) := ⟨_, rfl⟩
      rw [← hw]
      have hu1 := husucc j ω
      have k1 := hGup w (w + (π.R (τ (j+1)) ω - π.R (τ j) ω)) (by linarith [hdr0 j ω])
      have hk : w + (π.R (τ (j+1)) ω - π.R (τ j) ω) - u (j+1) ω = Lp (j+1) ω - Lp j ω := by
        rw [hu1, hw]; ring
      have k2 := hGlo (u (j+1) ω) (w + (π.R (τ (j+1)) ω - π.R (τ j) ω)) (hω _)
        (by linarith [hdl0 j ω])
      rw [hk] at k2
      have hk1 : w + (π.R (τ (j+1)) ω - π.R (τ j) ω) - w = π.R (τ (j+1)) ω - π.R (τ j) ω := by ring
      rw [hk1] at k1
      have k : G (u (j+1) ω) - G w ≤ (φ + η) * (π.R (τ (j+1)) ω - π.R (τ j) ω) -
          (1 - η) * (Lp (j+1) ω - Lp j ω) := by linarith
      have k' := mul_le_mul_of_nonneg_left k (he0 (j+1))
      rw [hGu, hesucc]
      rw [hesucc] at k'
      linear_combination k'
    have hsum := Finset.sum_le_sum hterm
    have htel : ∑ j ∈ Finset.range (σ ω), (e (j+1) * G (u (j+1) ω) - e j * G (u j ω)) =
        e (σ ω) * G (u (σ ω) ω) - e 0 * G (u 0 ω) :=
      Finset.sum_range_sub (fun j => e j * G (u j ω)) (σ ω)
    rw [htel, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, he_zero, one_mul] at hsum
    have hB' : ∑ j ∈ Finset.range (σ ω), e (j+1) * (π.R (τ (j+1)) ω - π.R (τ j) ω) = B ω :=
      (hBs ω).symm
    have hD' : ∑ j ∈ Finset.range n, V j ω * (e (j+1) * (Lp (j+1) ω - Lp j ω)) =
        ∑ j ∈ Finset.range (σ ω), e (j+1) * (Lp (j+1) ω - Lp j ω) :=
      sumV ω (fun j => e (j+1) * (Lp (j+1) ω - Lp j ω))
    have hM' : ∑ j ∈ Finset.range n, M j ω = ∑ j ∈ Finset.range (σ ω),
        e j * (ρ * G (u j ω + (Lv.X (τ (j+1)) ω - Lv.X (τ j) ω)) - g (u j ω)) := by
      have h1 : ∀ j, M j ω = V j ω * (e j * (ρ * G (Z j ω + (Lv.X (τ (j+1)) ω - Lv.X (τ j) ω)) -
          g (Z j ω))) := fun j => by rw [hM]; ring
      simp only [h1]
      rw [sumV ω (fun j => e j * (ρ * G (Z j ω + (Lv.X (τ (j+1)) ω - Lv.X (τ j) ω)) - g (Z j ω)))]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [hZu j (Finset.mem_range.1 hj)]
    rw [hB'] at hsum
    -- endpoints
    have hE1 : (1 - η) * (x - u 0 ω) ≤ G x - G (u 0 ω) :=
      hGlo (u 0 ω) x (hω 0) (by rw [hu0eq]; linarith [hLp0 0 ω])
    rw [hGg x (by linarith), show x - u 0 ω = Lp 0 ω by rw [hu0eq]; ring] at hE1
    have hE2 : (1 - η) * (u (σ ω) ω - 0) ≤ G (u (σ ω) ω) - G 0 := hGlo 0 _ le_rfl (hω _)
    rw [hGg 0 (by linarith), sub_zero] at hE2
    have hg0 := neg_abs_le (g 0)
    have hE2' : e (σ ω) * ((1 - η) * u (σ ω) ω - |g 0|) ≤ e (σ ω) * G (u (σ ω) ω) :=
      mul_le_mul_of_nonneg_left (by linarith) (he0 _)
    have hP1e : P1 ω = (1 - η) * (Lp 0 ω + ∑ j ∈ Finset.range (σ ω),
        e (j+1) * (Lp (j+1) ω - Lp j ω)) := by rw [hP1]; simp only; rw [hD']
    rw [hP1e, hM']
    nlinarith
  -- integrability of the injection term
  have hBlint : ∫⁻ ω, ENNReal.ofReal (B ω) ∂P +
      ∫⁻ ω, discOn q (fun t => π.R t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) ∂P ≤
      ∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P := by
    rw [← lintegral_add_left hBm.ennreal_ofReal]; exact lintegral_mono hDRp
  have hBint : Integrable B P := by
    refine ⟨hBm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hB0)).2 ?_⟩
    exact lt_of_le_of_lt (le_self_add.trans hBlint) (lt_top_iff_ne_top.2 hDR)
  have hBofR : ENNReal.ofReal (∫ ω, B ω ∂P) = ∫⁻ ω, ENNReal.ofReal (B ω) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hBint (ae_of_all _ hB0)
  have htRne : ∫⁻ ω, discOn q (fun t => π.R t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top hDR (le_add_self.trans hBlint)
  have hIBne : ∫⁻ ω, ENNReal.ofReal (B ω) ∂P ≠ ⊤ := by rw [← hBofR]; exact ENNReal.ofReal_ne_top
  have hBtR : (∫ ω, B ω ∂P) + (∫⁻ ω, discOn q (fun t => π.R t ω)
      (Ioi (((σ ω : ℕ) : ℝ) * h)) ∂P).toReal ≤
      (∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P).toReal := by
    have := ENNReal.toReal_mono hDR hBlint
    rw [ENNReal.toReal_add hIBne htRne, ← hBofR, ENNReal.toReal_ofReal
      (integral_nonneg hB0)] at this
    exact this
  -- the right-hand side as a function
  obtain ⟨Rf, hRf⟩ : ∃ Rf : Ω → ℝ, Rf = fun ω => g x + |g 0| * e (σ ω) +
      ∑ j ∈ Finset.range n, M j ω + (φ + η) * B ω := ⟨_, rfl⟩
  have hint1 : Integrable (fun ω => g x + |g 0| * e (σ ω)) P :=
    (integrable_const _).add (heσint.const_mul _)
  have hint2 : Integrable (fun ω => ∑ j ∈ Finset.range n, M j ω) P :=
    integrable_finsetSum _ (fun j _ => hMint j)
  have hRint : Integrable Rf P := by
    rw [hRf]; exact (hint1.add hint2).add (hBint.const_mul _)
  have hRval : ∫ ω, Rf ω ∂P = g x + |g 0| * (∫ ω, e (σ ω) ∂P) +
      ∑ j ∈ Finset.range n, (∫ ω, M j ω ∂P) + (φ + η) * (∫ ω, B ω ∂P) := by
    have hint3 : Integrable (fun ω => g x + |g 0| * e (σ ω) + ∑ j ∈ Finset.range n, M j ω) P :=
      hint1.add hint2
    rw [hRf]; beta_reduce
    rw [integral_add hint3 (hBint.const_mul _), integral_add hint1 hint2,
      integral_add (integrable_const _) (heσint.const_mul _), integral_const, integral_const_mul,
      integral_finsetSum _ (fun j _ => hMint j), integral_const_mul]
    simp
  have hRnn : 0 ≤ᵐ[P] Rf := by
    filter_upwards [hpath, hgood] with ω hω hω'
    have : 0 ≤ P1 ω + (1 - η) * (e (σ ω) * u (σ ω) ω) :=
      add_nonneg (hP1nn ω) (mul_nonneg (by linarith) (mul_nonneg (he0 _) (hω' _)))
    rw [hRf]; exact this.trans hω
  -- the sum of the one-step errors
  have hMsum : ∑ j ∈ Finset.range n, (∫ ω, M j ω ∂P) ≤ 2 * ε * T := by
    calc ∑ j ∈ Finset.range n, (∫ ω, M j ω ∂P) ≤ ∑ j ∈ Finset.range n, h * (2 * ε) :=
          Finset.sum_le_sum (fun j _ => hMle j)
      _ = 2 * ε * T := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hnh_eq]; ring
  -- the expected discount at the stopping index
  have hmeasE := (exceed_tendsto Lv hπ T).1 C
  have hEb : ∫ ω, e (σ ω) ∂P ≤ Real.exp (-(q * T)) + (P (exceedSet Lv x π T C)).toReal := by
    have hind : Integrable (fun ω => (exceedSet Lv x π T C).indicator (1 : Ω → ℝ) ω) P :=
      (integrable_const (1:ℝ)).indicator hmeasE
    calc ∫ ω, e (σ ω) ∂P ≤ ∫ ω, (Real.exp (-(q * T)) +
          (exceedSet Lv x π T C).indicator (1 : Ω → ℝ) ω) ∂P := by
          refine integral_mono heσint ((integrable_const _).add hind) (fun ω => ?_)
          simp only
          have hi0 : 0 ≤ (exceedSet Lv x π T C).indicator (1 : Ω → ℝ) ω :=
            Set.indicator_nonneg (fun _ _ => zero_le_one) ω
          by_cases hsn : σ ω = n
          · rw [hsn, he]; simp only
            rw [hnh_eq, neg_mul]; linarith
          · have hlt : σ ω < n := lt_of_le_of_ne (hσle ω) hsn
            have hCu : C < u (σ ω) ω := by
              rcases hσspec ω with h1 | h1
              · omega
              · exact h1
            have hmem : ω ∈ exceedSet Lv x π T C := by
              refine ⟨((σ ω : ℕ) : ℝ) * h, by positivity, ?_, ?_⟩
              · rw [← hnh_eq]
                have : ((σ ω : ℕ) : ℝ) ≤ n := by exact_mod_cast hσle ω
                exact mul_le_mul_of_nonneg_right this hhpos.le
              · rw [hu] at hCu; exact hCu
            rw [Set.indicator_of_mem hmem]
            have := he1 (σ ω)
            have := Real.exp_pos (-(q * T))
            simp only [Pi.one_apply]; linarith
      _ = Real.exp (-(q * T)) + (P (exceedSet Lv x π T C)).toReal := by
          rw [integral_add (integrable_const _) hind, integral_const, integral_indicator_one hmeasE]
          simp [measureReal_def]
  -- tail bound at the stopping index
  have hS : ∀ ω, σ ω < n + 1 := fun ω => Nat.lt_succ_of_le (hσle ω)
  have htl := htail x π hπ n (fun j => τ j) (fun ω => ⟨σ ω, hS ω⟩) (fun j => by
    have : {ω | (⟨σ ω, hS ω⟩ : Fin (n+1)) = j} = {ω | σ ω = j.val} := by
      ext ω; simp [Fin.ext_iff]
    rw [this]; exact hseteq j)
  have htl' : ∫⁻ ω, discOn q (fun t => π.L t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (e (σ ω) * u (σ ω) ω) ∂P +
        ENNReal.ofReal K₀ * ∫⁻ ω, ENNReal.ofReal (e (σ ω)) ∂P +
        ∫⁻ ω, discOn q (fun t => π.R t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) ∂P := by
    rw [he, hu]; exact htl
  -- pointwise bound for the dividends
  have hc0 : 0 ≤ (1 - η) * ρ := mul_nonneg (by linarith) hρpos.le
  have hc1 : (1 - η) * ρ ≤ 1 - η := by nlinarith
  have hLpt : ∀ ω, ENNReal.ofReal ((1 - η) * ρ) * discountedIntegral q (fun t => π.L t ω) ≤
      ENNReal.ofReal (P1 ω) + ENNReal.ofReal ((1 - η) * ρ) *
        discOn q (fun t => π.L t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) := by
    intro ω
    have hρA : ρ * A ω ≤ Lp 0 ω + ∑ j ∈ Finset.range n,
        V j ω * (e (j+1) * (Lp (j+1) ω - Lp j ω)) := by
      rw [hA]; simp only; rw [mul_add, Finset.mul_sum]
      refine add_le_add (mul_le_of_le_one_left (hLp0 0 ω) hρ1) (le_of_eq (Finset.sum_congr rfl
        (fun j _ => by rw [hesucc]; ring)))
    have hcA : (1 - η) * ρ * A ω ≤ P1 ω := by
      rw [hP1, mul_assoc]; exact mul_le_mul_of_nonneg_left hρA (by linarith)
    calc ENNReal.ofReal ((1 - η) * ρ) * discountedIntegral q (fun t => π.L t ω)
        ≤ ENNReal.ofReal ((1 - η) * ρ) * (ENNReal.ofReal (A ω) +
            discOn q (fun t => π.L t ω) (Ioi (((σ ω : ℕ) : ℝ) * h))) := by gcongr; exact hDLp ω
      _ = ENNReal.ofReal ((1 - η) * ρ * A ω) + ENNReal.ofReal ((1 - η) * ρ) *
            discOn q (fun t => π.L t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) := by
          rw [mul_add, ENNReal.ofReal_mul hc0]
      _ ≤ _ := by gcongr
  have hca : ENNReal.ofReal ((1 - η) * ρ) * ∫⁻ ω, ENNReal.ofReal (e (σ ω) * u (σ ω) ω) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal ((1 - η) * (e (σ ω) * u (σ ω) ω)) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hgood] with ω hω
    rw [← ENNReal.ofReal_mul hc0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc1 (mul_nonneg (he0 _) (hω _)))
  have hc1' : ENNReal.ofReal ((1 - η) * ρ) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have hPR : ∫⁻ ω, ENNReal.ofReal (P1 ω) ∂P +
      ∫⁻ ω, ENNReal.ofReal ((1 - η) * (e (σ ω) * u (σ ω) ω)) ∂P ≤
      ENNReal.ofReal (∫ ω, Rf ω ∂P) := by
    rw [← lintegral_add_left hP1m.ennreal_ofReal, ofReal_integral_eq_lintegral_ofReal hRint hRnn]
    refine lintegral_mono_ae ?_
    filter_upwards [hpath, hgood] with ω hω hω'
    rw [← ENNReal.ofReal_add (hP1nn ω) (mul_nonneg (by linarith) (mul_nonneg (he0 _) (hω' _)))]
    apply ENNReal.ofReal_le_ofReal
    rw [hRf]; exact hω
  have hEofR : ∫⁻ ω, ENNReal.ofReal (e (σ ω)) ∂P = ENNReal.ofReal (∫ ω, e (σ ω) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal heσint (ae_of_all _ fun ω => he0 _)).symm
  have hchain : ENNReal.ofReal ((1 - η) * ρ) * ∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P ≤
      ENNReal.ofReal (∫ ω, Rf ω ∂P) + ENNReal.ofReal (K₀ * ∫ ω, e (σ ω) ∂P) +
        ENNReal.ofReal (∫⁻ ω, discOn q (fun t => π.R t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) ∂P).toReal := by
    rw [ENNReal.ofReal_toReal htRne, ENNReal.ofReal_mul hK₀, ← hEofR]
    calc ENNReal.ofReal ((1 - η) * ρ) * ∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P
        = ∫⁻ ω, ENNReal.ofReal ((1 - η) * ρ) * discountedIntegral q (fun t => π.L t ω) ∂P :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ω, (ENNReal.ofReal (P1 ω) + ENNReal.ofReal ((1 - η) * ρ) *
            discOn q (fun t => π.L t ω) (Ioi (((σ ω : ℕ) : ℝ) * h))) ∂P := lintegral_mono hLpt
      _ = ∫⁻ ω, ENNReal.ofReal (P1 ω) ∂P + ENNReal.ofReal ((1 - η) * ρ) *
            ∫⁻ ω, discOn q (fun t => π.L t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) ∂P := by
          rw [lintegral_add_left hP1m.ennreal_ofReal, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (P1 ω) ∂P + ENNReal.ofReal ((1 - η) * ρ) *
            (∫⁻ ω, ENNReal.ofReal (e (σ ω) * u (σ ω) ω) ∂P +
              ENNReal.ofReal K₀ * ∫⁻ ω, ENNReal.ofReal (e (σ ω)) ∂P +
              ∫⁻ ω, discOn q (fun t => π.R t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) ∂P) := by
          gcongr
      _ ≤ ∫⁻ ω, ENNReal.ofReal (P1 ω) ∂P +
            (∫⁻ ω, ENNReal.ofReal ((1 - η) * (e (σ ω) * u (σ ω) ω)) ∂P +
              ENNReal.ofReal K₀ * ∫⁻ ω, ENNReal.ofReal (e (σ ω)) ∂P +
              ∫⁻ ω, discOn q (fun t => π.R t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) ∂P) := by
          rw [mul_add, mul_add]
          exact add_le_add le_rfl (add_le_add (add_le_add hca
            ((mul_le_mul_of_nonneg_right hc1' (by simp)).trans_eq (one_mul _)))
            ((mul_le_mul_of_nonneg_right hc1' (by simp)).trans_eq (one_mul _)))
      _ = (∫⁻ ω, ENNReal.ofReal (P1 ω) ∂P +
            ∫⁻ ω, ENNReal.ofReal ((1 - η) * (e (σ ω) * u (σ ω) ω)) ∂P) +
              ENNReal.ofReal K₀ * ∫⁻ ω, ENNReal.ofReal (e (σ ω)) ∂P +
              ∫⁻ ω, discOn q (fun t => π.R t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) ∂P := by rw [← add_assoc, ← add_assoc]
      _ ≤ _ := add_le_add (add_le_add hPR le_rfl) le_rfl
  -- final real arithmetic
  refine hchain.trans ?_
  have hIR0 : 0 ≤ ∫ ω, Rf ω ∂P := integral_nonneg_of_ae hRnn
  have hE0 : 0 ≤ ∫ ω, e (σ ω) ∂P := integral_nonneg (fun ω => he0 _)
  rw [← ENNReal.ofReal_add hIR0 (mul_nonneg hK₀ hE0),
    ← ENNReal.ofReal_add (add_nonneg hIR0 (mul_nonneg hK₀ hE0)) ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [hRval]
  set tR := (∫⁻ ω, discOn q (fun t => π.R t ω) (Ioi (((σ ω : ℕ) : ℝ) * h)) ∂P).toReal
  have htR0 : 0 ≤ tR := ENNReal.toReal_nonneg
  have k1 := mul_le_mul_of_nonneg_left hBtR (by linarith : (0:ℝ) ≤ φ + η)
  have k2 : 0 ≤ (φ + η - 1) * tR := mul_nonneg (by linarith) htR0
  have k3 := mul_le_mul_of_nonneg_left hEb (add_nonneg (abs_nonneg (g 0)) hK₀)
  nlinarith

end AvramDividend.BailOut.VF



/-!
# VF module Top: assembly of the verification theorem

If `D_R := E∫e^{-qt}dR = ∞` then `policyValue = D_L - φ·∞ = ⊥` (EReal: `⊤ - ⊤ = ⊥`).
Otherwise, for `C ≥ max x 1`, `0 < ε < 1/2`, `T > 0`: `approx_bailout` gives `g = affExp φ β a`;
`step_affine` (with `α = φ`, `s₁ = 1`) gives `StepProp`; `grid_bound` (with `η = ε`) gives for large `n`
`(1-ε)e^{-qT/n} D_L ≤ w x + ε + (φ+ε) D_R + 2εT + K (e^{-qT} + P(exceedSet T C))`,
`K = |w 0| + φ + 1 + K₀` independent of `ε, C, n`. Let `n → ∞`, `ε → 0`, `C → ∞` (`exceed_tendsto`),
`T → ∞`: `D_L ≤ w x + φ D_R` (finite), i.e. `policyValue ≤ w x`.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VF

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}


/-! ### Helpers (prefix `top_`): a deterministic bump of a policy -/

lemma top_rightLim_add (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g) (x : ℝ) :
    Function.rightLim (fun t => f t + g t) x = Function.rightLim f x + Function.rightLim g x :=
  rightLim_eq_of_tendsto ((hf.tendsto_rightLim x).add (hg.tendsto_rightLim x))

lemma top_jump_measure (E : ℝ → ℝ) (hE : Monotone E) (c : ℝ) (hc : 0 ≤ c)
    (hr : ∀ x, Function.rightLim E x = if 1 ≤ x then c else 0) :
    hE.stieltjesFunction.measure = ENNReal.ofReal c • Measure.dirac (1 : ℝ) := by
  refine Measure.ext_of_Ioc _ _ (fun a b hab => ?_)
  rw [StieltjesFunction.measure_Ioc, Monotone.stieltjesFunction_eq, Monotone.stieltjesFunction_eq,
    hr, hr, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioc]
  by_cases h1 : a < 1 <;> by_cases h2 : 1 ≤ b
  · have : ¬ 1 ≤ a := not_le.mpr h1
    simp [this, h2, Set.indicator, h1]
  · have : ¬ 1 ≤ a := not_le.mpr h1
    simp [this, h2, Set.indicator]
  · have : 1 ≤ a := not_lt.mp h1
    have hb : 1 ≤ b := le_trans this hab.le
    simp [this, hb, Set.indicator, h1]
  · have : 1 ≤ a := not_lt.mp h1
    exact absurd (le_trans this hab.le) h2

lemma top_disc_add_jump (A B : ℝ≥0 → ℝ) (hA : Monotone (pathExt A)) (E : ℝ → ℝ) (hE : Monotone E)
    (hBE : pathExt B = E) (c : ℝ) (hc : 0 ≤ c)
    (hr : ∀ x, Function.rightLim E x = if 1 ≤ x then c else 0) (q : ℝ) :
    discountedIntegral q (fun t => A t + B t) =
      discountedIntegral q A + ENNReal.ofReal (c * Real.exp (-q)) := by
  have hsum : pathExt (fun t => A t + B t) = fun t => pathExt A t + E t := by
    funext t; rw [← hBE]; unfold pathExt; split_ifs <;> simp
  have hm : Monotone (pathExt (fun t => A t + B t)) := by rw [hsum]; exact hA.add hE
  have hS : hm.stieltjesFunction = hA.stieltjesFunction + hE.stieltjesFunction := by
    ext x
    show Function.rightLim (pathExt (fun t => A t + B t)) x =
      Function.rightLim (pathExt A) x + Function.rightLim E x
    rw [hsum]; exact top_rightLim_add _ _ hA hE x
  unfold discountedIntegral pathMeasure
  rw [dif_pos hm, dif_pos hA, hS, StieltjesFunction.measure_add, top_jump_measure E hE c hc hr,
    lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, ENNReal.ofReal_mul hc]
  simp

lemma top_EL_mono (c : ℝ) (hc : 0 ≤ c) : Monotone (fun t : ℝ => if 1 < t then c else 0) := by
  intro s t hst; dsimp only; split_ifs with h1 h2 <;> first | exact le_rfl | exact hc |
    exact absurd (h1.trans_le hst) h2

lemma top_ER_mono (c : ℝ) (hc : 0 ≤ c) : Monotone (fun t : ℝ => if 1 ≤ t then c else 0) := by
  intro s t hst; dsimp only; split_ifs with h1 h2 <;> first | exact le_rfl | exact hc |
    exact absurd (h1.trans hst) h2

lemma top_rl_jump (E : ℝ → ℝ) (c : ℝ) (hE1 : ∀ t, 1 < t → E t = c) (hE0 : ∀ t, t < 1 → E t = 0)
    (x : ℝ) : Function.rightLim E x = if 1 ≤ x then c else 0 := by
  split_ifs with h
  · apply rightLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hE1 t (lt_of_le_of_lt h ht)).symm
  · push Not at h
    apply rightLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h] with t ht
    exact (hE0 t ht.2).symm

lemma top_pathExt_L (c : ℝ) :
    pathExt (fun t : ℝ≥0 => if (1 : ℝ≥0) < t then c else 0) = fun t : ℝ => if 1 < t then c else 0 := by
  funext t; unfold pathExt
  by_cases ht : t < 0
  · have : ¬ (1 : ℝ) < t := by linarith
    simp [ht, this]
  · simp only [ht, if_false]
    have : (1 : ℝ≥0) < t.toNNReal ↔ (1 : ℝ) < t := by
      rw [Real.lt_toNNReal_iff_coe_lt]; simp
    by_cases h : (1:ℝ) < t
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

lemma top_pathExt_R (c : ℝ) :
    pathExt (fun t : ℝ≥0 => if (1 : ℝ≥0) ≤ t then c else 0) = fun t : ℝ => if 1 ≤ t then c else 0 := by
  funext t; unfold pathExt
  by_cases ht : t < 0
  · have : ¬ (1 : ℝ) ≤ t := by linarith
    simp [ht, this]
  · simp only [ht, if_false]
    have : (1 : ℝ≥0) ≤ t.toNNReal ↔ (1 : ℝ) ≤ t := by
      rw [Real.le_toNNReal_iff_coe_le (not_lt.mp ht)]; simp
    by_cases h : (1:ℝ) ≤ t
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

lemma top_pathExt_mono (A : ℝ≥0 → ℝ) (hA : Monotone A) (h0 : A 0 = 0) : Monotone (pathExt A) := by
  intro s t hst; unfold pathExt
  split_ifs with h1 h2 h2
  · exact le_rfl
  · rw [← h0]; exact hA bot_le
  · linarith
  · exact hA (Real.toNNReal_le_toNNReal hst)

lemma top_disc_L (A : ℝ≥0 → ℝ) (hA : Monotone A) (h0 : A 0 = 0) (c : ℝ) (hc : 0 ≤ c) (q : ℝ) :
    discountedIntegral q (fun t => A t + (if (1 : ℝ≥0) < t then c else 0)) =
      discountedIntegral q A + ENNReal.ofReal (c * Real.exp (-q)) :=
  top_disc_add_jump A _ (top_pathExt_mono A hA h0) _ (top_EL_mono c hc) (top_pathExt_L c) c hc
    (top_rl_jump _ c (fun t ht => if_pos ht) (fun t ht => if_neg (not_lt.mpr ht.le))) q

lemma top_disc_R (A : ℝ≥0 → ℝ) (hA : Monotone A) (h0 : A 0 = 0) (c : ℝ) (hc : 0 ≤ c) (q : ℝ) :
    discountedIntegral q (fun t => A t + (if (1 : ℝ≥0) ≤ t then c else 0)) =
      discountedIntegral q A + ENNReal.ofReal (c * Real.exp (-q)) :=
  top_disc_add_jump A _ (top_pathExt_mono A hA h0) _ (top_ER_mono c hc) (top_pathExt_R c) c hc
    (top_rl_jump _ c (fun t ht => if_pos ht.le) (fun t ht => if_neg (not_le.mpr ht))) q

/-- bump: pay an extra lump `c` just after time `1` and inject `c` at time `1`. -/
noncomputable def topBump (π : Policy Ω) (c : ℝ) : Policy Ω :=
  ⟨fun t ω => π.L t ω + (if (1 : ℝ≥0) < t then c else 0),
   fun t ω => π.R t ω + (if (1 : ℝ≥0) ≤ t then c else 0)⟩

lemma top_bump_admissible (Lv : SpectrallyNegativeLevy P 𝓕) {q x : ℝ} {π : Policy Ω}
    (hπ : IsAdmissible Lv q x π) {c : ℝ} (hc : 0 ≤ c) :
    IsAdmissible Lv q x (topBump π c) ∧
      (∀ ω, discountedIntegral q (fun t => (topBump π c).L t ω) =
        discountedIntegral q (fun t => π.L t ω) + ENNReal.ofReal (c * Real.exp (-q))) ∧
      (∀ ω, discountedIntegral q (fun t => (topBump π c).R t ω) =
        discountedIntegral q (fun t => π.R t ω) + ENNReal.ofReal (c * Real.exp (-q))) := by
  obtain ⟨⟨hLm, hRm, hL0, hR0, hLc, hRc, hLa, hRa⟩, hV, hfin⟩ := hπ
  have hdL : ∀ ω, discountedIntegral q (fun t => (topBump π c).L t ω) =
      discountedIntegral q (fun t => π.L t ω) + ENNReal.ofReal (c * Real.exp (-q)) :=
    fun ω => top_disc_L (fun t => π.L t ω) (hLm ω) (hL0 ω) c hc q
  have hdR : ∀ ω, discountedIntegral q (fun t => (topBump π c).R t ω) =
      discountedIntegral q (fun t => π.R t ω) + ENNReal.ofReal (c * Real.exp (-q)) :=
    fun ω => top_disc_R (fun t => π.R t ω) (hRm ω) (hR0 ω) c hc q
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, hdL, hdR⟩
  · intro ω s t hst
    show π.L s ω + _ ≤ π.L t ω + _
    have h1 := hLm ω hst
    split_ifs with h2 h3 h3 <;> first | linarith | exact absurd (h2.trans_le hst) h3
  · intro ω s t hst
    show π.R s ω + _ ≤ π.R t ω + _
    have h1 := hRm ω hst
    split_ifs with h2 h3 h3 <;> first | linarith | exact absurd (h2.trans hst) h3
  · intro ω; show π.L 0 ω + _ = 0; simp [hL0 ω]
  · intro ω; show π.R 0 ω + _ = 0; simp [hR0 ω]
  · intro ω t
    show ContinuousWithinAt (fun s => π.L s ω + (if (1 : ℝ≥0) < s then c else 0)) (Iic t) t
    refine (hLc ω t).add ?_
    by_cases ht : 1 < t
    · refine ((continuousAt_const (y := c)).congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [show (1 : ℝ≥0) < s from hs]
    · refine (continuousWithinAt_const (b := (0:ℝ))).congr (fun s hs => ?_) (by simp [ht])
      have : ¬ (1 : ℝ≥0) < s := fun h => ht (h.trans_le hs)
      simp [this]
  · intro ω t
    show ContinuousWithinAt (fun s => π.R s ω + (if (1 : ℝ≥0) ≤ s then c else 0)) (Ici t) t
    refine (hRc ω t).add ?_
    by_cases ht : 1 ≤ t
    · refine (continuousWithinAt_const (b := c)).congr (fun s hs => ?_) (by simp [ht])
      have : (1 : ℝ≥0) ≤ s := ht.trans hs
      simp [this]
    · push Not at ht
      refine ((continuousAt_const (y := (0:ℝ))).congr ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [not_le.mpr (show s < 1 from hs)]
  · intro t; exact (hLa t).add measurable_const
  · intro t; exact (hRa t).add measurable_const
  · filter_upwards [hV] with ω hω t ht
    have := hω t ht
    unfold controlled at this ⊢
    show 0 ≤ x + Lv.X t ω - (π.L t ω + _) + (π.R t ω + _)
    split_ifs with h1 h2 h2
    · linarith
    · exact absurd h1.le h2
    · linarith
    · linarith
  · filter_upwards [hfin] with ω hω
    rw [hdR ω]
    exact ENNReal.add_lt_top.2 ⟨hω, ENNReal.ofReal_lt_top⟩

section Main

variable (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    (w : ℝ → ℝ) (hcont : Continuous w)
    (hext : ∀ x : ℝ, x ≤ 0 → w x = w 0 + φ * x)
    (hC2 : ContDiffOn ℝ 2 w (Set.Ioi 0))
    (hslope : ∀ x : ℝ, 0 < x → 1 ≤ deriv w x ∧ deriv w x ≤ φ)
    (hdom : ∀ x : ℝ, 0 < x →
      Integrable (fun y => w (x + y) - w x - (if |y| < 1 then deriv w x * y else 0))
        Lv.triplet.ν)
    (hgen : ∀ x : ℝ, 0 < x → generator Lv.triplet w x - q * w x ≤ 0)
    (x : ℝ) (hx : 0 ≤ x)

include hL hq hφ hcont hext hC2 hslope hdom hgen hx in
lemma top_instance : ∃ K : ℝ, 0 ≤ K ∧ ∀ π : Policy Ω, IsAdmissible Lv q x π →
    (∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P) ≠ ⊤ →
    ∀ ε T C : ℝ, 0 < ε → ε < 1 / 2 → 0 < T → max x 1 ≤ C →
      (∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P) ≠ ⊤ ∧
      (1 - ε) ^ 2 * (∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P).toReal ≤
        max (w x + ε + (φ + ε) * (∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P).toReal +
          2 * ε * T + K * (Real.exp (-(q * T)) + (P (exceedSet Lv x π T C)).toReal)) 0 := by
  obtain ⟨K₀, hK₀, hgrid⟩ := grid_bound Lv hL hq hφ
  refine ⟨|w 0| + φ + 1 + K₀, by positivity, ?_⟩
  intro π hπ hDR ε T C hε hε2 hT hC
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) hC
  have hC0 : 0 < C := by linarith
  have hxC : x ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨r, β, N, a, hr, -, hgx, hg0, hup, hlow, hgen'⟩ :=
    approx_bailout Lv hL hq hφ w hcont hext hC2 hslope hdom hgen C hC0 x hx hxC ε hε (by linarith)
  have hstep := step_affine Lv hL hq hC0 hε hr φ β a hgen' 1
  have hev := hgrid C x ε ε T hC0 hx hxC hε hε (by linarith) hT (affExp φ β a) hup hlow hstep π hπ hDR
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(q * (T / n)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => T / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat T
    have h1 : Tendsto (fun n : ℕ => Real.exp (-(q * (T / n)))) atTop (𝓝 (Real.exp (-(q * 0)))) :=
      (Real.continuous_exp.tendsto _).comp ((h0.const_mul q).neg)
    simpa using h1
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.exp (-(q * (T / n))) ∈ Ici (1 - ε) :=
    hlim.eventually (Ici_mem_nhds (by linarith))
  obtain ⟨n, hn1, hn2⟩ := (hev.and hev2).exists
  set DL := ∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P with hDLdef
  set DR := ∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P with hDRdef
  set c := (1 - ε) * Real.exp (-(q * (T / n))) with hcdef
  have hcge : (1 - ε) ^ 2 ≤ c := by
    rw [sq, hcdef]; exact mul_le_mul_of_nonneg_left hn2 (by linarith)
  have hcpos : 0 < c := lt_of_lt_of_le (by nlinarith) hcge
  have hDL : DL ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hcpos).ne'] at hn1
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hn1)
  refine ⟨hDL, ?_⟩
  have hD0 : 0 ≤ DL.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hDL, ← ENNReal.ofReal_mul hcpos.le] at hn1
  have hmax : c * DL.toReal ≤ max (affExp φ β a x + (φ + ε) * DR.toReal + 2 * ε * T +
      (|affExp φ β a 0| + K₀) * (Real.exp (-(q * T)) + (P (exceedSet Lv x π T C)).toReal)) 0 := by
    rcases (ENNReal.ofReal_le_ofReal_iff').1 hn1 with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right h
  have hEp : 0 ≤ Real.exp (-(q * T)) + (P (exceedSet Lv x π T C)).toReal := by positivity
  have hB : affExp φ β a x + (φ + ε) * DR.toReal + 2 * ε * T +
      (|affExp φ β a 0| + K₀) * (Real.exp (-(q * T)) + (P (exceedSet Lv x π T C)).toReal) ≤
      w x + ε + (φ + ε) * DR.toReal + 2 * ε * T +
        (|w 0| + φ + 1 + K₀) * (Real.exp (-(q * T)) + (P (exceedSet Lv x π T C)).toReal) := by
    have := mul_le_mul_of_nonneg_right (show |affExp φ β a 0| + K₀ ≤ |w 0| + φ + 1 + K₀ by linarith) hEp
    linarith
  calc (1 - ε) ^ 2 * DL.toReal ≤ c * DL.toReal := mul_le_mul_of_nonneg_right hcge hD0
    _ ≤ _ := hmax.trans (max_le_max hB le_rfl)

include hL hq hφ hcont hext hC2 hslope hdom hgen hx in
lemma top_limit : ∀ π : Policy Ω, IsAdmissible Lv q x π →
    (∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P) ≠ ⊤ →
      (∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P) ≠ ⊤ ∧
      (∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P).toReal ≤
        max (w x + φ * (∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P).toReal) 0 := by
  obtain ⟨K, hK, hinst⟩ := top_instance Lv hL hq hφ w hcont hext hC2 hslope hdom hgen x hx
  intro π hπ hDR
  have hDL := (hinst π hπ hDR (1/4) 1 (max x 1) (by norm_num) (by norm_num) one_pos le_rfl).1
  refine ⟨hDL, ?_⟩
  set D := (∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P).toReal with hDdef
  set DRr := (∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P).toReal with hDRrdef
  set M := max (w x + φ * DRr) 0 with hMdef
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDR0 : 0 ≤ DRr := ENNReal.toReal_nonneg
  by_contra hlt
  push Not at hlt
  set δ := D - M with hδ
  have hδpos : 0 < δ := by linarith
  -- choose T
  have hTlim : Tendsto (fun T : ℝ => K * Real.exp (-(q * T))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hq)).const_mul K
    simpa [Function.comp_def] using this
  obtain ⟨T, hT1, hTK⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hTlim.eventually (gt_mem_nhds (show (0:ℝ) < δ / 4 by linarith)))).exists
  -- choose ε
  set A := 2 * D + 1 + DRr + 2 * T with hA
  have hApos : 0 < A := by linarith
  set ε := min (1 / 4) (δ / (4 * A)) with hεdef
  have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεA : ε * A ≤ δ / 4 := by
    have : ε ≤ δ / (4 * A) := min_le_right _ _
    calc ε * A ≤ δ / (4 * A) * A := mul_le_mul_of_nonneg_right this hApos.le
      _ = δ / 4 := by field_simp
  -- choose C
  have hpT := (exceed_tendsto Lv hπ T).2
  have hCl : Tendsto (fun C : ℝ => K * (P (exceedSet Lv x π T C)).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun C : ℝ => (P (exceedSet Lv x π T C)).toReal) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hpT
      simpa [Function.comp_def] using this
    simpa using h1.const_mul K
  obtain ⟨C, hC1, hCK⟩ := ((eventually_ge_atTop (max x 1)).and
    (hCl.eventually (gt_mem_nhds (show (0:ℝ) < δ / 4 by linarith)))).exists
  have hmain := (hinst π hπ hDR ε T C hεpos (by linarith) (by linarith) hC1).2
  have hp0 : 0 ≤ (P (exceedSet Lv x π T C)).toReal := ENNReal.toReal_nonneg
  have he0 : 0 ≤ Real.exp (-(q * T)) := (Real.exp_pos _).le
  have hS0 : 0 ≤ ε * (1 + DRr + 2 * T) + K * Real.exp (-(q * T)) +
      K * (P (exceedSet Lv x π T C)).toReal := by positivity
  have hmax : max (w x + ε + (φ + ε) * DRr + 2 * ε * T +
      K * (Real.exp (-(q * T)) + (P (exceedSet Lv x π T C)).toReal)) 0 ≤
      M + (ε * (1 + DRr + 2 * T) + K * Real.exp (-(q * T)) +
        K * (P (exceedSet Lv x π T C)).toReal) := by
    apply max_le
    · have : w x + φ * DRr ≤ M := le_max_left _ _
      nlinarith
    · have : 0 ≤ M := le_max_right _ _
      linarith
  have hsq : D - 2 * ε * D ≤ (1 - ε) ^ 2 * D := by nlinarith [mul_nonneg (sq_nonneg ε) hD0]
  have := hsq.trans (hmain.trans hmax)
  nlinarith

include hL hq hφ hcont hext hC2 hslope hdom hgen hx in
lemma top_assembly_core (π : Policy Ω) (hπ : IsAdmissible Lv q x π) :
    policyValue P q φ π ≤ ((w x : ℝ) : EReal) := by
  unfold policyValue
  set DL := ∫⁻ ω, discountedIntegral q (fun t => π.L t ω) ∂P with hDLdef
  set DR := ∫⁻ ω, discountedIntegral q (fun t => π.R t ω) ∂P with hDRdef
  have hφ0 : (0 : EReal) < (φ : EReal) := by exact_mod_cast (by linarith : (0:ℝ) < φ)
  by_cases hDR : DR = ⊤
  · rw [hDR, EReal.coe_ennreal_top, EReal.mul_top_of_pos hφ0, EReal.sub_top]
    exact bot_le
  obtain ⟨hDL, hb⟩ := top_limit Lv hL hq hφ w hcont hext hC2 hslope hdom hgen x hx π hπ hDR
  have hD0 : 0 ≤ DL.toReal := ENNReal.toReal_nonneg
  have hDR0 : 0 ≤ DR.toReal := ENNReal.toReal_nonneg
  -- the bound is nonnegative: otherwise bump the policy
  have hnn : 0 ≤ w x + φ * DR.toReal := by
    by_contra hneg
    push Not at hneg
    set m := -(w x + φ * DR.toReal) / φ with hm
    have hmpos : 0 < m := div_pos (by linarith) (by linarith)
    set c := m * Real.exp q with hc
    have hc0 : 0 ≤ c := by positivity
    have hcm : c * Real.exp (-q) = m := by
      rw [hc, mul_assoc, ← Real.exp_add]; simp
    obtain ⟨hadm, hdL, hdR⟩ := top_bump_admissible Lv hπ hc0
    have hL'' : (∫⁻ ω, discountedIntegral q (fun t => (topBump π c).L t ω) ∂P) =
        DL + ENNReal.ofReal m := by
      simp_rw [hdL, hcm]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have hR'' : (∫⁻ ω, discountedIntegral q (fun t => (topBump π c).R t ω) ∂P) =
        DR + ENNReal.ofReal m := by
      simp_rw [hdR, hcm]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have hR''ne : (∫⁻ ω, discountedIntegral q (fun t => (topBump π c).R t ω) ∂P) ≠ ⊤ := by
      rw [hR'']; exact ENNReal.add_ne_top.2 ⟨hDR, ENNReal.ofReal_ne_top⟩
    have h2 := (top_limit Lv hL hq hφ w hcont hext hC2 hslope hdom hgen x hx (topBump π c) hadm
      hR''ne).2
    rw [hL'', hR'', ENNReal.toReal_add hDL ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hDR ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hmpos.le] at h2
    have hz : w x + φ * (DR.toReal + m) = 0 := by
      rw [hm]; field_simp; ring
    rw [hz, max_self] at h2
    linarith
  have hbound : DL.toReal ≤ w x + φ * DR.toReal := by
    have := hb; rwa [max_eq_left hnn] at this
  rw [← EReal.coe_ennreal_toReal hDL, ← EReal.coe_ennreal_toReal hDR]
  have : ((DL.toReal : ℝ) : EReal) - (φ : EReal) * ((DR.toReal : ℝ) : EReal) =
      ((DL.toReal - φ * DR.toReal : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.coe_mul]
  rw [this, EReal.coe_le_coe_iff]
  linarith

end Main

theorem top_assembly (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    (w : ℝ → ℝ) (hcont : Continuous w)
    (hext : ∀ x : ℝ, x ≤ 0 → w x = w 0 + φ * x)
    (hC2 : ContDiffOn ℝ 2 w (Set.Ioi 0))
    (hslope : ∀ x : ℝ, 0 < x → 1 ≤ deriv w x ∧ deriv w x ≤ φ)
    (hdom : ∀ x : ℝ, 0 < x →
      Integrable (fun y => w (x + y) - w x - (if |y| < 1 then deriv w x * y else 0))
        Lv.triplet.ν)
    (hgen : ∀ x : ℝ, 0 < x → generator Lv.triplet w x - q * w x ≤ 0)
    (x : ℝ) (hx : 0 ≤ x) (π : Policy Ω) (hπ : IsAdmissible Lv q x π) :
    policyValue P q φ π ≤ ((w x : ℝ) : EReal) :=
  top_assembly_core Lv hL hq hφ w hcont hext hC2 hslope hdom hgen x hx π hπ

end AvramDividend.BailOut.VF


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {𝓕 : MeasureTheory.Filtration NNReal mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    (w : ℝ → ℝ) (hcont : Continuous w)
    (hext : ∀ x : ℝ, x ≤ 0 → w x = w 0 + φ * x)
    (hC2 : ContDiffOn ℝ 2 w (Set.Ioi 0))
    (hslope : ∀ x : ℝ, 0 < x → 1 ≤ deriv w x ∧ deriv w x ≤ φ)
    (hdom : ∀ x : ℝ, 0 < x →
      MeasureTheory.Integrable (fun y => w (x + y) - w x - (if |y| < 1 then deriv w x * y else 0))
        Lv.triplet.ν)
    (hgen : ∀ x : ℝ, 0 < x → AvramDividend.BailOut.generator Lv.triplet w x - q * w x ≤ 0)
    (x : ℝ) (hx : 0 ≤ x) (π : AvramDividend.BailOut.Policy Ω)
    (hπ : AvramDividend.BailOut.IsAdmissible Lv q x π) :
    AvramDividend.BailOut.policyValue P q φ π ≤ ((w x : ℝ) : EReal) :=
  AvramDividend.BailOut.VF.top_assembly Lv hL hq hφ w hcont hext hC2 hslope hdom hgen x hx π hπ

