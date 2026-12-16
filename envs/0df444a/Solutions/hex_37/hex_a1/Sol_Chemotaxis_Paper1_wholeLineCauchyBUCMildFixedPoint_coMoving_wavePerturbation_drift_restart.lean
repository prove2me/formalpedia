-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_drift_restart
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:39:33.379121+00:00
-- url     : https://prove2.me/submissions/aa85b78a-fbf2-4fee-a63e-ed05e7f7db31

import Definitions.hex_a0.hex_3a.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityBoundedDriftRestart
import Definitions.hex_cc.hex_41.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingTrajectory
import Definitions.hex_e7.hex_0e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQProfile
import Definitions.hex_2e.hex_f5.Def_Chemotaxis_Paper1_WholeLineWeightedRegularitySlice
import Definitions.hex_aa.hex_9c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityUnweightedSecondBound
import Mathlib
import Theorems.hex_c0.hex_4a.Thm_Chemotaxis_Paper1_wholeLineDriftBackwardOrbit_hasDerivAt_of_bounded_joint

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact stationary balance for the moving generator. -/
theorem wholeLineTravelingWave_movingGenerator_balance
    (p : CMParams) {c x : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) :
    deriv (deriv U) x + c * deriv U x - U x +
      wholeLineTravelingWaveShiftedSource p U V x = 0 := by
  have hode := hTW.ode_U x
  have hiter : iteratedDeriv 2 U = deriv (deriv U) := by
    rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ]
    rw [show 1 = 0 + 1 by norm_num, iteratedDeriv_succ]
    rfl
  rw [hiter] at hode
  change deriv (deriv U) x + c * deriv U x -
      p.χ * deriv (fun y => (U y) ^ p.m * deriv V y) x +
      U x * (1 - (U x) ^ p.α) = 0 at hode
  unfold wholeLineTravelingWaveShiftedSource wholeLineTravelingWaveFlux
    wholeLineCauchyShiftedReaction wholeLineLogisticSource reactionFun
  linear_combination hode
/-- Positive-time integral realization of the pure-drift heat flow, with the
moving observation point translated onto the input. -/
theorem wholeLineDriftHeatOp_eq_translated_integral
    {d t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineDriftHeatOp d t f x =
      ∫ y : ℝ, heatKernel t (x - y) * f (y + d * t) := by
  have _ := ht
  rw [wholeLineDriftHeatOp,
    wholeLineCauchyMovingHeatOp_eq_heatOp_translated_input]
  unfold wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
  rw [← mul_assoc, ← Real.exp_add]
  simp
/-- A varying-datum contraction converges whenever its fixed-datum orbit
and the datum itself converge. -/
theorem metric_tendsto_varying_of_contraction
    {α X : Type*} [PseudoMetricSpace X] {l : Filter α}
    {op : α → X → X} {datum : α → X} {f target : X}
    (hdatum : Tendsto datum l (𝓝 f))
    (hfixed : Tendsto (fun z => op z f) l (𝓝 target))
    (hcontract : ∀ᶠ z in l,
      dist (op z (datum z)) (op z f) ≤ dist (datum z) f) :
    Tendsto (fun z => op z (datum z)) l (𝓝 target) := by
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  have hdatum_event :=
    (Metric.tendsto_nhds.mp hdatum) (epsilon / 2) (by linarith)
  have hfixed_event :=
    (Metric.tendsto_nhds.mp hfixed) (epsilon / 2) (by linarith)
  filter_upwards [hcontract, hdatum_event, hfixed_event] with z hc hd hfz
  calc
    dist (op z (datum z)) target ≤
        dist (op z (datum z)) (op z f) + dist (op z f) target :=
      dist_triangle _ _ _
    _ ≤ dist (datum z) f + dist (op z f) target :=
      add_le_add hc le_rfl
    _ < epsilon / 2 + epsilon / 2 := add_lt_add hd hfz
    _ = epsilon := by ring
/-- Joint strong continuity of the totalized modified heat flow at lag zero.
The datum may vary in the genuine BUC norm. -/
theorem wholeLineCauchyHeatBUCTotal_tendsto_zero_of_tendsto
    {α : Type*} {l : Filter α} {lag : α → ℝ}
    {datum : α → WholeLineBUC} {f : WholeLineBUC}
    (hlag : Tendsto lag l (𝓝 0))
    (hlag_nonneg : ∀ᶠ z in l, 0 ≤ lag z)
    (hdatum : Tendsto datum l (𝓝 f)) :
    Tendsto
      (fun z => wholeLineCauchyHeatBUCTotal (lag z) (datum z))
      l (𝓝 f) := by
  have hfixed : Tendsto
      (fun z => wholeLineCauchyHeatBUCTotal (lag z) f) l (𝓝 f) :=
    by
      have hsimpa := (wholeLineCauchyHeatBUCTotal_continuousAt_zero f).tendsto.comp hlag;
      simp only [wholeLineCauchyHeatBUCTotal_zero] at hsimpa ⊢; exact hsimpa
  apply metric_tendsto_varying_of_contraction hdatum hfixed
  filter_upwards [hlag_nonneg] with z hz
  exact wholeLineCauchyHeatBUCTotal_dist_le_of_nonneg hz _ _
/-- Joint strong continuity of the totalized modified heat flow at a
strictly positive lag. -/
theorem wholeLineCauchyHeatBUCTotal_tendsto_positive_of_tendsto
    {α : Type*} {l : Filter α} {lag : α → ℝ} {t : ℝ}
    {datum : α → WholeLineBUC} {f : WholeLineBUC}
    (ht : 0 < t) (hlag : Tendsto lag l (𝓝 t))
    (hlag_nonneg : ∀ᶠ z in l, 0 ≤ lag z)
    (hdatum : Tendsto datum l (𝓝 f)) :
    Tendsto
      (fun z => wholeLineCauchyHeatBUCTotal (lag z) (datum z)) l
      (𝓝 (wholeLineCauchyHeatBUCTotal t f)) := by
  have hfixed : Tendsto
      (fun z => wholeLineCauchyHeatBUCTotal (lag z) f) l
      (𝓝 (wholeLineCauchyHeatBUCTotal t f)) :=
    by
      exact (wholeLineCauchyHeatBUCTotal_continuousAt_of_pos ht f).tendsto.comp hlag
  apply metric_tendsto_varying_of_contraction hdatum hfixed
  filter_upwards [hlag_nonneg] with z hz
  exact wholeLineCauchyHeatBUCTotal_dist_le_of_nonneg hz _ _
theorem wholeLineDriftHeatBUCTotalVal_of_pos
    {d t : ℝ} (ht : 0 < t) (f : WholeLineBUC) (x : ℝ) :
    wholeLineDriftHeatBUCTotalVal d t f x =
      wholeLineDriftHeatOp d t f.1 x := by
  simp [wholeLineDriftHeatBUCTotalVal, wholeLineDriftHeatOp,
    wholeLineCauchyMovingHeatOp, wholeLineCauchyHeatBUCTotal, ht,
    wholeLineCauchyHeatBUC_apply]
/-- Joint endpoint continuity of the undamped drift heat flow at lag zero. -/
theorem wholeLineDriftHeatBUCTotalVal_tendsto_zero_of_tendsto
    {α : Type*} {l : Filter α} {lag : α → ℝ}
    {datum : α → WholeLineBUC} {f : WholeLineBUC}
    (d x : ℝ) (hlag : Tendsto lag l (𝓝 0))
    (hlag_nonneg : ∀ᶠ z in l, 0 ≤ lag z)
    (hdatum : Tendsto datum l (𝓝 f)) :
    Tendsto
      (fun z => wholeLineDriftHeatBUCTotalVal d (lag z) (datum z) x)
      l (𝓝 (f.1 x)) := by
  have hheat := wholeLineCauchyHeatBUCTotal_tendsto_zero_of_tendsto
    hlag hlag_nonneg hdatum
  have hx : Tendsto (fun z => x + d * lag z) l (𝓝 x) := by
    convert tendsto_const_nhds.add (tendsto_const_nhds.mul hlag) using 1;
      ring_nf
  have heval : Continuous (fun q : WholeLineBUC × ℝ => q.1.1 q.2) := by
    fun_prop
  have heval_lim := (heval.tendsto (f, x)).comp (hheat.prodMk_nhds hx)
  have hexp : Tendsto (fun z => Real.exp (lag z)) l (𝓝 1) := by
    have hsimpa := (Real.continuous_exp.tendsto 0).comp hlag; simp only [Real.exp_zero] at hsimpa ⊢;
    exact hsimpa
  simpa [wholeLineDriftHeatBUCTotalVal] using hexp.mul heval_lim
/-- Joint endpoint continuity of the undamped drift heat flow at a strictly
positive lag. -/
theorem wholeLineDriftHeatBUCTotalVal_tendsto_positive_of_tendsto
    {α : Type*} {l : Filter α} {lag : α → ℝ} {t : ℝ}
    {datum : α → WholeLineBUC} {f : WholeLineBUC}
    (d x : ℝ) (ht : 0 < t) (hlag : Tendsto lag l (𝓝 t))
    (hlag_nonneg : ∀ᶠ z in l, 0 ≤ lag z)
    (hdatum : Tendsto datum l (𝓝 f)) :
    Tendsto
      (fun z => wholeLineDriftHeatBUCTotalVal d (lag z) (datum z) x)
      l (𝓝 (wholeLineDriftHeatBUCTotalVal d t f x)) := by
  have hheat := wholeLineCauchyHeatBUCTotal_tendsto_positive_of_tendsto
    ht hlag hlag_nonneg hdatum
  have hx : Tendsto (fun z => x + d * lag z) l (𝓝 (x + d * t)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hlag)
  have heval : Continuous (fun q : WholeLineBUC × ℝ => q.1.1 q.2) := by
    fun_prop
  have heval_lim :=
    (heval.tendsto (wholeLineCauchyHeatBUCTotal t f, x + d * t)).comp
      (hheat.prodMk_nhds hx)
  have hexp : Tendsto (fun z => Real.exp (lag z)) l (𝓝 (Real.exp t)) :=
    (Real.continuous_exp.tendsto t).comp hlag
  simpa [wholeLineDriftHeatBUCTotalVal] using hexp.mul heval_lim
/-- Exact restart identity for the undamped drift heat flow on a positive
time window.  The endpoint hypotheses live in the genuine BUC norm; the
interior hypotheses are the concrete classical bounds used by the backward
orbit generator theorem. -/
theorem wholeLineDrift_restart_identity_of_bounded_joint
    {a b d x CW CWt CWx CWxx : ℝ}
    {W : ℝ → WholeLineBUC} {Wt Wx Wxx : ℝ → ℝ → ℝ}
    (hab : a < b)
    (hW_left : Tendsto W (𝓝[>] a) (𝓝 (W a)))
    (hW_right : Tendsto W (𝓝[<] b) (𝓝 (W b)))
    (hCW : 0 ≤ CW) (hCWt : 0 ≤ CWt) (hCWx : 0 ≤ CWx)
    (hW : ∀ r ∈ Set.Ioo a b, ∀ y, |(W r).1 y| ≤ CW)
    (hWt : ∀ r ∈ Set.Ioo a b, ∀ y, |Wt r y| ≤ CWt)
    (hWx : ∀ r ∈ Set.Ioo a b, ∀ y, |Wx r y| ≤ CWx)
    (hWxx : ∀ r ∈ Set.Ioo a b, ∀ y, |Wxx r y| ≤ CWxx)
    (hWt_cont : ∀ r ∈ Set.Ioo a b, Continuous (Wt r))
    (hWx_cont : ∀ r ∈ Set.Ioo a b, Continuous (Wx r))
    (hWxx_cont : ∀ r ∈ Set.Ioo a b, Continuous (Wxx r))
    (hspace1 : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasDerivAt (W r).1 (Wx r y) y)
    (hspace2 : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasDerivAt (Wx r) (Wxx r y) y)
    (hjoint : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasFDerivAt
        (fun q : ℝ × ℝ => (W q.1).1 q.2)
        (Wt r y • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Wx r y • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (r, y))
    (hint : IntervalIntegrable
      (fun s => wholeLineDriftHeatOp d (b - s)
        (fun y => Wt s y - Wxx s y - d * Wx s y) x)
      volume a b) :
    (W b).1 x = wholeLineDriftHeatOp d (b - a) (W a).1 x +
      ∫ s in a..b, wholeLineDriftHeatOp d (b - s)
        (fun y => Wt s y - Wxx s y - d * Wx s y) x := by
  let path : ℝ → ℝ := fun r =>
    wholeLineDriftHeatOp d (b - r) (W r).1 x
  let totalPath : ℝ → ℝ := fun r =>
    wholeLineDriftHeatBUCTotalVal d (b - r) (W r) x
  let sourcePath : ℝ → ℝ := fun r =>
    wholeLineDriftHeatOp d (b - r)
      (fun y => Wt r y - Wxx r y - d * Wx r y) x
  have hderiv : ∀ r ∈ Set.Ioo a b,
      HasDerivAt path (sourcePath r) r := by
    intro r hr
    exact wholeLineDriftBackwardOrbit_hasDerivAt_of_bounded_joint
      hr.1 hr.2 hCW hCWt hCWx hW hWt hWx hWxx
      (fun q hq => (W q).1.continuous) hWt_cont hWx_cont hWxx_cont
      hspace1 hspace2 hjoint
  have hlag_left : Tendsto (fun r : ℝ => b - r) (𝓝[>] a)
      (𝓝 (b - a)) := by
    exact (continuousAt_const.sub continuousAt_id).continuousWithinAt
  have hlag_left_nonneg : ∀ᶠ r in 𝓝[>] a, 0 ≤ b - r := by
    have hltb : ∀ᶠ r in 𝓝[>] a, r < b := by
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Iio_mem_nhds hab)
    filter_upwards [hltb] with r hr
    exact sub_nonneg.mpr hr.le
  have htotal_left : Tendsto totalPath (𝓝[>] a)
      (𝓝 (wholeLineDriftHeatBUCTotalVal d (b - a) (W a) x)) := by
    exact wholeLineDriftHeatBUCTotalVal_tendsto_positive_of_tendsto
      d x (sub_pos.mpr hab) hlag_left hlag_left_nonneg hW_left
  have hpath_total_left : path =ᶠ[𝓝[>] a] totalPath := by
    have hltb : ∀ᶠ r in 𝓝[>] a, r < b := by
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Iio_mem_nhds hab)
    filter_upwards [hltb] with r hr
    exact (wholeLineDriftHeatBUCTotalVal_of_pos
      (sub_pos.mpr hr) (W r) x).symm
  have hpath_left : Tendsto path (𝓝[>] a)
      (𝓝 (wholeLineDriftHeatOp d (b - a) (W a).1 x)) := by
    rw [wholeLineDriftHeatBUCTotalVal_of_pos (sub_pos.mpr hab)] at htotal_left
    exact htotal_left.congr' hpath_total_left.symm
  have hlag_right : Tendsto (fun r : ℝ => b - r) (𝓝[<] b)
      (𝓝 0) := by
    simpa only [sub_self] using
      (show Tendsto (fun r : ℝ => b - r) (𝓝[<] b) (𝓝 (b - b)) from
        (continuousAt_const.sub continuousAt_id).continuousWithinAt)
  have hlag_right_nonneg : ∀ᶠ r in 𝓝[<] b, 0 ≤ b - r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub_nonneg.mpr hr.le
  have htotal_right : Tendsto totalPath (𝓝[<] b) (𝓝 ((W b).1 x)) := by
    exact wholeLineDriftHeatBUCTotalVal_tendsto_zero_of_tendsto
      d x hlag_right hlag_right_nonneg hW_right
  have hpath_total_right : path =ᶠ[𝓝[<] b] totalPath := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (wholeLineDriftHeatBUCTotalVal_of_pos
      (sub_pos.mpr hr) (W r) x).symm
  have hpath_right : Tendsto path (𝓝[<] b) (𝓝 ((W b).1 x)) :=
    htotal_right.congr' hpath_total_right.symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    hab hderiv hint hpath_left hpath_right
  dsimp [path, sourcePath] at hftc
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Interval Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The undamped drift heat operator preserves a pointwise uniform bound.
The zero-lag value of the integral realization is zero; at positive lag this
is the ordinary heat-semigroup contraction applied to a translated input. -/
theorem wholeLineDriftHeatOp_abs_le_of_bounded
    {d t M : ℝ} {f : ℝ → ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ M) (hf_cont : Continuous f) (x : ℝ) :
    |wholeLineDriftHeatOp d t f x| ≤ M := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa [wholeLineDriftHeatOp, wholeLineCauchyMovingHeatOp,
      wholeLineCauchyHeatOp, modifiedSemigroup, heatSemigroup, heatKernel]
      using hM
  · rw [wholeLineDriftHeatOp_eq_translated_integral ht]
    change |heatSemigroup t (fun y : ℝ => f (y + d * t)) x| ≤ M
    exact heatSemigroup_abs_bound
      (fun y => hf (y + d * t)) ht hM
      ((hf_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable) x
/-- The time integrability premise of the bounded-joint drift restart is
automatic.  On the open window the source path is the derivative of the
backward orbit, hence measurable.  Its uniform bound follows from the heat
contraction; the two endpoints are discarded as a null set. -/
theorem wholeLineDrift_sourcePath_intervalIntegrable_of_bounded_joint
    {a b d x CW CWt CWx CWxx : ℝ}
    {W : ℝ → WholeLineBUC} {Wt Wx Wxx : ℝ → ℝ → ℝ}
    (hab : a < b)
    (hCW : 0 ≤ CW) (hCWt : 0 ≤ CWt) (hCWx : 0 ≤ CWx)
    (hCWxx : 0 ≤ CWxx)
    (hW : ∀ r ∈ Set.Ioo a b, ∀ y, |(W r).1 y| ≤ CW)
    (hWt : ∀ r ∈ Set.Ioo a b, ∀ y, |Wt r y| ≤ CWt)
    (hWx : ∀ r ∈ Set.Ioo a b, ∀ y, |Wx r y| ≤ CWx)
    (hWxx : ∀ r ∈ Set.Ioo a b, ∀ y, |Wxx r y| ≤ CWxx)
    (hWt_cont : ∀ r ∈ Set.Ioo a b, Continuous (Wt r))
    (hWx_cont : ∀ r ∈ Set.Ioo a b, Continuous (Wx r))
    (hWxx_cont : ∀ r ∈ Set.Ioo a b, Continuous (Wxx r))
    (hspace1 : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasDerivAt (W r).1 (Wx r y) y)
    (hspace2 : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasDerivAt (Wx r) (Wxx r y) y)
    (hjoint : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasFDerivAt
        (fun q : ℝ × ℝ => (W q.1).1 q.2)
        (Wt r y • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Wx r y • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (r, y)) :
    IntervalIntegrable
      (fun s => wholeLineDriftHeatOp d (b - s)
        (fun y => Wt s y - Wxx s y - d * Wx s y) x)
      volume a b := by
  let path : ℝ → ℝ := fun r =>
    wholeLineDriftHeatOp d (b - r) (W r).1 x
  let sourcePath : ℝ → ℝ := fun r =>
    wholeLineDriftHeatOp d (b - r)
      (fun y => Wt r y - Wxx r y - d * Wx r y) x
  let g : ℝ → ℝ := Set.Ioo a b |>.indicator (deriv path)
  let C : ℝ := CWt + CWxx + |d| * CWx
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (add_nonneg hCWt hCWxx)
      (mul_nonneg (abs_nonneg d) hCWx)
  have hderiv : ∀ r ∈ Set.Ioo a b,
      HasDerivAt path (sourcePath r) r := by
    intro r hr
    exact wholeLineDriftBackwardOrbit_hasDerivAt_of_bounded_joint
      hr.1 hr.2 hCW hCWt hCWx hW hWt hWx hWxx
      (fun q _ => (W q).1.continuous) hWt_cont hWx_cont hWxx_cont
      hspace1 hspace2 hjoint
  have hg_meas : AEStronglyMeasurable g volume := by
    exact (measurable_deriv path).aestronglyMeasurable.indicator measurableSet_Ioo
  have hg_bound : ∀ r ∈ Set.Icc a b, ‖g r‖ ≤ C := by
    intro r hr
    by_cases hri : r ∈ Set.Ioo a b
    · have hgr : g r = deriv path r := by simp [g, hri]
      rw [hgr]
      rw [(hderiv r hri).deriv]
      rw [Real.norm_eq_abs]
      apply wholeLineDriftHeatOp_abs_le_of_bounded
      · exact sub_nonneg.mpr hri.2.le
      · exact hC
      · intro y
        calc
          |Wt r y - Wxx r y - d * Wx r y| ≤
              |Wt r y - Wxx r y| + |d * Wx r y| := abs_sub _ _
          _ ≤ (|Wt r y| + |Wxx r y|) + |d * Wx r y| :=
            add_le_add (abs_sub _ _) le_rfl
          _ ≤ CWt + CWxx + |d| * CWx := by
            rw [abs_mul]
            exact add_le_add
              (add_le_add (hWt r hri y) (hWxx r hri y))
              (mul_le_mul_of_nonneg_left (hWx r hri y) (abs_nonneg d))
          _ = C := rfl
      · exact ((hWt_cont r hri).sub (hWxx_cont r hri)).sub
          (continuous_const.mul (hWx_cont r hri))
    · simp [g, hri, hC]
  have hg_int : IntervalIntegrable g volume a b :=
    intervalIntegrable_of_aestronglyMeasurable_of_norm_le
      hab.le hg_meas hg_bound
  have hsource_g : sourcePath =ᵐ[volume.restrict (Set.uIoc a b)] g := by
    rw [Set.uIoc_of_le hab.le]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards
      [(MeasureTheory.Ioo_ae_eq_Ioc
        (a := a) (b := b) (μ := volume)).symm] with r hr hrIoc
    have hri : r ∈ Set.Ioo a b := hr.mp hrIoc
    have hgr : g r = deriv path r := by simp [g, hri]
    rw [hgr]
    exact (hderiv r hri).deriv.symm
  exact hg_int.congr_ae hsource_g.symm
/-- Bounded-joint drift restart with no separately carried time-integrability
premise. -/
theorem wholeLineDrift_restart_identity_of_bounded_joint_auto
    {a b d x CW CWt CWx CWxx : ℝ}
    {W : ℝ → WholeLineBUC} {Wt Wx Wxx : ℝ → ℝ → ℝ}
    (hab : a < b)
    (hW_left : Tendsto W (𝓝[>] a) (𝓝 (W a)))
    (hW_right : Tendsto W (𝓝[<] b) (𝓝 (W b)))
    (hCW : 0 ≤ CW) (hCWt : 0 ≤ CWt) (hCWx : 0 ≤ CWx)
    (hCWxx : 0 ≤ CWxx)
    (hW : ∀ r ∈ Set.Ioo a b, ∀ y, |(W r).1 y| ≤ CW)
    (hWt : ∀ r ∈ Set.Ioo a b, ∀ y, |Wt r y| ≤ CWt)
    (hWx : ∀ r ∈ Set.Ioo a b, ∀ y, |Wx r y| ≤ CWx)
    (hWxx : ∀ r ∈ Set.Ioo a b, ∀ y, |Wxx r y| ≤ CWxx)
    (hWt_cont : ∀ r ∈ Set.Ioo a b, Continuous (Wt r))
    (hWx_cont : ∀ r ∈ Set.Ioo a b, Continuous (Wx r))
    (hWxx_cont : ∀ r ∈ Set.Ioo a b, Continuous (Wxx r))
    (hspace1 : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasDerivAt (W r).1 (Wx r y) y)
    (hspace2 : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasDerivAt (Wx r) (Wxx r y) y)
    (hjoint : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasFDerivAt
        (fun q : ℝ × ℝ => (W q.1).1 q.2)
        (Wt r y • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Wx r y • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (r, y)) :
    (W b).1 x = wholeLineDriftHeatOp d (b - a) (W a).1 x +
      ∫ s in a..b, wholeLineDriftHeatOp d (b - s)
        (fun y => Wt s y - Wxx s y - d * Wx s y) x := by
  apply wholeLineDrift_restart_identity_of_bounded_joint
    hab hW_left hW_right hCW hCWt hCWx hW hWt hWx hWxx
      hWt_cont hWx_cont hWxx_cont hspace1 hspace2 hjoint
  exact wholeLineDrift_sourcePath_intervalIntegrable_of_bounded_joint
    hab hCW hCWt hCWx hCWxx hW hWt hWx hWxx hWt_cont hWx_cont hWxx_cont
      hspace1 hspace2 hjoint
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineCauchyReactionSourceTrajectory_eq_physical_of_strip
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M)
    (s : ℝ) :
    (wholeLineCauchyReactionSourceTrajectory p hM hT U s).1 =
      wholeLineCauchyShiftedReaction p
        (wholeLineBUCTrajectoryExtend hT U s).1 := by
  change wholeLineCauchyTruncatedReaction p M
      (wholeLineBUCTrajectoryExtend hT U s).1 = _
  apply wholeLineCauchyTruncatedReaction_eq_of_mem_Icc p hM
  intro x
  exact hstrip (Set.projIcc 0 T hT s) x
theorem wholeLineCauchyCoMovingReactionSource_eq_physical_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingReactionSource p c hM hT U s =
      fun x => wholeLineCauchyShiftedReaction p
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s) := by
  funext x
  unfold wholeLineCauchyCoMovingReactionSource
  rw [wholeLineCauchyReactionSourceTrajectory_eq_physical_of_strip
    p hM hT U hstrip s]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineBUCPointwiseSub_dist_le
    (u₂ u₁ v₂ v₁ : WholeLineBUC) :
    dist (wholeLineBUCPointwiseSub u₂ u₁)
        (wholeLineBUCPointwiseSub v₂ v₁) ≤
      dist u₂ v₂ + dist u₁ v₁ := by
  change dist (wholeLineBUCPointwiseSub u₂ u₁).1
      (wholeLineBUCPointwiseSub v₂ v₁).1 ≤ _
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  rw [Real.dist_eq]
  change |(u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x)| ≤ _
  calc
    |(u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x)| ≤
        |u₂.1 x - v₂.1 x| + |u₁.1 x - v₁.1 x| := by
      rw [show (u₂.1 x - u₁.1 x) - (v₂.1 x - v₁.1 x) =
        (u₂.1 x - v₂.1 x) - (u₁.1 x - v₁.1 x) by ring]
      exact abs_sub _ _
    _ ≤ dist u₂ v₂ + dist u₁ v₁ := by
      apply add_le_add
      · change dist (u₂.1 x) (v₂.1 x) ≤ dist u₂.1 v₂.1
        exact BoundedContinuousFunction.dist_coe_le_dist x
      · change dist (u₁.1 x) (v₁.1 x) ≤ dist u₁.1 v₁.1
        exact BoundedContinuousFunction.dist_coe_le_dist x
theorem wholeLineBUCPointwiseSub_continuousOn
    {f g : ℝ → WholeLineBUC} {S : Set ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun s => wholeLineBUCPointwiseSub (f s) (g s)) S := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  obtain ⟨δf, hδf, hfmod⟩ := (Metric.continuousWithinAt_iff.mp (hf s hs))
    (eps / 2) (by linarith)
  obtain ⟨δg, hδg, hgmod⟩ := (Metric.continuousWithinAt_iff.mp (hg s hs))
    (eps / 2) (by linarith)
  refine ⟨min δf δg, lt_min hδf hδg, ?_⟩
  intro y hyS hys
  have hfy := hfmod hyS (lt_of_lt_of_le hys (min_le_left _ _))
  have hgy := hgmod hyS (lt_of_lt_of_le hys (min_le_right _ _))
  exact lt_of_le_of_lt
    (wholeLineBUCPointwiseSub_dist_le (f y) (g y) (f s) (g s))
    (by linarith)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Translation covariance of the shifted logistic reaction. -/
theorem wholeLineCauchyShiftedReaction_comp_add_const
    (p : CMParams) (u : ℝ → ℝ) (a y : ℝ) :
    wholeLineCauchyShiftedReaction p (fun x => u (x + a)) y =
      wholeLineCauchyShiftedReaction p u (y + a) := by
  rfl
/-- On the physical strip, the canonical co-moving reaction source is
exactly the shifted reaction of the co-moving population slice. -/
theorem wholeLineCauchyCoMovingReactionSource_eq_genuineReaction_of_strip
    (p : CMParams) (c : ℝ) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (U : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (U z).1 x ∈ Set.Icc (0 : ℝ) M) (s : ℝ) :
    wholeLineCauchyCoMovingReactionSource p c hM hT U s =
      wholeLineCauchyShiftedReaction p (fun x =>
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)) := by
  rw [wholeLineCauchyCoMovingReactionSource_eq_physical_of_strip
    p c hM hT U hstrip s]
  funext x
  symm
  exact wholeLineCauchyShiftedReaction_comp_add_const p
    (wholeLineBUCTrajectoryExtend hT U s).1 (c * s) x
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped Interval
open Chemotaxis

theorem solution
    (p : CMParams) {M T a b theta zeta c D E : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw))) (x : ℝ) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let Ext := wholeLineBUCTrajectoryExtend hT Traj
    (Ext b).1 (x + c * b) - Uw x =
      wholeLineDriftHeatOp c (b - a)
        (fun y => (Ext a).1 (y + c * a) - Uw y) x +
      ∫ s in a..b, wholeLineDriftHeatOp c (b - s)
        (canonicalGeneratorForcingRaw p c hM hT
          Traj Uw Vw s) x := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let Ext : ℝ → WholeLineBUC := wholeLineBUCTrajectoryExtend hT Traj
  let Ec : ℝ → WholeLineBUC := fun r =>
    wholeLineBUCTranslate (c * r) (Ext r)
  have hMChi : 0 ≤ MChi p :=
    (hbound.pos 0).le.trans (hbound.le_MChi 0)
  have hUwBound : ∀ y, |Uw y| ≤ MChi p := by
    intro y
    rw [abs_of_pos (hbound.pos y)]
    exact hbound.le_MChi y
  let UwBUC : WholeLineBUC := wholeLineBUCOfUniformBound Uw
    (travelingWave_U_uniformContinuous hTW hreg.U_cont) (MChi p) hUwBound
  let W : ℝ → WholeLineBUC := fun r =>
    wholeLineBUCPointwiseSub (Ec r) UwBUC
  let e : ℝ → ℝ → ℝ := fun r y => (Ext r).1 y
  let Wt : ℝ → ℝ → ℝ := fun r y =>
    coMovingMaterialTime c e r y
  let Wx : ℝ → ℝ → ℝ := fun r y =>
    deriv (e r) (y + c * r) - deriv Uw y
  let Wxx : ℝ → ℝ → ℝ := fun r y =>
    deriv (deriv (e r)) (y + c * r) - deriv (deriv Uw) y
  let Flux : ℝ → WholeLineBUC :=
    wholeLineCauchyFluxSourceTrajectory p hM hT Traj
  let React : ℝ → WholeLineBUC :=
    wholeLineCauchyReactionSourceTrajectory p hM hT Traj
  have hstripHalf : ∀ s ∈ Set.Icc (a / 2) b, ∀ y,
      (Ext s).1 y ∈ Set.Icc (0 : ℝ) M := by
    intro s hs y
    have hs0 : 0 ≤ s := (half_pos ha).le.trans hs.1
    have hsT : s ≤ T := hs.2.trans hbT.le
    let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0, hsT⟩
    rw [show Ext s = Traj zs by
      exact wholeLineBUCTrajectoryExtend_eq hT Traj zs.2]
    exact hstrip zs y
  have hstripWindow : ∀ s ∈ Set.Icc a b, ∀ y,
      (Ext s).1 y ∈ Set.Icc (0 : ℝ) M := by
    intro s hs y
    exact hstripHalf s
      ⟨(div_le_self ha.le (by norm_num)).trans hs.1, hs.2⟩ y
  rcases wholeLineCauchyBUCMildFixedPoint_spatial_deriv_bounded_positive_window
      p hM hT ha hab.le hbT.le u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripWindow) with
    ⟨Bx, hBx, hxBound⟩
  rcases wholeLineCauchyBUCMildFixedPoint_spatial_second_bounded_positive_window
      p hM hT ha hab.le hbT.le u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripHalf) with
    ⟨Bxx, hBxx, hxxBound⟩
  rcases wholeLineCauchyBUCMildFixedPoint_time_deriv_bounded_positive_window
      p hM hT ha hab.le hbT u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel hstrip with
    ⟨Bt, hBt, htBound⟩
  rcases wholeLineCauchyFluxSourceTrajectory_deriv_holder_positive_window
      p hM hT ha hab.le hbT.le u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripWindow) with
    ⟨rho, HF, hrho, _hrho1, hHF, hfluxHolder⟩
  have hExtcont : Continuous Ext := by
    simpa [Ext] using wholeLineBUCTrajectoryExtend_continuous hT Traj
  have hEccont : Continuous Ec := by
    exact wholeLineBUCTranslate_joint_continuous.comp
      ((continuous_const.mul continuous_id).prodMk hExtcont)
  have hWcont : Continuous W := by
    rw [← continuousOn_univ]
    exact wholeLineBUCPointwiseSub_continuousOn
      hEccont.continuousOn continuous_const.continuousOn
  have hWleft : Tendsto W (nhdsWithin a (Set.Ioi a)) (nhds (W a)) :=
    hWcont.continuousAt.mono_left nhdsWithin_le_nhds
  have hWright : Tendsto W (nhdsWithin b (Set.Iio b)) (nhds (W b)) :=
    hWcont.continuousAt.mono_left nhdsWithin_le_nhds
  have hvalue : ∀ r ∈ Set.Ioo a b, ∀ y,
      |(W r).1 y| ≤ M + MChi p := by
    intro r hr y
    have hdyn := hstripWindow r ⟨hr.1.le, hr.2.le⟩ (y + c * r)
    change |(Ext r).1 (y + c * r) - Uw y| ≤ M + MChi p
    exact (abs_sub _ _).trans
      (add_le_add (by simpa [abs_of_nonneg hdyn.1] using hdyn.2) (hUwBound y))
  have htbound : ∀ r ∈ Set.Ioo a b, ∀ y,
      |Wt r y| ≤ Bt + |c| * Bx := by
    intro r hr y
    have ht := htBound r ⟨hr.1.le, hr.2.le⟩ (y + c * r)
    have hx := hxBound r ⟨hr.1.le, hr.2.le⟩ (y + c * r)
    unfold Wt coMovingMaterialTime coMovingPath
    rw [deriv_comp_add_const]
    calc
      |deriv (fun s => e s (y + c * r)) r +
          c * deriv (e r) (y + c * r)| ≤
          |deriv (fun s => e s (y + c * r)) r| +
            |c| * |deriv (e r) (y + c * r)| := by
              simpa only [abs_mul] using
                abs_add_le
                  (deriv (fun s => e s (y + c * r)) r)
                  (c * deriv (e r) (y + c * r))
      _ ≤ Bt + |c| * Bx := by
        exact add_le_add (by simpa [e, Ext, Traj] using ht)
          (mul_le_mul_of_nonneg_left
            (by simpa [e, Ext, Traj] using hx) (abs_nonneg c))
  have hxbound : ∀ r ∈ Set.Ioo a b, ∀ y,
      |Wx r y| ≤ Bx + D := by
    intro r hr y
    exact (abs_sub _ _).trans (add_le_add
      (by simpa [Wx, e, Ext, Traj] using
        hxBound r ⟨hr.1.le, hr.2.le⟩ (y + c * r)) (hUd y))
  have hxxbound : ∀ r ∈ Set.Ioo a b, ∀ y,
      |Wxx r y| ≤ Bxx + E := by
    intro r hr y
    exact (abs_sub _ _).trans (add_le_add
      (by simpa [Wxx, e, Ext, Traj] using
        hxxBound r ⟨hr.1.le, hr.2.le⟩ (y + c * r)) (hUdd y))
  have hspace1 : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasDerivAt (W r).1 (Wx r y) y := by
    intro r hr y
    let zr : Set.Icc (0 : ℝ) T :=
      ⟨r, (ha.trans hr.1).le, (hr.2.trans hbT).le⟩
    have hext : Ext r = Traj zr :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zr.2
    have hs := wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
      p hM hT u₀ hsmall zr (ha.trans hr.1) (y + c * r)
    have hs' : HasDerivAt (e r)
        (deriv (e r) (y + c * r)) (y + c * r) := by
      simpa [e, Ext, Traj, hext] using
        hs.differentiableAt.hasDerivAt
    have hshift : HasDerivAt (fun z : ℝ => e r (z + c * r))
        (deriv (e r) (y + c * r)) y := by
      simpa [Function.comp_def] using
        hs'.comp y ((hasDerivAt_id y).add_const (c * r))
    have hwave := (hreg.U_diff y).hasDerivAt
    change HasDerivAt (fun z => e r (z + c * r) - Uw z)
      (deriv (e r) (y + c * r) - deriv Uw y) y
    exact hshift.sub hwave
  have hspace2 : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasDerivAt (Wx r) (Wxx r y) y := by
    intro r hr y
    let zr : Set.Icc (0 : ℝ) T :=
      ⟨r, (ha.trans hr.1).le, (hr.2.trans hbT).le⟩
    have hext : Ext r = Traj zr :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zr.2
    have hstripR : ∀ s ∈ Set.Icc (r / 2) r, ∀ q,
        (Ext s).1 q ∈ Set.Icc (0 : ℝ) M := by
      intro s hs q
      have hs0 : 0 ≤ s := (half_pos (ha.trans hr.1)).le.trans hs.1
      have hsT : s ≤ T := hs.2.trans (hr.2.trans hbT).le
      let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0, hsT⟩
      rw [show Ext s = Traj zs by
        exact wholeLineBUCTrajectoryExtend_eq hT Traj zs.2]
      exact hstrip zs q
    have hs :=
      wholeLineCauchyBUCMildFixedPoint_spatial_second_hasDerivAt_positive
        p hM hT u₀ hsmall zr (ha.trans hr.1) htheta0 htheta1
          hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripR)
          (y + c * r)
    have hs' : HasDerivAt (deriv (e r))
        (deriv (deriv (e r)) (y + c * r)) (y + c * r) := by
      simpa [e, Ext, Traj, hext] using
        hs.differentiableAt.hasDerivAt
    have hshift : HasDerivAt
        (fun z : ℝ => deriv (e r) (z + c * r))
        (deriv (deriv (e r)) (y + c * r)) y := by
      simpa [Function.comp_def] using
        hs'.comp y ((hasDerivAt_id y).add_const (c * r))
    have hwave := (hreg.deriv_U_diff y).hasDerivAt
    change HasDerivAt
      (fun z => deriv (e r) (z + c * r) - deriv Uw z)
      (deriv (deriv (e r)) (y + c * r) - deriv (deriv Uw) y) y
    exact hshift.sub hwave
  have hxcont : ∀ r ∈ Set.Ioo a b, Continuous (Wx r) := by
    intro r hr
    rw [continuous_iff_continuousAt]
    intro y
    exact (hspace2 r hr y).continuousAt
  have hxxcont : ∀ r ∈ Set.Ioo a b, Continuous (Wxx r) := by
    intro r hr
    let zr : Set.Icc (0 : ℝ) T :=
      ⟨r, (ha.trans hr.1).le, (hr.2.trans hbT).le⟩
    have hext : Ext r = Traj zr :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zr.2
    have hstripR : ∀ s ∈ Set.Icc (r / 2) r, ∀ q,
        (Ext s).1 q ∈ Set.Icc (0 : ℝ) M := by
      intro s hs q
      have hs0 : 0 ≤ s := (half_pos (ha.trans hr.1)).le.trans hs.1
      have hsT : s ≤ T := hs.2.trans (hr.2.trans hbT).le
      let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0, hsT⟩
      rw [show Ext s = Traj zs by
        exact wholeLineBUCTrajectoryExtend_eq hT Traj zs.2]
      exact hstrip zs q
    have hc := wholeLineCauchyBUCMildFixedPoint_spatial_second_continuous_positive
      p hM hT u₀ hsmall zr (ha.trans hr.1) htheta0 htheta1
        hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripR)
    have hcanonXX : Continuous (deriv (deriv (e r))) := by
      simpa [e, Ext, hext] using hc
    exact (hcanonXX.comp
      (continuous_id.add continuous_const)).sub hUddcont
  have htcont : ∀ r ∈ Set.Ioo a b, Continuous (Wt r) := by
    intro r hr
    have hfluxCont : Continuous (fun y => deriv (Flux r).1 y) :=
      wholeLineContinuous_of_holder hrho hHF
        (fun y q => hfluxHolder r ⟨hr.1.le, hr.2.le⟩ y q)
    have hcanonXX : Continuous (deriv (deriv (e r))) := by
      let zr : Set.Icc (0 : ℝ) T :=
        ⟨r, (ha.trans hr.1).le, (hr.2.trans hbT).le⟩
      have hext : Ext r = Traj zr :=
        wholeLineBUCTrajectoryExtend_eq hT Traj zr.2
      have hstripR : ∀ s ∈ Set.Icc (r / 2) r, ∀ q,
          (Ext s).1 q ∈ Set.Icc (0 : ℝ) M := by
        intro s hs q
        have hs0 : 0 ≤ s := (half_pos (ha.trans hr.1)).le.trans hs.1
        have hsT : s ≤ T := hs.2.trans (hr.2.trans hbT).le
        let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0, hsT⟩
        rw [show Ext s = Traj zs by
          exact wholeLineBUCTrajectoryExtend_eq hT Traj zs.2]
        exact hstrip zs q
      have hc := wholeLineCauchyBUCMildFixedPoint_spatial_second_continuous_positive
        p hM hT u₀ hsmall zr (ha.trans hr.1) htheta0 htheta1
          hzeta0 hzeta1 hrel (by simpa [Ext, Traj] using hstripR)
      simpa [e, Ext, hext] using hc
    have hformula : Wt r = fun y =>
        deriv (deriv (e r)) (y + c * r) - e r (y + c * r) +
          (-p.χ) * deriv (Flux r).1 (y + c * r) +
          (React r).1 (y + c * r) +
          c * deriv (e r) (y + c * r) := by
      funext y
      have htderiv :=
        wholeLineCauchyBUCMildFixedPoint_time_hasDerivAt_positive
          p hM hT u₀ hsmall (ha.trans hr.1) (hr.2.trans hbT)
            htheta0 htheta1 hzeta0 hzeta1 hrel hstrip (y + c * r)
      have heq := htderiv.deriv
      unfold Wt coMovingMaterialTime coMovingPath
      rw [deriv_comp_add_const]
      have heq' : deriv (fun s => e s (y + c * r)) r =
          deriv (deriv (e r)) (y + c * r) - e r (y + c * r) +
            (-p.χ) * deriv (Flux r).1 (y + c * r) +
            (React r).1 (y + c * r) := by
        simpa [e, Ext, Traj, Flux, React] using heq
      rw [heq']
    rw [hformula]
    have hcanonXShift : Continuous
        (fun y => deriv (e r) (y + c * r)) := by
      have hsum := (hxcont r hr).add hreg.deriv_U_cont
      have heq : (fun y => deriv (e r) (y + c * r)) =
          Wx r + deriv Uw := by
        funext y
        simp only [Pi.add_apply, Wx, sub_add_cancel]
      rw [heq]
      exact hsum
    have hshift : Continuous (fun y : ℝ => y + c * r) :=
      continuous_id.add continuous_const
    exact ((((hcanonXX.comp hshift).sub
      ((Ext r).1.continuous.comp hshift)).add
      (continuous_const.mul (hfluxCont.comp hshift))).add
      ((React r).1.continuous.comp hshift)).add
      (continuous_const.mul hcanonXShift)
  have hjoint : ∀ r ∈ Set.Ioo a b, ∀ y,
      HasFDerivAt
        (fun q : ℝ × ℝ => (W q.1).1 q.2)
        (Wt r y • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Wx r y • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (r, y) := by
    intro r hr y
    let zr : Set.Icc (0 : ℝ) T :=
      ⟨r, (ha.trans hr.1).le, (hr.2.trans hbT).le⟩
    have hcjoint := wholeLineCauchyBUCMildFixedPoint_joint_hasFDerivAt_positive
      p hM hT u₀ hsmall zr (ha.trans hr.1) (hr.2.trans hbT)
        htheta0 htheta1 hzeta0 hzeta1 hrel hstrip (y + c * r)
    have htimeCore := coMovingPath_hasDerivAt_of_joint
      (c := c) (t := r) (x := y) (u := e) (by
        simpa [e, Ext, Traj] using hcjoint)
    have htime : HasDerivAt (fun s => (W s).1 y) (Wt r y) r := by
      have hsub := htimeCore.sub_const (Uw y)
      simpa [W, Ec, UwBUC, e, Wt, coMovingPath,
        wholeLineBUCOfUniformBound_apply] using hsub
    have hspace : ∀ᶠ s in nhds r, ∀ z,
        HasDerivAt (W s).1 (Wx s z) z := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact hspace1 s hs
    have hcanonDx :=
      wholeLineCauchyBUCMildFixedPoint_spatial_deriv_jointContinuousAt_positive
        p hM hT u₀ hsmall zr (ha.trans hr.1) (hr.2.trans hbT)
          htheta0 htheta1 hzeta0 hzeta1 hrel (y + c * r)
    have hphi : ContinuousAt (fun q : ℝ × ℝ =>
        (q.1, q.2 + c * q.1)) (r, y) := by fun_prop
    have hfx : ContinuousAt (fun q : ℝ × ℝ => Wx q.1 q.2)
        (r, y) := by
      have hcanonShift := hcanonDx.comp
        (f := fun q : ℝ × ℝ => (q.1, q.2 + c * q.1)) hphi
      have hwaveShift : ContinuousAt
          (fun q : ℝ × ℝ => deriv Uw q.2) (r, y) :=
        (hreg.deriv_U_cont.comp continuous_snd).continuousAt
      exact hcanonShift.sub hwaveShift
    exact hasFDerivAt_prod_of_time_slice_of_spatial_continuousAt
      htime hspace hfx
  have hrestart := wholeLineDrift_restart_identity_of_bounded_joint_auto
    (a := a) (b := b) (d := c) (x := x)
    (W := W) (Wt := Wt) (Wx := Wx) (Wxx := Wxx)
    hab hWleft hWright (add_nonneg hM hMChi) (add_nonneg hBt
      (mul_nonneg (abs_nonneg c) hBx)) (add_nonneg hBx hD)
      (add_nonneg hBxx hE)
      hvalue htbound hxbound hxxbound htcont hxcont hxxcont
      hspace1 hspace2 hjoint
  have hsource : ∀ s ∈ Set.Ioo a b, ∀ y,
      Wt s y - Wxx s y - c * Wx s y =
        canonicalGeneratorForcingRaw p c hM hT
          Traj Uw Vw s y := by
    intro s hs y
    have htderiv := wholeLineCauchyBUCMildFixedPoint_time_hasDerivAt_positive
      p hM hT u₀ hsmall (ha.trans hs.1) (hs.2.trans hbT)
        htheta0 htheta1 hzeta0 hzeta1 hrel hstrip (y + c * s)
    have htimeEq : deriv (fun r => e r (y + c * s)) s =
        deriv (deriv (e s)) (y + c * s) - e s (y + c * s) +
          (-p.χ) * deriv (Flux s).1 (y + c * s) +
          (React s).1 (y + c * s) := by
      simpa [e, Ext, Traj, Flux, React] using htderiv.deriv
    have hreactEq : (React s).1 (y + c * s) =
        e s (y + c * s) + reactionFun p.α (e s (y + c * s)) := by
      have hraw := congrFun
        (wholeLineCauchyCoMovingReactionSource_eq_genuineReaction_of_strip
          p c hM hT Traj hstrip s) y
      simpa [React, e, Ext, wholeLineCauchyCoMovingReactionSource,
        wholeLineCauchyShiftedReaction, wholeLineLogisticSource] using hraw
    have hwave := wholeLineTravelingWave_movingGenerator_balance
      p hTW (x := y)
    have hwaveEq : deriv (deriv Uw) y + c * deriv Uw y =
        p.χ * deriv (fun z => Uw z ^ p.m * deriv Vw z) y -
          reactionFun p.α (Uw y) := by
      unfold wholeLineTravelingWaveShiftedSource wholeLineTravelingWaveFlux
        wholeLineCauchyShiftedReaction wholeLineLogisticSource at hwave
      linarith
    unfold Wt coMovingMaterialTime coMovingPath Wxx Wx
    rw [deriv_comp_add_const, htimeEq, hreactEq]
    unfold canonicalGeneratorForcingRaw
    linarith [hwaveEq]
  have hintegral :
      (∫ s in a..b, wholeLineDriftHeatOp c (b - s)
          (fun y => Wt s y - Wxx s y - c * Wx s y) x) =
        ∫ s in a..b, wholeLineDriftHeatOp c (b - s)
          (canonicalGeneratorForcingRaw p c hM hT
            Traj Uw Vw s) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume b]
      with s hsa hsb hsI
    rw [Set.uIoc_of_le hab.le] at hsI
    have hs : s ∈ Set.Ioo a b :=
      ⟨hsI.1, lt_of_le_of_ne hsI.2 hsb⟩
    rw [show (fun y => Wt s y - Wxx s y - c * Wx s y) =
        canonicalGeneratorForcingRaw p c hM hT Traj Uw Vw s by
      funext y
      exact hsource s hs y]
  rw [hintegral] at hrestart
  exact hrestart
