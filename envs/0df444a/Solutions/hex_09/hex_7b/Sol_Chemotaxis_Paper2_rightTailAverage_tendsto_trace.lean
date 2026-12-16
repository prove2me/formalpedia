-- Prove2me | solution 1 for Chemotaxis.Paper2.rightTailAverage_tendsto_trace
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:55:12.107935+00:00
-- url     : https://prove2.me/submissions/949e9470-d95a-487a-b3f6-1b4e60fb37ca

import Definitions.hex_4d.hex_f9.Def_Chemotaxis_Paper2_IntervalFullDuhamelTimeDerivativeHolder
import Definitions.hex_8c.hex_16.Def_Chemotaxis_Paper2_IntervalMildPicardThreshold
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondValue_continuous)
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The full Neumann semigroup only sees source values on `[0,1]`. -/
theorem intervalFullSemigroupOperator_congr_on_Icc {t : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y = g y) (x : ℝ) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  refine MeasureTheory.integral_congr_ae ?_
  rw [Chemotaxis.IntervalDomain.intervalMeasure]
  refine (MeasureTheory.ae_restrict_iff' (by
    simp [Chemotaxis.IntervalDomain.intervalSet])).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Chemotaxis.IntervalDomain.intervalSet] using hy
  simp [hfg y hyIcc]
end Chemotaxis.Paper2
end

section
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 def clippedSource (H : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  H s (Chemotaxis.IntervalMildPicardThreshold.unitClip y).1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem clippedSource_continuous
    {H : ℝ → ℝ → ℝ} (hH_cont : ∀ s, Continuous (H s)) (s : ℝ) :
    Continuous (clippedSource H s) :=
  (hH_cont s).comp
    (continuous_subtype_val.comp Chemotaxis.IntervalMildPicardThreshold.unitClip_continuous)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem clippedSource_integrable
    {H : ℝ → ℝ → ℝ} (hH_cont : ∀ s, Continuous (H s)) (s : ℝ) :
    Integrable (clippedSource H s) (intervalMeasure 1) := by
  simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
  exact (clippedSource_continuous hH_cont s).continuousOn.integrableOn_Icc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem clippedSource_bound
    {CQ : ℝ} {H : ℝ → ℝ → ℝ} (hH_bound : ∀ s y, |H s y| ≤ CQ)
    (s y : ℝ) : |clippedSource H s y| ≤ CQ :=
  hH_bound s _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem clippedSource_eq_on_Icc
    {H : ℝ → ℝ → ℝ} (s : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : clippedSource H s y = H s y := by
  change H s (Chemotaxis.IntervalMildPicardThreshold.unitClip y).1 = H s y
  rw [Chemotaxis.IntervalMildPicardThreshold.unitClip_of_mem hy]
end Chemotaxis.Paper2
end
end

open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {t CQ : ℝ} (ht : 0 < t) (hCQ : 0 ≤ CQ)
    {H : ℝ → ℝ → ℝ}
    (hH_meas : Measurable (Function.uncurry H))
    (hH_cont : ∀ s, Continuous (H s))
    (hH_int : ∀ s, Integrable (H s) (intervalMeasure 1))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    (hH_time : TendstoUniformlyOn H (H t) (𝓝 t) (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun r : ℝ =>
        (∫ s in t..r, fullDuhamelValueIntegrand H r s x) / (r - t))
      (𝓝[>] t) (𝓝 (H t x)) := by
  have _ := hH_int
  rw [Metric.tendsto_nhds]
  intro eps heps
  have heps4 : 0 < eps / 4 := by linarith
  rw [Metric.tendstoUniformlyOn_iff] at hH_time
  have hsrc_mem := hH_time (eps / 4) heps4
  obtain ⟨lo, hi, htIoo, hsrc_sub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset.mp hsrc_mem)
  let Htc : ℝ → ℝ := clippedSource H t
  have hHtc_cont : Continuous Htc := clippedSource_continuous hH_cont t
  have hsem := Chemotaxis.IntervalSemigroupUniform.intervalFullSemigroup_tendstoUniformlyOn
    Htc hHtc_cont
  rw [Metric.tendstoUniformlyOn_iff] at hsem
  have hsem_mem := hsem (eps / 4) heps4
  obtain ⟨delta, hdelta, hsem_sub⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset.mp hsem_mem)
  let upper : ℝ := min hi (t + delta)
  have htupper : t < upper := by
    dsimp [upper]
    have htadd : t < t + delta := lt_add_of_pos_right t hdelta
    exact lt_min htIoo.2 htadd
  filter_upwards [Ioo_mem_nhdsGT htupper] with r hr
  have htr : t < r := hr.1
  have hrhi : r < hi := lt_of_lt_of_le hr.2 (min_le_left _ _)
  have hrt_delta : r - t < delta := by
    have hru : r < t + delta := lt_of_lt_of_le hr.2 (min_le_right _ _)
    linarith
  have hr0 : 0 < r := ht.trans htr
  have hval_full :=
    Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
      hr0 hH_meas hCQ hH_bound x
  have hval : IntervalIntegrable
      (fun s : ℝ => fullDuhamelValueIntegrand H r s x) volume t r :=
    hval_full.mono_set (by
      rw [Set.uIcc_of_le htr.le, Set.uIcc_of_le hr0.le]
      exact Set.Icc_subset_Icc ht.le le_rfl)
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ r := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hpoint : ∀ᵐ s : ℝ ∂volume,
      s ∈ Set.uIoc t r →
        ‖fullDuhamelValueIntegrand H r s x - H t x‖ ≤ eps / 2 := by
    filter_upwards [hne] with s hsr_ne hs
    rw [Set.uIoc_of_le htr.le] at hs
    have hsr : s < r := lt_of_le_of_ne hs.2 hsr_ne
    have hts : t < s := hs.1
    have hs_src : s ∈ Set.Ioo lo hi :=
      ⟨htIoo.1.trans hts, hsr.trans hrhi⟩
    have hlag : 0 < r - s := sub_pos.mpr hsr
    have hlag_delta : r - s < delta := by linarith
    have hsrc : ∀ y ∈ Set.Icc (0 : ℝ) 1, |H s y - H t y| < eps / 4 := by
      intro y hy
      have hd := hsrc_sub hs_src y hy
      simpa [Real.dist_eq, abs_sub_comm] using hd
    have hclipdiff : ∀ y, |clippedSource H s y - clippedSource H t y| ≤ eps / 4 := by
      intro y
      exact (hsrc _ (Chemotaxis.IntervalMildPicardThreshold.unitClip y).property).le
    have hdiff :=
      IntervalDuhamelIntegrability.intervalFullSemigroupOperator_diff_Linfty_of_integrable
        hlag (clippedSource_integrable hH_cont s) (clippedSource_integrable hH_cont t)
        hCQ (clippedSource_bound hH_bound s) hCQ (clippedSource_bound hH_bound t)
        heps4.le hclipdiff x
    have hsem_at := hsem_sub ⟨hlag, hlag_delta⟩ x hx
    have hcongr_s :
        intervalFullSemigroupOperator (r - s) (H s) x =
          intervalFullSemigroupOperator (r - s) (clippedSource H s) x :=
      intervalFullSemigroupOperator_congr_on_Icc
        (fun y hy => (clippedSource_eq_on_Icc s hy).symm) x
    have hcongr_t :
        intervalFullSemigroupOperator (r - s) (H t) x =
          intervalFullSemigroupOperator (r - s) (clippedSource H t) x :=
      intervalFullSemigroupOperator_congr_on_Icc
        (fun y hy => (clippedSource_eq_on_Icc t hy).symm) x
    have hclip_x : Htc x = H t x := clippedSource_eq_on_Icc t hx
    rw [Real.norm_eq_abs]
    dsimp [fullDuhamelValueIntegrand]
    rw [hcongr_s]
    exact le_of_lt (calc
      |intervalFullSemigroupOperator (r - s) (clippedSource H s) x - H t x|
          ≤ |intervalFullSemigroupOperator (r - s) (clippedSource H s) x -
              intervalFullSemigroupOperator (r - s) (clippedSource H t) x| +
            |intervalFullSemigroupOperator (r - s) (clippedSource H t) x - H t x| :=
        abs_sub_le _ _ _
      _ < eps / 4 + eps / 4 := by
        have hsem_abs :
            |intervalFullSemigroupOperator (r - s) (clippedSource H t) x - H t x| < eps / 4 := by
          simpa [Htc, hclip_x, Real.dist_eq, abs_sub_comm] using hsem_at
        exact add_lt_add_of_le_of_lt hdiff hsem_abs
      _ = eps / 2 := by ring)
  have hnum := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := t) (b := r) (C := eps / 2)
    (f := fun s : ℝ => fullDuhamelValueIntegrand H r s x - H t x) hpoint
  have hrewrite :
      (∫ s in t..r, fullDuhamelValueIntegrand H r s x) / (r - t) - H t x =
        (∫ s in t..r, fullDuhamelValueIntegrand H r s x - H t x) / (r - t) := by
    rw [intervalIntegral.integral_sub hval intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp [ne_of_gt (sub_pos.mpr htr)]
  rw [Real.dist_eq, hrewrite, abs_div, abs_of_pos (sub_pos.mpr htr)]
  have hle :
      |∫ s in t..r, fullDuhamelValueIntegrand H r s x - H t x| / (r - t)
        ≤ eps / 2 := by
    rw [← Real.norm_eq_abs] at hnum
    calc
      ‖∫ s in t..r, fullDuhamelValueIntegrand H r s x - H t x‖ / (r - t)
          ≤ ((eps / 2) * |r - t|) / (r - t) :=
        div_le_div_of_nonneg_right hnum (sub_pos.mpr htr).le
      _ = eps / 2 := by
        rw [abs_of_pos (sub_pos.mpr htr)]
        field_simp [ne_of_gt (sub_pos.mpr htr)]
  exact hle.trans_lt (by linarith)
