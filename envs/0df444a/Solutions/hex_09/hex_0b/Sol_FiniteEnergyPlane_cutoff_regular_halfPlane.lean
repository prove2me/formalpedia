-- Prove2me | solution 1 for FiniteEnergyPlane.cutoff_regular_halfPlane
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T11:29:18.092007+00:00
-- url     : https://prove2.me/submissions/3023e376-0e73-4820-adcd-3b9000a9005b

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem cutoff_regular_halfPlane_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℝ≥0∞) (x₀ r : ℝ) (hr : 0 < r) (f : ℂ → E)
    (hf : ContDiffOn ℝ 1 f (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}))
    (β : ℂ → ℝ) (hβ : ContDiff ℝ 1 β) (hβs : tsupport β ⊆ ball (x₀ : ℂ) r) :
    HasCompactSupport (fun z => β z • f z) ∧
      ContinuousOn (fun z => β z • f z) {z : ℂ | 0 ≤ z.im} ∧
      ContDiffOn ℝ 1 (fun z => β z • f z) {z : ℂ | 0 < z.im} ∧
      ∀ e : ℂ, MemLp (fun z => fderiv ℝ (fun y => β y • f y) z e) q
        (volume.restrict {z : ℂ | 0 < z.im}) := by
  set Bp : Set ℂ := ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} with hBp
  set H : Set ℂ := {z : ℂ | 0 < z.im} with hH
  set ξ : ℂ → E := fun z => β z • f z with hξ
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hβK : IsCompact (tsupport β) :=
    (isCompact_closedBall (x₀ : ℂ) r).of_isClosed_subset (isClosed_tsupport β)
      (hβs.trans ball_subset_closedBall)
  have hξs : tsupport ξ ⊆ tsupport β := tsupport_smul_subset_left _ _
  have hξ0 : ∀ z, z ∉ tsupport β → ξ =ᶠ[𝓝 z] 0 := fun z hz => by
    have : z ∉ tsupport ξ := fun h => hz (hξs h)
    rwa [notMem_tsupport_iff_eventuallyEq] at this
  -- the interior part
  have hVsub : ball (x₀ : ℂ) r ∩ H ⊆ Bp := fun z hz => ⟨hz.1, le_of_lt (show (0:ℝ) < z.im from hz.2)⟩
  have hVo : IsOpen (ball (x₀ : ℂ) r ∩ H) := isOpen_ball.inter hHo
  have hfat : ∀ z ∈ ball (x₀ : ℂ) r ∩ H, ContDiffAt ℝ 1 f z := fun z hz =>
    (hf.mono hVsub).contDiffAt (hVo.mem_nhds hz)
  have hcs : HasCompactSupport ξ :=
    HasCompactSupport.of_support_subset_isCompact hβK ((subset_tsupport ξ).trans hξs)
  -- continuity
  have hcont : ContinuousOn ξ {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    by_cases hzb : z ∈ ball (x₀ : ℂ) r
    · have h1 : ContinuousWithinAt ξ Bp z :=
        (hβ.continuous.continuousAt.continuousWithinAt).smul (hf.continuousOn z ⟨hzb, hz⟩)
      rw [hBp, inter_comm] at h1
      exact (continuousWithinAt_inter (isOpen_ball.mem_nhds hzb)).1 h1
    · have : z ∉ tsupport β := fun h => hzb (hβs h)
      exact (continuous_zero.continuousAt.congr (hξ0 z this).symm).continuousWithinAt
  -- C¹ in the open half-plane
  have hcd : ContDiffOn ℝ 1 ξ H := by
    intro z hz
    by_cases hzb : z ∈ ball (x₀ : ℂ) r
    · exact (hβ.contDiffAt.smul (hfat z ⟨hzb, hz⟩)).contDiffWithinAt
    · have : z ∉ tsupport β := fun h => hzb (hβs h)
      exact (contDiffAt_const.congr_of_eventuallyEq (hξ0 z this)).contDiffWithinAt
  refine ⟨hcs, hcont, hcd, fun e => ?_⟩
  -- the derivative bound
  have huniq : UniqueDiffOn ℝ Bp := by
    refine uniqueDiffOn_convex ((convex_ball _ _).inter (convex_halfSpace_im_ge 0)) ?_
    set w : ℂ := (x₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I with hw
    refine ⟨w, mem_interior.2 ⟨ball w (r / 2), fun y hy => ⟨?_, ?_⟩, isOpen_ball,
      mem_ball_self (by linarith)⟩⟩
    · have h1 : dist w (x₀ : ℂ) = r / 2 := by
        rw [Complex.dist_of_re_eq (by simp [hw]), Real.dist_eq]
        simp [hw, abs_of_nonneg (by linarith : (0:ℝ) ≤ r / 2)]
      have : dist y w < r / 2 := hy
      show dist y x₀ < r
      linarith [dist_triangle y w x₀]
    · have h1 := Complex.abs_im_le_norm (y - w)
      rw [Complex.sub_im, ← dist_eq_norm] at h1
      have hwim : w.im = r / 2 := by simp [hw]
      have : dist y w < r / 2 := hy
      show 0 ≤ y.im
      linarith [neg_abs_le (y.im - w.im)]
  set G : ℂ → E := fun z => β z • fderivWithin ℝ f Bp z e + fderiv ℝ β z e • f z with hG
  have hGc : ContinuousOn G Bp := by
    have h1 : ContinuousOn (fun z => fderivWithin ℝ f Bp z e) Bp :=
      (hf.continuousOn_fderivWithin huniq le_rfl).clm_apply continuousOn_const
    have h2 : Continuous (fun z => fderiv ℝ β z e) :=
      (hβ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hβ.continuous.continuousOn.smul h1).add (h2.continuousOn.smul hf.continuousOn)
  set K := tsupport β ∩ {z : ℂ | 0 ≤ z.im} with hKdef
  have hK : IsCompact K := hβK.inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKB : K ⊆ Bp := fun z hz => ⟨hβs hz.1, hz.2⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hGc.mono hKB)
  have hval : ∀ z ∈ H, z ∈ tsupport β → fderiv ℝ ξ z e = G z := by
    intro z hzH hzK
    have hzV : z ∈ ball (x₀ : ℂ) r ∩ H := ⟨hβs hzK, hzH⟩
    have hBn : Bp ∈ 𝓝 z := Filter.mem_of_superset (hVo.mem_nhds hzV) hVsub
    have hfd : DifferentiableAt ℝ f z := (hfat z hzV).differentiableAt (by simp)
    have hβd : DifferentiableAt ℝ β z := hβ.differentiable (by simp) z
    rw [show fderiv ℝ ξ z = β z • fderiv ℝ f z + (fderiv ℝ β z).smulRight (f z) from
      (hβd.hasFDerivAt.smul hfd.hasFDerivAt).fderiv, hG]
    simp only [fderivWithin_of_mem_nhds hBn]
    simp
  have hm : AEStronglyMeasurable (fun z => fderiv ℝ ξ z e) (volume.restrict H) := by
    borelize E
    exact (measurable_fderiv_apply_const ℝ ξ e).aestronglyMeasurable
  have hKm : MeasurableSet (tsupport β) := (isClosed_tsupport β).measurableSet
  have heq : (fun z => fderiv ℝ ξ z e) =ᵐ[volume.restrict H]
      (tsupport β).indicator (fun z => fderiv ℝ ξ z e) := by
    filter_upwards [ae_restrict_mem hHo.measurableSet] with z hz
    by_cases hzK : z ∈ tsupport β
    · rw [indicator_of_mem hzK]
    · rw [indicator_of_notMem hzK, (hξ0 z hzK).fderiv_eq]; simp
  refine (memLp_congr_ae heq).2 ?_
  rw [memLp_indicator_iff_restrict hKm, Measure.restrict_restrict hKm]
  haveI : IsFiniteMeasure (volume.restrict (tsupport β ∩ H)) :=
    isFiniteMeasure_restrict.2
      ((measure_mono inter_subset_left).trans_lt hβK.measure_lt_top).ne
  refine MemLp.of_bound (hm.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) C ?_
  filter_upwards [ae_restrict_mem (hKm.inter hHo.measurableSet)] with z hz
  rw [hval z hz.2 hz.1]
  exact hC z ⟨hz.1, le_of_lt (show (0:ℝ) < z.im from hz.2)⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℝ≥0∞) (x₀ r : ℝ) (hr : 0 < r) (f : ℂ → E)
    (hf : ContDiffOn ℝ 1 f (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}))
    (β : ℂ → ℝ) (hβ : ContDiff ℝ 1 β) (hβs : tsupport β ⊆ ball (x₀ : ℂ) r) :
    HasCompactSupport (fun z => β z • f z) ∧
      ContinuousOn (fun z => β z • f z) {z : ℂ | 0 ≤ z.im} ∧
      ContDiffOn ℝ 1 (fun z => β z • f z) {z : ℂ | 0 < z.im} ∧
      ∀ e : ℂ, MemLp (fun z => fderiv ℝ (fun y => β y • f y) z e) q
        (volume.restrict {z : ℂ | 0 < z.im}) :=
  cutoff_regular_halfPlane_aux q x₀ r hr f hf β hβ hβs
