-- Prove2me | Definitions.hex_fc.hex_0a.Def_EulerChunk3641_011da
-- name    : EulerChunk3641_011da
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:54:49.432654+00:00
-- url     : https://prove2.me/theorems/fc0a6d62-a9be-5096-8b6e-2e3f2ad483aa
-- title:
--   EulerChunk3641_011da
-- statement:
--   EulerChunk3641_011da following staged handoff handoffs/euler/011da/chunk_011da.lean. L1 import Def_EulerChunk3641_011cb; metadata STAGED-VERIFIED-NARROWED wall 23.8s; seq17.
-- source:
--   Local v4.33.1 port; gate run129

import Definitions.hex_02.hex_c4.Def_EulerChunk3641_011cb
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

section EulerChunkUnit

/-! Differentiating an actual L²-valued family by dominated ordinary derivatives. -/

noncomputable section


namespace EulerLpDerivative

open MeasureTheory Filter
open scoped Topology

variable {X P V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure X)

/-- A pointwise derivative and a square-integrable increment bound give a genuine L² Fréchet derivative. -/
theorem hasFDerivAt_of_dominated (U : P → Lp V 2 μ) (F : P → X → V)
    (hU : ∀ a, U a =ᵐ[μ] F a) (D : Lp (P →L[ℝ] V) 2 μ)
    (hpoint : ∀ᵐ x ∂μ, HasFDerivAt (fun a => F a x) (D x) 0)
    (M : X → ℝ) (hM : MemLp M 2 μ) (hM0 : ∀ᵐ x ∂μ, 0 ≤ M x)
    (hbound : ∀ᶠ a in 𝓝 (0 : P), ∀ᵐ x ∂μ, ‖F a x-F 0 x‖ ≤ M x*‖a‖) :
    HasFDerivAt U (derivativeMap μ D) 0 := by
  let R : P → Lp V 2 μ := fun a => ‖a‖⁻¹ • (U a-U 0-derivativeMap μ D a)
  let r : P → X → V := fun a x => ‖a‖⁻¹ • (F a x-F 0 x-D x a)
  have hr (a : P) : R a =ᵐ[μ] r a := by
    filter_upwards [Lp.coeFn_smul (‖a‖⁻¹) (U a-U 0-derivativeMap μ D a),
      Lp.coeFn_sub (U a-U 0) (derivativeMap μ D a), Lp.coeFn_sub (U a) (U 0),
      hU a, hU 0, derivativeMap_ae μ D a] with x hs hss hsub ha hzero hd
    change (‖a‖⁻¹ • (U a-U 0-derivativeMap μ D a)) x = _
    simp only [Pi.smul_apply, Pi.sub_apply] at hs hss hsub
    rw [hs]
    rw [hss, hsub, ha, hzero, hd]
  have hzero : (0 : Lp V 2 μ) =ᵐ[μ] (fun _ : X => (0 : V)) := Lp.coeFn_zero V 2 μ
  have hconv : Tendsto R (𝓝 (0 : P)) (𝓝 (0 : Lp V 2 μ)) := by
    apply EulerLpConvergence.tendsto_of_dominated μ R 0 r (fun _ => 0) hr hzero
      (fun x => M x + ‖D x‖) (hM.add (Lp.memLp D).norm)
    · filter_upwards [hbound] with a ha
      filter_upwards [ha, hM0] with x hx hm
      rw [sub_zero]
      change ‖‖a‖⁻¹ • (F a x-F 0 x-D x a)‖ ≤ M x+‖D x‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a))]
      by_cases hz : ‖a‖ = 0
      · simp only [hz, inv_zero, zero_mul]
        exact add_nonneg hm (norm_nonneg _)
      · calc
          _ ≤ ‖a‖⁻¹ * (‖F a x-F 0 x‖+‖D x a‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr (norm_nonneg a))
          _ ≤ ‖a‖⁻¹ * (M x*‖a‖+‖D x‖*‖a‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hx ((D x).le_opNorm a))
              (inv_nonneg.mpr (norm_nonneg a))
          _ = M x+‖D x‖ := by field_simp
    · filter_upwards [hpoint] with x hx
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h := hasFDerivAt_iff_tendsto.mp hx
      simpa only [r, sub_zero, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using h
  apply hasFDerivAt_iff_tendsto.mpr
  have hn := hconv.norm
  simpa only [R, sub_zero, norm_smul, norm_zero,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using hn

end EulerLpDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine L² derivative of translations of compact smooth ordinary-space fields. -/

noncomputable section


namespace EulerLpTranslation

open MeasureTheory EulerSmoothLimit EulerLpDerivative Filter
open scoped ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def compactField (f : Space → V) (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) : L2Space V :=
  (hf.continuous.memLp_of_hasCompactSupport hc).toLp f

def compactDerivative (f : Space → V) (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    L2Space (Space →L[ℝ] V) :=
  ((hf.fderiv_right (m := ∞) (by simp)).continuous.memLp_of_hasCompactSupport
    (hc.fderiv ℝ)).toLp (fderiv ℝ f)

theorem compactField_ae (f : Space → V) (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    compactField f hc hf =ᵐ[volume] f := MemLp.coeFn_toLp _

theorem compactDerivative_ae (f : Space → V) (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    compactDerivative f hc hf =ᵐ[volume] fderiv ℝ f := MemLp.coeFn_toLp _

/-- A single compactly supported L² function dominates every small translation increment. -/
theorem compact_increment_bound (f : Space → V) (hc : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) :
    ∃ M : Space → ℝ, MemLp M 2 volume ∧ (∀ x, 0 ≤ M x) ∧
      ∀ a : Space, ‖a‖ ≤ 1 → ∀ x, ‖f (x+a)-f x‖ ≤ M x * ‖a‖ := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Space)
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hf.fderiv_right (m := ∞) (by simp)).continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let K := Metric.closedBall (0 : Space) (|R|+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hsupport : tsupport f ⊆ K := fun _ hx =>
    Metric.closedBall_subset_closedBall (by linarith [le_abs_self R]) (hR hx)
  refine ⟨K.indicator (fun _ => C), memLp_indicator_const 2 hK.isClosed.measurableSet C
    (Or.inr hK.measure_ne_top), ?_, ?_⟩
  · intro x
    exact Set.indicator_nonneg (fun _ _ => hC0) x
  · intro a ha x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (f := f) (s := Set.univ) (fun y _ => hf.differentiable (by simp) y)
        (fun y _ => hC y) (convex_univ : Convex ℝ (Set.univ : Set Space))
        (Set.mem_univ x) (Set.mem_univ (x+a))
      simpa only [add_sub_cancel_left] using h
    · have hxf : x ∉ tsupport f := fun ht => hx (hsupport ht)
      have hxa : x+a ∉ tsupport f := by
        intro ht
        apply hx
        have hn : ‖x+a‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR ht
        change dist x 0 ≤ |R|+1
        rw [dist_zero_right]
        have hh : ‖x‖ ≤ ‖x+a‖+‖a‖ := by
          simpa only [add_sub_cancel_right] using norm_sub_le (x+a) a
        linarith [le_abs_self R]
      simp only [image_eq_zero_of_notMem_tsupport hxa, image_eq_zero_of_notMem_tsupport hxf,
        sub_zero, norm_zero, Set.indicator_of_notMem hx, zero_mul, le_refl]

/-- Ordinary Fréchet differentiation and L² translation differentiation agree on compact smooth fields. -/
theorem compactField_hasFDerivAt (f : Space → V) (hc : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) :
    HasFDerivAt (fun a : Space => translation a (compactField f hc hf))
      (derivativeMap volume (compactDerivative f hc hf)) 0 := by
  obtain ⟨M, hM, hM0, hbound⟩ := compact_increment_bound f hc hf
  apply EulerLpDerivative.hasFDerivAt_of_dominated volume
    (fun a : Space => translation a (compactField f hc hf)) (fun a x => f (x+a))
    _ (compactDerivative f hc hf) _ M hM (Eventually.of_forall hM0)
  · filter_upwards [Metric.ball_mem_nhds (0 : Space) zero_lt_one] with a ha
    apply Eventually.of_forall
    intro x
    simpa only [add_zero] using hbound a
      ((by simpa only [Metric.mem_ball, dist_zero_right] using ha : ‖a‖ < 1).le) x
  · intro a
    filter_upwards [translation_ae a (compactField f hc hf),
      (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
        (compactField_ae f hc hf)] with x hx hy
    exact hx.trans hy
  · filter_upwards [compactDerivative_ae f hc hf] with x hx
    rw [hx]
    simpa only [zero_add] using
      (hasFDerivAt_comp_add_left (f := f) x (x := (0 : Space))).mpr
        (by simpa only [add_zero] using (hf.differentiable (by simp) x).hasFDerivAt)

end EulerLpTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Expanding ordinary-space cutoffs and their actual first derivative controls. -/

noncomputable section

namespace EulerLpTranslation

open MeasureTheory EulerSmoothLimit EulerNoncompactTransport Filter
open scoped ContDiff Topology

def cutoff (n : ℕ) (x : Space) : ℝ := spatialBump (cutoffScale n • x)

theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  spatialBump.contDiff.comp (contDiff_id.const_smul (cutoffScale n))

theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) :=
  spatialBump.hasCompactSupport.comp_smul (cutoffScale_pos n).ne'

theorem cutoff_bounds (n : ℕ) (x : Space) : 0 ≤ cutoff n x ∧ cutoff n x ≤ 1 :=
  ⟨spatialBump.nonneg, spatialBump.le_one⟩

theorem cutoff_sub_one_norm (n : ℕ) (x : Space) : ‖cutoff n x - 1‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [cutoff_bounds n x]

theorem cutoff_tendsto (x : Space) : Tendsto (fun n => cutoff n x) atTop (𝓝 1) := by
  have h := spatialBump.continuous.continuousAt.tendsto.comp (cutoffScale_tendsto.smul_const x)
  have hb : spatialBump (0 : Space) = 1 := spatialBump.one_of_mem_closedBall (by simp [spatialBump])
  simpa only [cutoff, zero_smul, hb, Function.comp_def] using h

theorem cutoff_derivative_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ n x, ‖fderiv ℝ (cutoff n) x‖ ≤ M * cutoffScale n := by
  have hs : ContDiff ℝ ∞ (spatialBump : Space → ℝ) := spatialBump.contDiff
  obtain ⟨M, hM⟩ := (spatialBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hs.fderiv_right (m := ∞) (by simp)).continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, hM0, ?_⟩
  intro n x
  have hder := ((hs.differentiable (by simp)) (cutoffScale n • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (cutoffScale n))
  change HasFDerivAt (cutoff n)
    ((fderiv ℝ (spatialBump : Space → ℝ) (cutoffScale n • x)).comp
      (cutoffScale n • ContinuousLinearMap.id ℝ Space)) x at hder
  rw [hder.fderiv]
  calc
    _ ≤ ‖fderiv ℝ (spatialBump : Space → ℝ) (cutoffScale n • x)‖ *
        ‖cutoffScale n • ContinuousLinearMap.id ℝ Space‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ (spatialBump : Space → ℝ) (cutoffScale n • x)‖ * cutoffScale n := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (cutoffScale_pos n), ContinuousLinearMap.norm_id, mul_one]
    _ ≤ M * cutoffScale n := mul_le_mul_of_nonneg_right (hM _) (cutoffScale_pos n).le

theorem cutoff_derivative_tendsto (x : Space) :
    Tendsto (fun n => fderiv ℝ (cutoff n) x) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := cutoff_derivative_bound
  apply squeeze_zero_norm (fun n => hM n x)
  simpa only [mul_zero] using cutoffScale_tendsto.const_mul M

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def cutoffField (f : Space → V) (n : ℕ) (x : Space) : V := cutoff n x • f x

theorem cutoffField_smooth (f : Space → V) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (cutoffField f n) := (cutoff_smooth n).smul hf

theorem cutoffField_compact (f : Space → V) (n : ℕ) : HasCompactSupport (cutoffField f n) :=
  (cutoff_compact n).smul_right

theorem cutoffField_fderiv (f : Space → V) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : Space) :
    fderiv ℝ (cutoffField f n) x = cutoff n x • fderiv ℝ f x +
      (fderiv ℝ (cutoff n) x).smulRight (f x) :=
  fderiv_fun_smul ((cutoff_smooth n).differentiable (by simp) x) (hf.differentiable (by simp) x)

theorem cutoffField_tendsto (f : Space → V) (x : Space) :
    Tendsto (fun n => cutoffField f n x) atTop (𝓝 (f x)) := by
  simpa only [one_smul, cutoffField] using (cutoff_tendsto x).smul_const (f x)

theorem cutoffField_fderiv_tendsto (f : Space → V) (hf : ContDiff ℝ ∞ f) (x : Space) :
    Tendsto (fun n => fderiv ℝ (cutoffField f n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  have hright : Tendsto (fun n => (fderiv ℝ (cutoff n) x).smulRight (f x)) atTop (𝓝 0) := by
    have hc : Continuous (fun L : Space →L[ℝ] ℝ => L.smulRight (f x)) := by fun_prop
    simpa only [ContinuousLinearMap.zero_smulRight, Function.comp_def] using hc.continuousAt.tendsto.comp
      (cutoff_derivative_tendsto x)
  simp_rw [cutoffField_fderiv f hf]
  simpa only [one_smul, add_zero] using ((cutoff_tendsto x).smul_const (fderiv ℝ f x)).add hright

end EulerLpTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Compact approximation proves actual translation differentiability for noncompact smooth L² fields. -/

noncomputable section

namespace EulerLpTranslation

open MeasureTheory EulerSmoothLimit EulerNoncompactTransport EulerLpDerivative Filter
open scoped ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def cutoffLp (f : Space → V) (hf : ContDiff ℝ ∞ f) (n : ℕ) : L2Space V :=
  compactField (cutoffField f n) (cutoffField_compact f n) (cutoffField_smooth f hf n)

def cutoffDerivativeLp (f : Space → V) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    L2Space (Space →L[ℝ] V) :=
  compactDerivative (cutoffField f n) (cutoffField_compact f n) (cutoffField_smooth f hf n)

theorem cutoffLp_ae (f : Space → V) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    cutoffLp f hf n =ᵐ[volume] cutoffField f n :=
  compactField_ae _ _ _

theorem cutoffDerivativeLp_ae (f : Space → V) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    cutoffDerivativeLp f hf n =ᵐ[volume] fderiv ℝ (cutoffField f n) :=
  compactDerivative_ae _ _ _

theorem cutoffLp_tendsto (f : Space → V) (hf : ContDiff ℝ ∞ f)
    (hLp : MemLp f 2 volume) : Tendsto (cutoffLp f hf) atTop (𝓝 (hLp.toLp f)) := by
  apply EulerLpConvergence.tendsto_of_dominated volume (cutoffLp f hf) (hLp.toLp f)
    (cutoffField f) f (cutoffLp_ae f hf) hLp.coeFn_toLp (fun x => ‖f x‖) hLp.norm
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro x
    have he : cutoffField f n x - f x = (cutoff n x - 1) • f x := by
      simp only [cutoffField, sub_smul, one_smul]
    rw [he, norm_smul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (cutoff_sub_one_norm n x) (norm_nonneg _)
  · exact Eventually.of_forall (cutoffField_tendsto f)

theorem cutoffDerivativeLp_tendsto (f : Space → V) (hf : ContDiff ℝ ∞ f)
    (hLp : MemLp f 2 volume) (hDLp : MemLp (fderiv ℝ f) 2 volume) :
    Tendsto (cutoffDerivativeLp f hf) atTop (𝓝 (hDLp.toLp (fderiv ℝ f))) := by
  obtain ⟨M, hM0, hM⟩ := cutoff_derivative_bound
  have hD (n : ℕ) (x : Space) : ‖fderiv ℝ (cutoff n) x‖ ≤ M :=
    (hM n x).trans ((mul_le_mul_of_nonneg_left (cutoffScale_le_one n) hM0).trans_eq (mul_one M))
  apply EulerLpConvergence.tendsto_of_dominated volume (cutoffDerivativeLp f hf)
    (hDLp.toLp (fderiv ℝ f)) (fun n => fderiv ℝ (cutoffField f n)) (fderiv ℝ f)
    (cutoffDerivativeLp_ae f hf) hDLp.coeFn_toLp
    (fun x => ‖fderiv ℝ f x‖ + M * ‖f x‖) (hDLp.norm.add (hLp.norm.const_mul M))
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro x
    rw [cutoffField_fderiv f hf]
    have he : cutoff n x • fderiv ℝ f x + (fderiv ℝ (cutoff n) x).smulRight (f x) - fderiv ℝ f x =
        (cutoff n x - 1) • fderiv ℝ f x + (fderiv ℝ (cutoff n) x).smulRight (f x) := by
      rw [sub_smul, one_smul]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_smul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (cutoff_sub_one_norm n x) (norm_nonneg _)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hD n x) (norm_nonneg _)
  · exact Eventually.of_forall (cutoffField_fderiv_tendsto f hf)

/-- No compact support assumption is needed once the actual field and its actual derivative lie in L². -/
theorem smooth_hasFDerivAt (f : Space → V) (hf : ContDiff ℝ ∞ f)
    (hLp : MemLp f 2 volume) (hDLp : MemLp (fderiv ℝ f) 2 volume) :
    HasFDerivAt (fun a : Space => translation a (hLp.toLp f))
      (derivativeMap volume (hDLp.toLp (fderiv ℝ f))) 0 := by
  apply translation_hasFDerivAt_limit (cutoffLp f hf)
    (fun n => derivativeMap volume (cutoffDerivativeLp f hf n))
    (hLp.toLp f) (derivativeMap volume (hDLp.toLp (fderiv ℝ f)))
  · intro n
    exact compactField_hasFDerivAt _ _ _
  · exact cutoffLp_tendsto f hf hLp
  · exact (EulerLpDerivative.derivativeBundling volume).continuous.continuousAt.tendsto.comp
      (cutoffDerivativeLp_tendsto f hf hLp hDLp)

end EulerLpTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual all-order translation regularity from ordinary square-integrable spatial derivatives. -/

noncomputable section


namespace EulerLpTranslation

open MeasureTheory EulerSmoothLimit EulerLpDerivative Filter
open scoped ContDiff Topology

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem derivativeMap_translation (D : L2Space (Space →L[ℝ] V)) (a : Space) :
    derivativeMap volume (translation a D) =
      (translation a).toContinuousLinearMap.comp (derivativeMap volume D) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [derivativeMap_ae volume (translation a D) v, translation_ae a D,
    translation_ae a (derivativeMap volume D v),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
      (derivativeMap_ae volume D v)] with x hm ht hv hd
  change derivativeMap volume (translation a D) v x = translation a (derivativeMap volume D v) x
  rw [hm, ht, hv, hd]

/-- The hypotheses are ordinary derivatives of a concrete smooth function, not translation-orbit regularity. -/
structure SmoothL2Field (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : Space → V
  smooth : ContDiff ℝ ∞ field
  integrable : ∀ n : ℕ, MemLp (iteratedFDeriv ℝ n field) 2 volume

namespace SmoothL2Field

theorem memLp (A : SmoothL2Field V) : MemLp A.field 2 volume :=
  (A.integrable 0).congr_norm A.smooth.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun _ => norm_iteratedFDeriv_zero))

def toLp (A : SmoothL2Field V) : L2Space V := A.memLp.toLp A.field

theorem toLp_ae (A : SmoothL2Field V) : A.toLp =ᵐ[volume] A.field := A.memLp.coeFn_toLp

def jetLp (A : SmoothL2Field V) (n : ℕ) : L2Space (Space [×n]→L[ℝ] V) :=
  (A.integrable n).toLp (iteratedFDeriv ℝ n A.field)

def derivative (A : SmoothL2Field V) : SmoothL2Field (Space →L[ℝ] V) where
  field := fderiv ℝ A.field
  smooth := A.smooth.fderiv_right (m := ∞) (by simp)
  integrable n := (A.integrable (n+1)).congr_norm
    ((A.smooth.fderiv_right (m := ∞) (by simp)).continuous_iteratedFDeriv ENat.LEInfty.out).aestronglyMeasurable
    (Eventually.of_forall (fun x => norm_iteratedFDeriv_fderiv.symm))

theorem translation_hasFDerivAt (A : SmoothL2Field V) (a : Space) :
    HasFDerivAt (fun b : Space => translation b A.toLp)
      (derivativeMap volume (translation a A.derivative.toLp)) a := by
  rw [derivativeMap_translation]
  exact translation_hasFDerivAt_all A.toLp (derivativeMap volume A.derivative.toLp)
    (smooth_hasFDerivAt A.field A.smooth A.memLp A.derivative.memLp) a

theorem translation_fderiv (A : SmoothL2Field V) :
    fderiv ℝ (fun a : Space => translation a A.toLp) =
      fun a => derivativeBundling volume (translation a A.derivative.toLp) :=
  funext (fun a => (A.translation_hasFDerivAt a).fderiv)

private theorem translation_contDiff_nat_aux (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothL2Field V),
      ContDiff ℝ n (fun a : Space => translation a A.toLp) := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (translation_continuous A.toLp)
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a => (A.translation_hasFDerivAt a).differentiableAt, by simp, ?_⟩
    rw [A.translation_fderiv]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : WithTop ℕ∞))
      (E := L2Space (Space →L[ℝ] V)) (F := Space →L[ℝ] L2Space V)
      (derivativeBundling volume)).comp (ih (Space →L[ℝ] V) A.derivative)

/-- Genuine all-order smoothness of the translation orbit follows from the ordinary spatial L² jets. -/
theorem translation_contDiff (A : SmoothL2Field V) :
    ContDiff ℝ ∞ (fun a : Space => translation a A.toLp) :=
  contDiff_infty.mpr (fun n => translation_contDiff_nat_aux n V A)

theorem norm_jetLp_zero (A : SmoothL2Field V) : ‖A.jetLp 0‖ = ‖A.toLp‖ := by
  simp only [jetLp, toLp, Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (Eventually.of_forall (fun x => norm_iteratedFDeriv_zero))

theorem norm_derivative_jetLp (A : SmoothL2Field V) (n : ℕ) :
    ‖A.derivative.jetLp n‖ = ‖A.jetLp (n+1)‖ := by
  simp only [jetLp, Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (Eventually.of_forall (fun x => norm_iteratedFDeriv_fderiv))

private theorem norm_iteratedFDeriv_translation_aux (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothL2Field V) (a : Space),
      ‖iteratedFDeriv ℝ n (fun b : Space => translation b A.toLp) a‖ ≤ ‖A.jetLp n‖ := by
  induction n with
  | zero =>
    intro V _ _ A a
    rw [norm_iteratedFDeriv_zero, (translation a).norm_map, A.norm_jetLp_zero]
  | succ n ih =>
    intro V _ _ A a
    rw [← norm_iteratedFDeriv_fderiv, A.translation_fderiv]
    have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := Space)
      (F := L2Space (Space →L[ℝ] V)) (G := Space →L[ℝ] L2Space V)
      (derivativeBundling volume)
      (A.derivative.translation_contDiff.contDiffAt (x := a)) (n := n) ENat.LEInfty.out
    exact h.trans ((mul_le_mul_of_nonneg_right
      (derivativeBundling_norm_le_one (P := Space) (V := V) volume) (norm_nonneg _)).trans
      (by simpa only [one_mul, A.norm_derivative_jetLp n] using ih (Space →L[ℝ] V) A.derivative a))

/-- Translation jets are controlled with constant one by the actual ordinary spatial L² jets. -/
theorem norm_iteratedFDeriv_translation_le (A : SmoothL2Field V) (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => translation b A.toLp) a‖ ≤ ‖A.jetLp n‖ :=
  norm_iteratedFDeriv_translation_aux n V A a

end SmoothL2Field

end EulerLpTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact identification of ordinary spatial derivatives with all translation jets in L². -/

noncomputable section


namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory EulerSmoothLimit EulerLpDerivative Filter
open scoped ContDiff Topology

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem jetLp_ae (A : SmoothL2Field V) (n : ℕ) :
    A.jetLp n =ᵐ[volume] iteratedFDeriv ℝ n A.field := (A.integrable n).coeFn_toLp

private theorem iteratedFDeriv_translation_ae_aux (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothL2Field V)
      (a : Space) (v : Fin n → Space),
      iteratedFDeriv ℝ n (fun b : Space => translation b A.toLp) a v =ᵐ[volume]
        fun x => iteratedFDeriv ℝ n A.field (x+a) v := by
  induction n with
  | zero =>
    intro V _ _ A a v
    simp only [iteratedFDeriv_zero_apply]
    filter_upwards [translation_ae a A.toLp,
      (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
        A.toLp_ae] with x ht hf
    exact ht.trans hf
  | succ n ih =>
    intro V _ _ A a v
    have he : iteratedFDeriv ℝ (n+1) (fun b : Space => translation b A.toLp) a v =
        derivativeMap volume
          (iteratedFDeriv ℝ n (fun b : Space => translation b A.derivative.toLp) a (Fin.init v))
          (v (Fin.last n)) := by
      rw [iteratedFDeriv_succ_apply_right, A.translation_fderiv]
      change (iteratedFDeriv ℝ n
        ((derivativeBundling (P := Space) (V := V) volume) ∘
          fun b : Space => translation b A.derivative.toLp) a (Fin.init v)) (v (Fin.last n)) = _
      rw [(derivativeBundling (P := Space) (V := V) volume).iteratedFDeriv_comp_left
        (A.derivative.translation_contDiff.contDiffAt (x := a)) ENat.LEInfty.out]
      rfl
    rw [he]
    filter_upwards [derivativeMap_ae volume
      (iteratedFDeriv ℝ n (fun b : Space => translation b A.derivative.toLp) a (Fin.init v))
      (v (Fin.last n)), ih (Space →L[ℝ] V) A.derivative a (Fin.init v)] with x hm hi
    rw [hm, hi]
    exact (iteratedFDeriv_succ_apply_right (f := A.field) (x := x+a) v).symm

theorem iteratedFDeriv_translation_ae (A : SmoothL2Field V) (n : ℕ)
    (a : Space) (v : Fin n → Space) :
    iteratedFDeriv ℝ n (fun b : Space => translation b A.toLp) a v =ᵐ[volume]
      fun x => iteratedFDeriv ℝ n A.field (x+a) v :=
  iteratedFDeriv_translation_ae_aux n V A a v

/-- The entire parameter derivative tensor is a bounded linear image of the actual spatial L² tensor. -/
theorem iteratedFDeriv_translation_eq (A : SmoothL2Field V) (n : ℕ) (a : Space) :
    iteratedFDeriv ℝ n (fun b : Space => translation b A.toLp) a =
      multilinearBundling (P := Space) (V := V) volume n (translation a (A.jetLp n)) := by
  apply ContinuousMultilinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [A.iteratedFDeriv_translation_ae n a v,
    multilinearBundling_ae volume n (translation a (A.jetLp n)) v,
    translation_ae a (A.jetLp n),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
      (A.jetLp_ae n)] with x hd hm ht hj
  rw [hd, hm, ht, hj]

end EulerLpTranslation.SmoothL2Field
end
end EulerChunkUnit


