-- Prove2me | Definitions.hex_fd.hex_e1.Def_EulerChunk3641_018da
-- name    : EulerChunk3641_018da
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:40:06.264955+00:00
-- url     : https://prove2.me/theorems/fde1f32a-0cef-58f5-bdcf-4dc67fec1a5b
-- title:
--   EulerChunk3641_018da
-- statement:
--   EulerChunk3641_018da-REPAIRED is the next chunk of the Euler equation development (POST-SEQUENCE row111, order idx127, pred 018cb row110), importing the published server module Def_EulerChunk3641_018cb FIRST (L1 SERVER-module rule; PUBLISHED run492 2nd poll, job 627ff2fd, tid 8010ce5f, server sha 73c7b2cd), then Mathlib.Analysis.Calculus.FDeriv.Partial (header-repair: home of hasStrictFDerivAt_uncurry_coprod, not transitively provided via 018cb chain; sole-L1 bytes FAILED EXIT1). It carries EulerChunkUnit sections preserved verbatim from the canonical chunk_018da modulo imports (126 canonical imports stripped, body byte-identical from first section EulerChunkUnit). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018cb; FULL expanded guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate492 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_018da (6.2s) WALL 7.47s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (wave2/euler-chunk/sandbox, file byte-identical to staged successor, sha asserted), FULL64 recomputed fresh == keeper metadata handoffs/euler/018da-successor/metadata.json. NEVER post sole-L1 5ae53515 bytes.

import Definitions.hex_80.hex_10.Def_EulerChunk3641_018cb
import Mathlib.Analysis.Calculus.FDeriv.Partial

section EulerChunkUnit

/-! The compact initial velocity in the manuscript is constructed using
the fixed factorial-bounded outer cutoff and the actual curl potential. -/

noncomputable section

namespace EulerBaseDatum

open Set Filter ContinuousLinearMap MeasureTheory EulerSmoothLimit EulerVectorCalculus
  EulerSpatialCutoffs EulerGevrey EulerGevreyFunctions EulerLpTranslation EulerMeanSolenoidal
open scoped ContDiff Topology

def potential (L : Space →L[ℝ] Space) (i : Fin 3) (x : Space) : ℝ :=
  outerCutoff x*linearPotential L i x

theorem potential_smooth (L : Space →L[ℝ] Space) (i : Fin 3) :
    ContDiff ℝ ∞ (potential L i) :=
  outerCutoff_contDiff.mul (contDiff_linearPotential L i)

theorem potential_support (L : Space →L[ℝ] Space) (i : Fin 3) :
    tsupport (potential L i) ⊆ Metric.closedBall (0 : Space) 2 :=
  tsupport_mul_subset_left.trans outerCutoff_support

def velocity (L : Space →L[ℝ] Space) : Space → Space := curl (potential L)

theorem velocity_smooth (L : Space →L[ℝ] Space) : ContDiff ℝ ∞ (velocity L) :=
  contDiff_curl (potential L) (potential_smooth L)

theorem velocity_support (L : Space →L[ℝ] Space) :
    tsupport (velocity L) ⊆ Metric.closedBall (0 : Space) 2 :=
  tsupport_curl_subset (potential L) _ Metric.isClosed_closedBall (potential_support L)

theorem velocity_compact (L : Space →L[ℝ] Space) : HasCompactSupport (velocity L) :=
  (isCompact_closedBall (0 : Space) 2).of_isClosed_subset
    (isClosed_tsupport _) (velocity_support L)

theorem velocity_divergence (L : Space →L[ℝ] Space) (x : Space) :
    divergence (velocity L) x=0 := divergence_curl (potential L) (potential_smooth L) x

theorem velocity_odd (L : Space →L[ℝ] Space) (x : Space) : velocity L (-x)= -velocity L x := by
  apply odd_curl_of_even (potential L) (fun i => (potential_smooth L i).differentiable (by simp))
  intro i y
  simp only [potential,outerCutoff_even,linearPotential_even]

theorem velocity_plateau (L : Space →L[ℝ] Space) (hL : LinearMap.trace ℝ Space L.toLinearMap=0)
    (x : Space) (hx : ‖x‖ < 1) : velocity L x=L x := by
  have he (i : Fin 3) : potential L i =ᶠ[𝓝 x] linearPotential L i := by
    have hx' : x ∈ Metric.ball (0 : Space) 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    have hy' : ‖y‖ ≤ 1 := (by simpa only [Metric.mem_ball,dist_zero_right] using hy : ‖y‖ < 1).le
    simp only [potential,outerCutoff_one y hy',one_mul]
  exact (curl_congr_nhds _ _ x he).trans (curl_linearPotential_of_trace_zero L hL x)

theorem velocity_fderiv_plateau (L : Space →L[ℝ] Space)
    (hL : LinearMap.trace ℝ Space L.toLinearMap=0) (x : Space) (hx : ‖x‖ < 1) :
    fderiv ℝ (velocity L) x=L := by
  have he : velocity L =ᶠ[𝓝 x] (L : Space → Space) := by
    have hx' : x ∈ Metric.ball (0 : Space) 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    exact velocity_plateau L hL y (by simpa only [Metric.mem_ball,dist_zero_right] using hy)
  exact he.fderiv_eq.trans L.fderiv

def field (L : Space →L[ℝ] Space) : SmoothL2Field Space where
  field := velocity L
  smooth := velocity_smooth L
  integrable n := ((velocity_smooth L).continuous_iteratedFDeriv (m := n) ENat.LEInfty.out).memLp_of_hasCompactSupport
    ((velocity_compact L).iteratedFDeriv n)

theorem velocity_memLp (L : Space →L[ℝ] Space) : MemLp (velocity L) 2 volume :=
  (velocity_smooth L).continuous.memLp_of_hasCompactSupport (velocity_compact L)

theorem field_solenoidal (L : Space →L[ℝ] Space) :
    (velocity_memLp L).toLp (velocity L) ∈ solenoidalSpace :=
  smooth_mem_solenoidal (velocity L) (velocity_smooth L) (velocity_memLp L) (velocity_divergence L)

def linear (β : ℝ) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1+β • EuclideanSpace.single 2 1)

@[simp] theorem linear_apply (β : ℝ) (x : Space) :
    linear β x=x 1 • (EuclideanSpace.single 0 1+β • EuclideanSpace.single 2 1) := rfl

theorem linear_trace (β : ℝ) : LinearMap.trace ℝ Space (linear β).toLinearMap=0 := by
  rw [← coordinateTrace_eq_linearTrace]
  simp [coordinateTrace,Fin.sum_univ_three,linear_apply,PiLp.smul_apply]

theorem linear_norm (β : ℝ) : ‖linear β‖ ≤ 1+|β| := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  rw [linear_apply,norm_smul,Real.norm_eq_abs]
  have hv : ‖(EuclideanSpace.single 0 1 : Space)+β • EuclideanSpace.single 2 1‖ ≤ 1+|β| := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    simp
  exact (mul_le_mul (PiLp.norm_apply_le x 1) hv (norm_nonneg _) (norm_nonneg x)).trans_eq (mul_comm _ _)

theorem linear_q (β : ℝ) :
    linear β (EuclideanSpace.single 1 1)=EuclideanSpace.single 0 1+β • EuclideanSpace.single 2 1 := by
  simp [linear_apply]

end EulerBaseDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Smooth substitution of a continuous path into a smooth coefficient field

The derivative is the actual pointwise derivative multiplier.  A uniform
second-derivative remainder proves Fréchet differentiability in the path
sup norm, and iteration gives smoothness at every order.
-/

noncomputable section

open scoped ContDiff BoundedContinuousFunction Topology

namespace EulerMeanCoefficients.SmoothCoefficientPath

open EulerSmoothLimit EulerContinuousTimeIntegral EulerContinuousPathCalculus

universe u v

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (Space [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (Space [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (Space →ᵇ (Space [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (Space →ᵇ (Space [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup C(K, Space →ᵇ (Space [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ C(K, Space →ᵇ (Space [×n]→L[ℝ] V)) := inferInstance

def superposition (A : SmoothCoefficientPath K V) (u : C(K, Space)) : C(K,V) where
  toFun t := A.field t (u t)
  continuous_toFun := by fun_prop

@[simp] theorem superposition_apply (A : SmoothCoefficientPath K V)
    (u : C(K,Space)) (t : K) : A.superposition u t = A.field t (u t) := rfl

def superpositionDerivative (A : SmoothCoefficientPath K V) (u : C(K,Space)) :
    C(K,Space) →L[ℝ] C(K,V) :=
  EulerContinuousTimeIntegral.multiplier (A.derivative.superposition u)

theorem superpositionDerivative_apply (A : SmoothCoefficientPath K V)
    (u h : C(K,Space)) (t : K) :
    A.superpositionDerivative u h t = fderiv ℝ (A.field t : Space → V) (u t) (h t) := by
  change A.derivativeField t (u t) (h t) = _
  rw [A.derivativeField_eq]

theorem superposition_taylor_bound (A : SmoothCoefficientPath K V)
    (u v : C(K,Space)) :
    ‖A.superposition v - A.superposition u - A.superpositionDerivative u (v-u)‖ ≤
      ‖A.jet 2‖ * ‖v-u‖^2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖A.field t (v t) - A.field t (u t) - A.superpositionDerivative u (v-u) t‖ ≤ _
  rw [A.superpositionDerivative_apply]
  have h₂ (x : Space) : ‖fderiv ℝ (fderiv ℝ (A.field t : Space → V)) x‖ ≤ ‖A.jet 2‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, ← A.jet_eq]
    exact ((A.jet 2 t).norm_coe_le_norm x).trans ((A.jet 2).norm_coe_le_norm t)
  have h := EulerMeanBoundary.norm_linearization_remainder_le
    (A.field t : Space → V) (A.smooth t) ‖A.jet 2‖ (norm_nonneg _) h₂ (u t) (v t-u t)
  have he : u t + (v t-u t) = v t := by abel
  rw [he] at h
  have hv : ‖v t-u t‖ ≤ ‖v-u‖ := (v-u).norm_coe_le_norm t
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hv 2) (norm_nonneg _))

theorem superposition_hasFDerivAt (A : SmoothCoefficientPath K V) (u : C(K,Space)) :
    HasFDerivAt A.superposition (A.superpositionDerivative u) u := by
  apply hasFDerivAt_iff_tendsto.mpr
  apply squeeze_zero
    (fun v => mul_nonneg (inv_nonneg.mpr (norm_nonneg (v-u))) (norm_nonneg _))
    (g := fun v : C(K,Space) => ‖A.jet 2‖ * ‖v-u‖)
  · intro v
    calc
      _ ≤ ‖v-u‖⁻¹ * (‖A.jet 2‖ * ‖v-u‖^2) :=
        mul_le_mul_of_nonneg_left (A.superposition_taylor_bound u v)
          (inv_nonneg.mpr (norm_nonneg _))
      _ = _ := by
        by_cases h : ‖v-u‖ = 0
        · simp only [h, inv_zero, zero_mul, mul_zero]
        · field_simp
  · have hc : Continuous (fun v : C(K,Space) => ‖A.jet 2‖ * ‖v-u‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto u

theorem superposition_fderiv (A : SmoothCoefficientPath K V) :
    fderiv ℝ A.superposition = A.superpositionDerivative :=
  funext (fun u => (A.superposition_hasFDerivAt u).fderiv)

private theorem superposition_contDiff_nat (n : ℕ) :
    ∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (A : SmoothCoefficientPath K V), ContDiff ℝ n A.superposition := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun u => (A.superposition_hasFDerivAt u).continuousAt))
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun u => (A.superposition_hasFDerivAt u).differentiableAt, by simp, ?_⟩
    rw [A.superposition_fderiv]
    exact contDiff_multiplier A.derivative.superposition
      (ih (Space →L[ℝ] V) A.derivative)

theorem superposition_contDiff (A : SmoothCoefficientPath K V) :
    ContDiff ℝ ∞ A.superposition :=
  contDiff_infty.mpr (fun n => superposition_contDiff_nat n V A)

end EulerMeanCoefficients.SmoothCoefficientPath
end
end EulerChunkUnit

section EulerChunkUnit

/-! Smooth bounded fields on a general real normed domain, with actual
spatial jets continuous in the uniform time-path norm. This extends the
ordinary-space coefficient interface to the lifted four-dimensional flow. -/

noncomputable section

open scoped ContDiff BoundedContinuousFunction

universe u

structure SmoothTimeField (K E V : Type u) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : C(K, E →ᵇ V)
  smooth : ∀ t, ContDiff ℝ ∞ (field t : E → V)
  jet : (n : ℕ) → C(K, E →ᵇ (E [×n]→L[ℝ] V))
  jet_eq : ∀ n t x, jet n t x = iteratedFDeriv ℝ n (field t : E → V) x

namespace SmoothTimeField

variable {K E V W : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private local instance : NormedAddCommGroup (E →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (E →ᵇ V) := inferInstance
private local instance : NormedAddCommGroup (E →ᵇ W) := inferInstance
private local instance : NormedSpace ℝ (E →ᵇ W) := inferInstance
private local instance : NormedAddCommGroup (E →ᵇ (E →L[ℝ] V)) := inferInstance
private local instance : NormedSpace ℝ (E →ᵇ (E →L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

def mapPath (L : V →L[ℝ] W) : C(K,E →ᵇ V) →L[ℝ] C(K,E →ᵇ W) :=
  (L.compLeftContinuousBounded E).compLeftContinuous ℝ K

def derivativeField (A : SmoothTimeField K E V) : C(K,E →ᵇ (E →L[ℝ] V)) :=
  mapPath (continuousMultilinearCurryFin1 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap
    (A.jet 1)

theorem derivativeField_eq (A : SmoothTimeField K E V) (t : K) (x : E) :
    A.derivativeField t x = fderiv ℝ (A.field t : E → V) x := by
  change continuousMultilinearCurryFin1 ℝ E V (A.jet 1 t x) = _
  rw [A.jet_eq]
  apply ContinuousLinearMap.ext
  intro a
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  simp

def derivativeJet (A : SmoothTimeField K E V) (n : ℕ) :
    C(K,E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] V))) :=
  mapPath (K := K) (V := E [×(n+1)]→L[ℝ] V) (W := E [×n]→L[ℝ] (E →L[ℝ] V))
    (continuousMultilinearCurryRightEquiv' ℝ n E V).toContinuousLinearEquiv.toContinuousLinearMap
    (A.jet (n+1))

theorem derivativeJet_eq (A : SmoothTimeField K E V) (n : ℕ) (t : K) (x : E) :
    A.derivativeJet n t x = iteratedFDeriv ℝ n (fderiv ℝ (A.field t : E → V)) x := by
  change continuousMultilinearCurryRightEquiv' ℝ n E V (A.jet (n+1) t x) = _
  rw [A.jet_eq, iteratedFDeriv_succ_eq_comp_right]
  exact (continuousMultilinearCurryRightEquiv' ℝ n E V).apply_symm_apply _

def derivative (A : SmoothTimeField K E V) : SmoothTimeField K E (E →L[ℝ] V) where
  field := A.derivativeField
  smooth t := by
    have he : (A.derivativeField t : E → E →L[ℝ] V) = fderiv ℝ (A.field t : E → V) :=
      funext (A.derivativeField_eq t)
    rw [he]
    exact (A.smooth t).fderiv_right (m := ∞) (by simp)
  jet := A.derivativeJet
  jet_eq n t x := by
    have he : (A.derivativeField t : E → E →L[ℝ] V) = fderiv ℝ (A.field t : E → V) :=
      funext (A.derivativeField_eq t)
    rw [he]
    exact A.derivativeJet_eq n t x

end SmoothTimeField

namespace EulerMeanCoefficients.SmoothCoefficientPath

open EulerSmoothLimit

def toSmoothTimeField {K V : Type} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothCoefficientPath K V) :
    SmoothTimeField K Space V :=
  ⟨A.field, A.smooth, A.jet, A.jet_eq⟩

@[simp] theorem toSmoothTimeField_field {K V : Type} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothCoefficientPath K V) :
    A.toSmoothTimeField.field = A.field := rfl

end EulerMeanCoefficients.SmoothCoefficientPath
end
end EulerChunkUnit

section EulerChunkUnit

/-! The ordinary three-dimensional coefficient interface is a literal
restriction of the generic smooth time-field interface. -/

noncomputable section

namespace SmoothTimeField

open EulerSmoothLimit EulerMeanCoefficients

variable {K V : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def toSmoothCoefficientPath (A : SmoothTimeField K Space V) : SmoothCoefficientPath K V :=
  ⟨A.field,A.smooth,A.jet,A.jet_eq⟩

@[simp] theorem toSmoothCoefficientPath_field (A : SmoothTimeField K Space V) :
    A.toSmoothCoefficientPath.field = A.field := rfl

@[simp] theorem toSmoothCoefficientPath_jet (A : SmoothTimeField K Space V) (n : ℕ) :
    A.toSmoothCoefficientPath.jet n = A.jet n := rfl

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Smooth substitution of a continuous path into a smooth coefficient field

The derivative is the actual pointwise derivative multiplier.  A uniform
second-derivative remainder proves Fréchet differentiability in the path
sup norm, and iteration gives smoothness at every order.
-/

noncomputable section


open scoped ContDiff BoundedContinuousFunction Topology

namespace SmoothTimeField

open EulerContinuousTimeIntegral EulerContinuousPathCalculus

universe u

variable {K E : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup C(K, E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ C(K, E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

omit [TopologicalSpace K] [CompactSpace K] in
private theorem quadratic_taylor_bound
    (f : E → V) (hf : ContDiff ℝ ∞ f) (M : ℝ) (hM : 0 ≤ M)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x v : E) :
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ M * ‖v‖ ^ 2 := by
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hdifference (y : E) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y-x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (s := Set.univ) (fun z _ => hdf z) (fun z _ => hD₂ z)
      (convex_univ : Convex ℝ (Set.univ : Set E)) (Set.mem_univ x) (Set.mem_univ y)
  have hbound (y : E) (hy : y ∈ Metric.closedBall x ‖v‖) :
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖v‖ := by
    exact (hdifference y).trans (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,
      dist_eq_norm] using hy) hM)
  have H := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := f) (s := Metric.closedBall x ‖v‖) (C := M * ‖v‖)
    (φ := fderiv ℝ f x) (x := x) (y := x+v)
    (fun y _ => (hf.differentiable (by simp)) y) hbound (convex_closedBall x ‖v‖)
    (by simp) (by simp [dist_eq_norm])
  simpa only [add_sub_cancel_left, pow_two, mul_assoc] using H

def superposition (A : SmoothTimeField K E V) (u : C(K, E)) : C(K,V) where
  toFun t := A.field t (u t)
  continuous_toFun := by fun_prop

@[simp] theorem superposition_apply (A : SmoothTimeField K E V)
    (u : C(K,E)) (t : K) : A.superposition u t = A.field t (u t) := rfl

def superpositionDerivative (A : SmoothTimeField K E V) (u : C(K,E)) :
    C(K,E) →L[ℝ] C(K,V) :=
  EulerContinuousTimeIntegral.multiplier (A.derivative.superposition u)

theorem superpositionDerivative_apply (A : SmoothTimeField K E V)
    (u h : C(K,E)) (t : K) :
    A.superpositionDerivative u h t = fderiv ℝ (A.field t : E → V) (u t) (h t) := by
  change A.derivativeField t (u t) (h t) = _
  rw [A.derivativeField_eq]

theorem superposition_taylor_bound (A : SmoothTimeField K E V)
    (u v : C(K,E)) :
    ‖A.superposition v - A.superposition u - A.superpositionDerivative u (v-u)‖ ≤
      ‖A.jet 2‖ * ‖v-u‖^2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖A.field t (v t) - A.field t (u t) - A.superpositionDerivative u (v-u) t‖ ≤ _
  rw [A.superpositionDerivative_apply]
  have h₂ (x : E) : ‖fderiv ℝ (fderiv ℝ (A.field t : E → V)) x‖ ≤ ‖A.jet 2‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, ← A.jet_eq]
    exact ((A.jet 2 t).norm_coe_le_norm x).trans ((A.jet 2).norm_coe_le_norm t)
  have h := quadratic_taylor_bound
    (A.field t : E → V) (A.smooth t) ‖A.jet 2‖ (norm_nonneg _) h₂ (u t) (v t-u t)
  have he : u t + (v t-u t) = v t := by abel
  rw [he] at h
  have hv : ‖v t-u t‖ ≤ ‖v-u‖ := (v-u).norm_coe_le_norm t
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hv 2) (norm_nonneg _))

theorem superposition_hasFDerivAt (A : SmoothTimeField K E V) (u : C(K,E)) :
    HasFDerivAt A.superposition (A.superpositionDerivative u) u := by
  apply hasFDerivAt_iff_tendsto.mpr
  apply squeeze_zero
    (fun v => mul_nonneg (inv_nonneg.mpr (norm_nonneg (v-u))) (norm_nonneg _))
    (g := fun v : C(K,E) => ‖A.jet 2‖ * ‖v-u‖)
  · intro v
    calc
      _ ≤ ‖v-u‖⁻¹ * (‖A.jet 2‖ * ‖v-u‖^2) :=
        mul_le_mul_of_nonneg_left (A.superposition_taylor_bound u v)
          (inv_nonneg.mpr (norm_nonneg _))
      _ = _ := by
        by_cases h : ‖v-u‖ = 0
        · simp only [h, inv_zero, zero_mul, mul_zero]
        · field_simp
  · have hc : Continuous (fun v : C(K,E) => ‖A.jet 2‖ * ‖v-u‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto u

theorem superposition_fderiv (A : SmoothTimeField K E V) :
    fderiv ℝ A.superposition = A.superpositionDerivative :=
  funext (fun u => (A.superposition_hasFDerivAt u).fderiv)

private theorem superposition_contDiff_nat (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (A : SmoothTimeField K E V), ContDiff ℝ n A.superposition := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun u => (A.superposition_hasFDerivAt u).continuousAt))
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun u => (A.superposition_hasFDerivAt u).differentiableAt, by simp, ?_⟩
    rw [A.superposition_fderiv]
    exact contDiff_multiplier A.derivative.superposition
      (ih (E →L[ℝ] V) A.derivative)

theorem superposition_contDiff (A : SmoothTimeField K E V) :
    ContDiff ℝ ∞ A.superposition :=
  contDiff_infty.mpr (fun n => superposition_contDiff_nat n V A)

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual time derivatives and the genuine spatial jets give joint C¹
regularity on the interior of the time interval. -/

noncomputable section


open scoped ContDiff Topology BoundedContinuousFunction

namespace SmoothTimeField

open Set Filter EulerVolterraConvolution

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E V)

def realField (t : ℝ) (x : E) : V := extendPath T hT A.field t x

@[simp] theorem realField_apply (t : Icc (0 : ℝ) T) (x : E) :
    A.realField T hT t x = A.field t x := by
  simp only [realField, extendPath, projIcc_of_mem hT t.property]

theorem realField_joint_continuous : Continuous (Function.uncurry (A.realField T hT)) := by
  have hc := extendPath_continuous T hT A.field
  change Continuous (fun p : ℝ × E => extendPath T hT A.field p.1 p.2)
  fun_prop

def TimeDerivative : Prop := ∀ t : Icc (0 : ℝ) T, ∀ x : E,
  HasDerivWithinAt (fun s => A.realField T hT s x) (A₁.field t x) (Icc (0 : ℝ) T) t

def jointDerivative (t : ℝ) (x : E) : (ℝ × E) →L[ℝ] V :=
  (ContinuousLinearMap.toSpanSingleton ℝ (A₁.realField T hT t x)).coprod
    (A.derivative.realField T hT t x)

theorem jointDerivative_continuous :
    Continuous (Function.uncurry (jointDerivative T hT A A₁)) := by
  have h₁ : Continuous (fun p : ℝ × E =>
      ContinuousLinearMap.toSpanSingleton ℝ (A₁.realField T hT p.1 p.2)) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ V).continuous.comp
      (A₁.realField_joint_continuous T hT)
  exact h₁.continuousLinearMapCoprod (A.derivative.realField_joint_continuous T hT)

theorem realField_hasFDerivAt (htime : TimeDerivative T hT A A₁)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    HasFDerivAt (Function.uncurry (A.realField T hT)) (jointDerivative T hT A A₁ t x) (t,x) := by
  have hloc : ∀ᶠ p : ℝ × E in 𝓝 (t,x), p.1 ∈ Ioo 0 T :=
    (continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)
  apply HasStrictFDerivAt.hasFDerivAt
  apply hasStrictFDerivAt_uncurry_coprod
    (f := A.realField T hT) (u := (t,x))
    (f₁ := fun s y => ContinuousLinearMap.toSpanSingleton ℝ (A₁.realField T hT s y))
    (f₂ := A.derivative.realField T hT)
  · filter_upwards [hloc] with p hp
    have hd := (htime ⟨p.1,hp.1.le,hp.2.le⟩ p.2).hasDerivAt (Icc_mem_nhds hp.1 hp.2)
    change HasFDerivAt (fun s => A.realField T hT s p.2)
      (ContinuousLinearMap.toSpanSingleton ℝ (A₁.realField T hT p.1 p.2)) p.1
    simpa only [realField, extendPath, projIcc_of_mem hT ⟨hp.1.le,hp.2.le⟩]
      using hd.hasFDerivAt
  · apply Eventually.of_forall
    intro p
    change HasFDerivAt (A.field (projIcc 0 T hT p.1) : E → V)
      (A.derivativeField (projIcc 0 T hT p.1) p.2) p.2
    rw [A.derivativeField_eq]
    have hd := ((A.smooth (projIcc 0 T hT p.1)).differentiable (by simp) p.2).hasFDerivAt
    exact hd
  · exact ((ContinuousLinearMap.toSpanSingletonLIE ℝ V).continuous.comp
      (A₁.realField_joint_continuous T hT)).continuousAt
  · exact (A.derivative.realField_joint_continuous T hT).continuousAt

theorem realField_contDiffAt_one (htime : TimeDerivative T hT A A₁)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    ContDiffAt ℝ 1 (Function.uncurry (A.realField T hT)) (t,x) := by
  rw [contDiffAt_one_iff]
  refine ⟨Function.uncurry (jointDerivative T hT A A₁),
    {p : ℝ × E | p.1 ∈ Ioo 0 T}, ?_,
    (jointDerivative_continuous T hT A A₁).continuousOn, ?_⟩
  · exact (continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)
  · intro p hp
    exact realField_hasFDerivAt T hT A A₁ htime p.1 hp p.2

end SmoothTimeField
end
end EulerChunkUnit


