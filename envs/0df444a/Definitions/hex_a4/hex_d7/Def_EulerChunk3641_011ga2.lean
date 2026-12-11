-- Prove2me | Definitions.hex_a4.hex_d7.Def_EulerChunk3641_011ga2
-- name    : EulerChunk3641_011ga2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:30:17.66546+00:00
-- url     : https://prove2.me/theorems/a4d721a6-23a2-510b-be7e-83020ec8125f
-- title:
--   EulerChunk3641_011ga2
-- statement:
--   EulerChunk3641_011ga2 following gate145 restage of staged handoff handoffs/euler/011ga2/chunk_011ga2.lean (body-identical to handoffs/euler/011ga/chunk_011ga.lean after import block). Euler chunk 011ga continuing the EulerChunk3641 sequence in POST-SEQUENCE order; predecessor EulerChunk3641_011fb2 now published (job b0ff832d PUBLISHED tid fbe7462b-9710-56c0-ba68-659dfc709005), L1 import re-pointed to Definitions.Def_EulerChunk3641_011fb2. Own rebuild EXIT0 under Lean v4.33.1 (3840 jobs).
-- source:
--   Local v4.33.1 port; see handoffs/euler/011ga2/chunk_011ga2.lean (gate run145).

import Definitions.hex_fb.hex_e7.Def_EulerChunk3641_011fb2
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

/-!
# The mean displacement form with its initial boundary operator

The operator is constructed as `I - J* H J + R* C R`, where `J` is the
actual displacement primitive and `R` its initial trace.  The boundary lower
bound is required only on the trace image, as in the source's solenoidal space.
-/

noncomputable section

namespace EulerMeanVariationalOperator

open InnerProductSpace ContinuousLinearMap EulerCoerciveProjection
  EulerTransverseVariationalInverse

variable {V W X : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The actual bounded operator representing kinetic, potential, and boundary terms. -/
def meanOperator (J : V →L[ℝ] W) (R : V →L[ℝ] X)
    (H : W →L[ℝ] W) (C : X →L[ℝ] X) : V →L[ℝ] V :=
  dirichletOperator J H + R.adjoint.comp (C.comp R)

/-- The constructed operator has exactly the intended bilinear form. -/
theorem meanOperator_inner (J : V →L[ℝ] W) (R : V →L[ℝ] X)
    (H : W →L[ℝ] W) (C : X →L[ℝ] X) (u v : V) :
    ⟪meanOperator J R H C u, v⟫_ℝ =
      ⟪u, v⟫_ℝ-⟪H (J u), J v⟫_ℝ+⟪C (R u), R v⟫_ℝ := by
  simp only [meanOperator, add_apply, inner_add_left, comp_apply,
    adjoint_inner_left, dirichletOperator_inner]

variable (J : V →L[ℝ] W) (R : V →L[ℝ] X)
  (H : W →L[ℝ] W) (C : X →L[ℝ] X)
  (P Q K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
  (hJ : ∀ u, ‖J u‖^2 ≤ P*‖u‖^2)
  (hR : ∀ u, ‖R u‖^2 ≤ Q*‖u‖^2)
  (hH : ∀ w, ⟪H w, w⟫_ℝ ≤ K*‖w‖^2)
  (hC : ∀ u, -B*‖R u‖^2 ≤ ⟪C (R u), R u⟫_ℝ)
  (hsmall : K*P+B*Q ≤ 1/2)

include hK hB hJ hR hH hC hsmall in
/-- The source's two time estimates and coefficient bounds prove coercivity. -/
theorem meanOperator_coercive (u : V) :
    (1/2 : ℝ)*‖u‖^2 ≤ ⟪meanOperator J R H C u, u⟫_ℝ := by
  rw [meanOperator_inner, real_inner_self_eq_norm_sq]
  have hj := mul_le_mul_of_nonneg_left (hJ u) hK
  have hr := mul_le_mul_of_nonneg_left (hR u) hB
  have hs := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖u‖)
  nlinarith only [hH (J u), hC u, hj, hr, hs]

/-- The forcing-to-derivative map constructed from the coercive mean form. -/
def meanSolver : W →L[ℝ] V :=
  (coerciveInverse (meanOperator J R H C) (1/2) (by norm_num)
    (meanOperator_coercive J R H C P Q K B hK hB hJ hR hH hC hsmall)).comp (-J.adjoint)

/-- The actual weak equation follows from the constructed inverse. -/
theorem meanSolver_weak (f : W) (v : V) :
    let u := meanSolver J R H C P Q K B hK hB hJ hR hH hC hsmall f
    ⟪u, v⟫_ℝ-⟪H (J u), J v⟫_ℝ+⟪C (R u), R v⟫_ℝ = -⟪f, J v⟫_ℝ := by
  dsimp only
  rw [← meanOperator_inner]
  change ⟪meanOperator J R H C
    (coerciveInverse (meanOperator J R H C) (1/2) (by norm_num)
      (meanOperator_coercive J R H C P Q K B hK hB hJ hR hH hC hsmall) (-J.adjoint f)), v⟫_ℝ = _
  rw [operator_inverse_apply, inner_neg_left, adjoint_inner_left]

/-- Uniqueness holds in the same actual Hilbert displacement space. -/
theorem meanSolver_unique (f : W) (u : V)
    (hu : ∀ v, ⟪u, v⟫_ℝ-⟪H (J u), J v⟫_ℝ+⟪C (R u), R v⟫_ℝ = -⟪f, J v⟫_ℝ) :
    u = meanSolver J R H C P Q K B hK hB hJ hR hH hC hsmall f := by
  apply (coerciveEquiv (meanOperator J R H C) (1/2) (by norm_num)
    (meanOperator_coercive J R H C P Q K B hK hB hJ hR hH hC hsmall)).injective
  simp only [coerciveEquiv_apply]
  apply ext_inner_right ℝ
  intro v
  rw [meanOperator_inner, hu, meanOperator_inner,
    meanSolver_weak J R H C P Q K B hK hB hJ hR hH hC hsmall]

/-- The derivative bound is polynomial in the primitive norm. -/
theorem meanSolver_norm (f : W) :
    ‖meanSolver J R H C P Q K B hK hB hJ hR hH hC hsmall f‖ ≤ 2*‖J‖*‖f‖ := by
  have hi := coerciveInverse_apply_norm_le (meanOperator J R H C) (1/2) (by norm_num)
    (meanOperator_coercive J R H C P Q K B hK hB hJ hR hH hC hsmall) (-J.adjoint f)
  change ‖meanSolver J R H C P Q K B hK hB hJ hR hH hC hsmall f‖ ≤ _ at hi
  have ha := J.adjoint.le_opNorm f
  simp only [norm_neg, inv_div, div_one, LinearIsometryEquiv.norm_map] at hi ha
  calc
    _ ≤ 2*‖J.adjoint f‖ := hi
    _ ≤ 2*(‖J‖*‖f‖) := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ = 2*‖J‖*‖f‖ := by ring

include hK hB hJ hR hH hC hsmall in
/-- Existence and uniqueness are conclusions, with no solution or inverse hypothesis. -/
theorem existsUnique_mean_solution (f : W) :
    ∃! u : V, ∀ v,
      ⟪u, v⟫_ℝ-⟪H (J u), J v⟫_ℝ+⟪C (R u), R v⟫_ℝ = -⟪f, J v⟫_ℝ :=
  ⟨meanSolver J R H C P Q K B hK hB hJ hR hH hC hsmall f,
    meanSolver_weak J R H C P Q K B hK hB hJ hR hH hC hsmall f,
    fun u hu => meanSolver_unique J R H C P Q K B hK hB hJ hR hH hC hsmall f u hu⟩

end EulerMeanVariationalOperator
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# A genuine mean time-variational inverse on ordinary spatial L²

The Hilbert variable is the time derivative of the physical displacement η.
Terminal integration constructs η, and the closed constraints require
`FInv(t) η(t)` to be an actual ordinary-space solenoidal field at every time.
The exact initial form is `M0 + L A`, not a replacement boundary condition.

The lower bound for this given boundary operator on solenoidal fields remains
an explicit input.  In the source it must be proved from the concrete cutoff
operator and harmonic localization.  This file does not claim that step, the
strong interior equation, or the initial derivative boundary identity.  The
recovered `z=FInv η` is continuous here; its H¹ regularity additionally uses the
source's C¹-in-time inverse deformation.
-/

noncomputable section


namespace EulerMeanVariationalInverse

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerMeanSolenoidal
  EulerTransverseVariationalInverse

/-- Derivatives whose actual terminal primitives obey the solenoidal label constraint. -/
def meanDerivatives (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) : Submodule ℝ (TimeLp T L2) where
  carrier := {u | ∀ t, FInv t (terminalPrimitive T hT u t) ∈ solenoidalSpace}
  zero_mem' := by
    intro t
    simp only [map_zero, ContinuousMap.zero_apply, Submodule.zero_mem]
  add_mem' := by
    intro u v hu hv t
    simpa only [map_add, ContinuousMap.add_apply] using solenoidalSpace.add_mem (hu t) (hv t)
  smul_mem' := by
    intro a u hu t
    simpa only [map_smul, ContinuousMap.smul_apply] using solenoidalSpace.smul_mem a (hu t)

/-- Every genuine absolutely continuous terminal-zero path with an L² derivative
and the label-solenoidal constraint is represented in this Hilbert space. -/
theorem derivative_mem_of_ac (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : TimeLp T L2) (η : ℝ → L2)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (u t) t) (hterminal : η T = 0)
    (hsolenoidal : ∀ t : Icc (0 : ℝ) T, FInv t (η t) ∈ solenoidalSpace) :
    u ∈ meanDerivatives T hT FInv := by
  intro t
  change FInv t (realPrimitive T u t) ∈ solenoidalSpace
  rw [← eq_realPrimitive_of_ac_hasDerivAt_ae T hT u η hη hder hterminal t t.property]
  exact hsolenoidal t

/-- Every time constraint is the preimage of the actual closed solenoidal subspace. -/
theorem meanDerivatives_closed (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    IsClosed (meanDerivatives T hT FInv : Set (TimeLp T L2)) := by
  change IsClosed {u : TimeLp T L2 | ∀ t, FInv t (terminalPrimitive T hT u t) ∈ solenoidalSpace}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro t
  exact gradientSpace.isClosed_orthogonal.preimage
    ((FInv t).continuous.comp (evaluation T hT t).continuous)

/-- The genuine closed constraint space is a complete Hilbert space. -/
instance meanDerivatives_complete (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    CompleteSpace (meanDerivatives T hT FInv) :=
  (meanDerivatives_closed T hT FInv).completeSpace_coe

/-- The actual displacement primitive, restricted to the mean constraint space. -/
def meanPrimitive (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    meanDerivatives T hT FInv →L[ℝ] TimeLp T L2 :=
  (primitiveTimeLp T hT).comp (meanDerivatives T hT FInv).subtypeL

/-- The actual initial trace on that same constraint space. -/
def meanTrace (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) :
    meanDerivatives T hT FInv →L[ℝ] L2 :=
  (initialTrace T hT).comp (meanDerivatives T hT FInv).subtypeL

/-- The sharp source Poincaré estimate survives restriction to the constraint space. -/
theorem meanPrimitive_norm_sq (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : meanDerivatives T hT FInv) :
    ‖meanPrimitive T hT FInv u‖^2 ≤ T^2/2*‖u‖^2 :=
  primitiveTimeLp_norm_sq_le T hT (u : TimeLp T L2)

/-- The source initial trace estimate is an estimate of this literal trace. -/
theorem meanTrace_norm_sq (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : meanDerivatives T hT FInv) :
    ‖meanTrace T hT FInv u‖^2 ≤ T*‖u‖^2 :=
  initialTrace_norm_sq_le T hT (u : TimeLp T L2)

/-- The normalization of the deformation makes the initial physical trace solenoidal. -/
theorem meanTrace_mem (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (u : meanDerivatives T hT FInv) : meanTrace T hT FInv u ∈ solenoidalSpace := by
  have hu := u.property ⟨0, le_rfl, hT⟩
  rw [hF0, id_apply] at hu
  exact hu

/-- Only the boundary lower bound on actual solenoidal traces is needed. -/
theorem meanTrace_boundary (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (M0 A : L2 →L[ℝ] L2) (L B : ℝ)
    (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (hboundary : ∀ z : L2, z ∈ solenoidalSpace →
      -B*‖z‖^2 ≤ ⟪M0 z, z⟫_ℝ+L*⟪A z, z⟫_ℝ)
    (u : meanDerivatives T hT FInv) :
    -B*‖meanTrace T hT FInv u‖^2 ≤
      ⟪(M0+L • A) (meanTrace T hT FInv u), meanTrace T hT FInv u⟫_ℝ := by
  simpa only [add_apply, smul_apply, inner_add_left, real_inner_smul_left] using
    hboundary (meanTrace T hT FInv u) (meanTrace_mem T hT FInv hF0 u)

/-- A polynomial operator bound for the actual terminal primitive. -/
theorem meanPrimitive_norm_le (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) : ‖meanPrimitive T hT FInv‖ ≤ T := by
  apply ContinuousLinearMap.opNorm_le_bound _ hT
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT (norm_nonneg u))).1
  calc
    _ ≤ T^2/2*‖u‖^2 := meanPrimitive_norm_sq T hT FInv u
    _ ≤ T^2*‖u‖^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖u‖)
      nlinarith only [sq_nonneg T]
    _ = (T*‖u‖)^2 := by ring

/-- The mean-space primitive has the same genuine integral representative. -/
theorem meanPrimitive_ae (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : meanDerivatives T hT FInv) :
    (meanPrimitive T hT FInv u : ℝ → L2) =ᵐ[timeMeasure T] realPrimitive T (u : TimeLp T L2) :=
  primitiveTimeLp_ae T hT (u : TimeLp T L2)

/-- The potential pairing is the literal time integral on the actual displacement paths. -/
theorem meanPotential_inner_eq_integral (T : ℝ) (hT : 0 ≤ T)
    (FInv H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u v : meanDerivatives T hT FInv) :
    ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv v⟫_ℝ =
      ∫ t, ⟪H (projIcc 0 T hT t) (realPrimitive T (u : TimeLp T L2) t),
        realPrimitive T (v : TimeLp T L2) t⟫_ℝ ∂timeMeasure T := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeMultiplier_ae T hT H (meanPrimitive T hT FInv u),
    meanPrimitive_ae T hT FInv u, meanPrimitive_ae T hT FInv v] with t ht hu hv
  change ⟪(timeMultiplier T hT H (meanPrimitive T hT FInv u) : ℝ → L2) t,
    (meanPrimitive T hT FInv v : ℝ → L2) t⟫_ℝ = _
  exact congrArg₂ (fun x y : L2 => ⟪x, y⟫_ℝ)
    (ht.trans (congrArg (H (projIcc 0 T hT t)) hu)) hv

/-- The forcing pairing is the literal time integral against the actual test displacement. -/
theorem meanForcing_inner_eq_integral (T : ℝ) (hT : 0 ≤ T)
    (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (f : TimeLp T L2)
    (v : meanDerivatives T hT FInv) :
    ⟪f, meanPrimitive T hT FInv v⟫_ℝ =
      ∫ t, ⟪f t, realPrimitive T (v : TimeLp T L2) t⟫_ℝ ∂timeMeasure T := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [meanPrimitive_ae T hT FInv v] with t ht
  exact congrArg (fun z : L2 => ⟪f t, z⟫_ℝ) ht

/-- Rewriting the form as actual time integrals is independent of how its
argument was constructed. This also keeps the integral interface lightweight. -/
theorem weak_integral_of_weak (T : ℝ) (hT : 0 ≤ T)
    (FInv H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L : ℝ)
    (u v : meanDerivatives T hT FInv) (f : TimeLp T L2)
    (h : ⟪(u : TimeLp T L2), (v : TimeLp T L2)⟫_ℝ-
      ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv v⟫_ℝ+
      ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ+
      L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ =
      -⟪f, meanPrimitive T hT FInv v⟫_ℝ) :
    (∫ t, ⟪(u : TimeLp T L2) t, (v : TimeLp T L2) t⟫_ℝ ∂timeMeasure T)-
      (∫ t, ⟪H (projIcc 0 T hT t) (realPrimitive T (u : TimeLp T L2) t),
        realPrimitive T (v : TimeLp T L2) t⟫_ℝ ∂timeMeasure T)+
      ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ+
      L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ =
      -(∫ t, ⟪f t, realPrimitive T (v : TimeLp T L2) t⟫_ℝ ∂timeMeasure T) := by
  have hi : ⟪(u : TimeLp T L2), (v : TimeLp T L2)⟫_ℝ =
      ∫ t, ⟪(u : TimeLp T L2) t, (v : TimeLp T L2) t⟫_ℝ ∂timeMeasure T :=
    MeasureTheory.L2.inner_def (u : TimeLp T L2) (v : TimeLp T L2)
  have hp := meanPotential_inner_eq_integral T hT FInv H u v
  have hf := meanForcing_inner_eq_integral T hT FInv f v
  have hleft := congrArg
    (fun r : ℝ => r + ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ +
      L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ)
    (congrArg₂ (fun x y : ℝ => x-y) hi hp)
  exact hleft.symm.trans (h.trans (congrArg (fun r : ℝ => -r) hf))

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2)
  (L K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
  (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K*‖z‖^2)
  (hboundary : ∀ z : L2, z ∈ solenoidalSpace →
    -B*‖z‖^2 ≤ ⟪M0 z, z⟫_ℝ+L*⟪A z, z⟫_ℝ)
  (hsmall : K*(T^2/2)+B*T ≤ 1/2)

/-- The mean forcing-to-displacement-derivative map is constructed by Lax--Milgram. -/
def meanSolver : TimeLp T L2 →L[ℝ] meanDerivatives T hT FInv :=
  EulerMeanVariationalOperator.meanSolver (meanPrimitive T hT FInv) (meanTrace T hT FInv)
    (timeMultiplier T hT H) (M0+L • A) (T^2/2) T K B hK hB
    (meanPrimitive_norm_sq T hT FInv) (meanTrace_norm_sq T hT FInv)
    (timeMultiplier_quadratic_upper T hT H K hH)
    (meanTrace_boundary T hT FInv M0 A L B hF0 hboundary) hsmall

/-- The physical displacement is the actual terminal primitive of the solved derivative. -/
def meanEta : TimeLp T L2 →L[ℝ] C(Icc (0 : ℝ) T, L2) :=
  (terminalPrimitive T hT).comp ((meanDerivatives T hT FInv).subtypeL.comp
    (meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall))

/-- Recover the actual continuous solenoidal label displacement `z=FInv η`. -/
def meanDisplacement (f : TimeLp T L2) : C(Icc (0 : ℝ) T, L2) :=
  ⟨fun t => FInv t (meanEta T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f t),
    FInv.continuous.clm_apply
      (meanEta T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f).continuous⟩

/-- The recovered label displacement is genuinely solenoidal at every time. -/
theorem meanDisplacement_solenoidal (f : TimeLp T L2) (t : Icc (0 : ℝ) T) :
    meanDisplacement T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f t ∈
      solenoidalSpace :=
  (meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f).property t

/-- The actual physical displacement has zero terminal trace. -/
theorem meanEta_terminal (f : TimeLp T L2) :
    meanEta T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f ⟨T, hT, le_rfl⟩ = 0 :=
  terminalPrimitive_terminal T hT
    (meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f : TimeLp T L2)

/-- The recovered label displacement also has zero terminal trace. -/
theorem meanDisplacement_terminal (f : TimeLp T L2) :
    meanDisplacement T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f
      ⟨T, hT, le_rfl⟩ = 0 := by
  change FInv _ (meanEta T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f _) = 0
  rw [meanEta_terminal T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f, map_zero]

/-- The solved derivative is the actual a.e. derivative of the physical displacement. -/
theorem meanEta_hasDerivAt_ae (f : TimeLp T L2) :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (realPrimitive T
        (meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f : TimeLp T L2))
        ((meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f : TimeLp T L2) t) t :=
  realPrimitive_hasDerivAt_ae T
    (meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f : TimeLp T L2)

/-- The physical displacement is a genuine absolutely continuous time path. -/
theorem meanEta_absolutelyContinuous (f : TimeLp T L2) :
    AbsolutelyContinuousOnInterval (realPrimitive T
      (meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f : TimeLp T L2)) 0 T :=
  realPrimitive_absolutelyContinuous T
    (meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f : TimeLp T L2)

/-- The exact mean form with the two original initial boundary terms. -/
theorem meanSolver_weak (f : TimeLp T L2) (v : meanDerivatives T hT FInv) :
    let u := meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f
    ⟪(u : TimeLp T L2), (v : TimeLp T L2)⟫_ℝ-
      ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv v⟫_ℝ+
      ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ+
      L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ =
      -⟪f, meanPrimitive T hT FInv v⟫_ℝ := by
  simpa only [meanSolver, Submodule.coe_inner, add_apply, smul_apply, inner_add_left,
    real_inner_smul_left, add_assoc] using
    EulerMeanVariationalOperator.meanSolver_weak (meanPrimitive T hT FInv) (meanTrace T hT FInv)
      (timeMultiplier T hT H) (M0+L • A) (T^2/2) T K B hK hB
      (meanPrimitive_norm_sq T hT FInv) (meanTrace_norm_sq T hT FInv)
      (timeMultiplier_quadratic_upper T hT H K hH)
      (meanTrace_boundary T hT FInv M0 A L B hF0 hboundary) hsmall f v

/-- The solved mean derivative obeys a polynomial finite-time norm bound. -/
theorem meanSolver_norm (f : TimeLp T L2) :
    ‖meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f‖ ≤ 2*T*‖f‖ := by
  apply (EulerMeanVariationalOperator.meanSolver_norm
    (meanPrimitive T hT FInv) (meanTrace T hT FInv)
    (timeMultiplier T hT H) (M0+L • A) (T^2/2) T K B hK hB
    (meanPrimitive_norm_sq T hT FInv) (meanTrace_norm_sq T hT FInv)
    (timeMultiplier_quadratic_upper T hT H K hH)
    (meanTrace_boundary T hT FInv M0 A L B hF0 hboundary) hsmall f).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (meanPrimitive_norm_le T hT FInv) (by norm_num)) (norm_nonneg f)

/-- The weak equation is an equality of genuine time integrals, including the
two actual initial boundary terms from the source. -/
theorem meanSolver_weak_integral (f : TimeLp T L2) (v : meanDerivatives T hT FInv) :
    let u := meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f
    (∫ t, ⟪(u : TimeLp T L2) t, (v : TimeLp T L2) t⟫_ℝ ∂timeMeasure T)-
      (∫ t, ⟪H (projIcc 0 T hT t) (realPrimitive T (u : TimeLp T L2) t),
        realPrimitive T (v : TimeLp T L2) t⟫_ℝ ∂timeMeasure T)+
      ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ+
      L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ =
      -(∫ t, ⟪f t, realPrimitive T (v : TimeLp T L2) t⟫_ℝ ∂timeMeasure T) := by
  exact weak_integral_of_weak T hT FInv H M0 A L
    (meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f) v f
    (meanSolver_weak T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f v)

/-- No other admissible derivative solves this same genuine mean form. -/
theorem meanSolver_unique (f : TimeLp T L2) (u : meanDerivatives T hT FInv)
    (hu : ∀ v : meanDerivatives T hT FInv,
      ⟪(u : TimeLp T L2), (v : TimeLp T L2)⟫_ℝ-
        ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv v⟫_ℝ+
        ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ+
        L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ =
        -⟪f, meanPrimitive T hT FInv v⟫_ℝ) :
    u = meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f := by
  apply EulerMeanVariationalOperator.meanSolver_unique
    (meanPrimitive T hT FInv) (meanTrace T hT FInv)
    (timeMultiplier T hT H) (M0+L • A) (T^2/2) T K B hK hB
    (meanPrimitive_norm_sq T hT FInv) (meanTrace_norm_sq T hT FInv)
    (timeMultiplier_quadratic_upper T hT H K hH)
    (meanTrace_boundary T hT FInv M0 A L B hF0 hboundary) hsmall f u
  intro v
  simpa only [Submodule.coe_inner, add_apply, smul_apply, inner_add_left,
    real_inner_smul_left, add_assoc] using hu v

include hK hB hF0 hH hboundary hsmall in
/-- Existence and uniqueness for the source's mean form, conditional on the
explicit coefficient and solenoidal boundary lower bounds. -/
theorem existsUnique_mean_weak_solution (f : TimeLp T L2) :
    ∃! u : meanDerivatives T hT FInv, ∀ v : meanDerivatives T hT FInv,
      ⟪(u : TimeLp T L2), (v : TimeLp T L2)⟫_ℝ-
        ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv v⟫_ℝ+
        ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ+
        L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ =
        -⟪f, meanPrimitive T hT FInv v⟫_ℝ :=
  ⟨meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f,
    meanSolver_weak T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f,
    fun u hu => meanSolver_unique T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f u hu⟩

end EulerMeanVariationalInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The mean inverse with the source's actual nonlocal boundary operator.
The boundary lower bound is proved from the spatial hypotheses (5), not an input.
-/

noncomputable section

namespace EulerMeanSourceInverse

open MeasureTheory Set InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanHarmonic EulerMeanBoundary EulerLiftedPressure EulerTimeLp
  EulerMeanVariationalInverse EulerTransverseVariationalInverse
open scoped NNReal

def effectiveNegativeBound (Be Bc r : ℝ) : ℝ :=
  Be + boundaryLocalizationC2 * Bc * r^3

theorem effectiveNegativeBound_nonneg (Be Bc r : ℝ)
    (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc) (hr : 0 ≤ r) :
    0 ≤ effectiveNegativeBound Be Bc r := by
  unfold effectiveNegativeBound
  have hc := boundaryLocalizationC2_nonneg
  positivity

theorem source_smallness (T K Be Bc r : ℝ)
    (hsmall : K*(T^2/2) + Be*T + boundaryLocalizationC2*Bc*r^3*T ≤ 1/2) :
    K*(T^2/2) + effectiveNegativeBound Be Bc r * T ≤ 1/2 := by
  calc
    _ = K*(T^2/2) + Be*T + boundaryLocalizationC2*Bc*r^3*T := by
      unfold effectiveNegativeBound
      ring
    _ ≤ _ := hsmall

variable (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ)
  (M : Space → Space →L[ℝ] Space) (hM : AEStronglyMeasurable M volume)
  (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
  (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
  (hL : boundaryLocalizationC1 * Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4)
  (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : Space, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
  (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v : Space, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
  (FInv H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (K : ℝ) (hK : 0 ≤ K)
  (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K*‖z‖^2)
  (hsmall : K*(T^2/2) + Be*T + boundaryLocalizationC2*Bc*r^3*T ≤ 1/2)

/-- This is the actual Lax–Milgram mean inverse, with spatial coercivity discharged. -/
def sourceMeanSolver : TimeLp T L2 →L[ℝ] meanDerivatives T hT FInv :=
  meanSolver T hT FInv H (coefficientOperator M hM C hC)
    (boundaryOperator (scaledCutoff ℓ hℓ)) L K (effectiveNegativeBound Be Bc r)
    hK (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0 hH
    (scaled_mean_boundary_lower_bound ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (source_smallness T K Be Bc r hsmall)

theorem sourceMeanSolver_norm (f : TimeLp T L2) :
    ‖sourceMeanSolver T hT ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter
      hext hcore FInv H K hK hF0 hH hsmall f‖ ≤ 2*T*‖f‖ :=
  meanSolver_norm T hT FInv H (coefficientOperator M hM C hC)
    (boundaryOperator (scaledCutoff ℓ hℓ)) L K (effectiveNegativeBound Be Bc r)
    hK (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0 hH
    (scaled_mean_boundary_lower_bound ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (source_smallness T K Be Bc r hsmall) f

/-- The literal mean weak equation, retaining both original initial boundary terms. -/
theorem sourceMeanSolver_weak (f : TimeLp T L2) (v : meanDerivatives T hT FInv) :
    let u := sourceMeanSolver T hT ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter
      hext hcore FInv H K hK hF0 hH hsmall f
    ⟪(u : TimeLp T L2), (v : TimeLp T L2)⟫_ℝ -
      ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv v⟫_ℝ +
      ⟪coefficientOperator M hM C hC (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ +
      L * ⟪boundaryOperator (scaledCutoff ℓ hℓ) (meanTrace T hT FInv u),
        meanTrace T hT FInv v⟫_ℝ = -⟪f, meanPrimitive T hT FInv v⟫_ℝ :=
  meanSolver_weak T hT FInv H (coefficientOperator M hM C hC)
    (boundaryOperator (scaledCutoff ℓ hℓ)) L K (effectiveNegativeBound Be Bc r)
    hK (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0 hH
    (scaled_mean_boundary_lower_bound ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (source_smallness T K Be Bc r hsmall) f v

include hK hF0 hH hsmall hBe hBc hL hr hrquarter hext hcore in
/-- Existence and uniqueness from the actual source spatial and time assumptions. -/
theorem existsUnique_source_mean_weak_solution (f : TimeLp T L2) :
    ∃! u : meanDerivatives T hT FInv, ∀ v : meanDerivatives T hT FInv,
      ⟪(u : TimeLp T L2), (v : TimeLp T L2)⟫_ℝ -
        ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv v⟫_ℝ +
        ⟪coefficientOperator M hM C hC (meanTrace T hT FInv u), meanTrace T hT FInv v⟫_ℝ +
        L * ⟪boundaryOperator (scaledCutoff ℓ hℓ) (meanTrace T hT FInv u),
          meanTrace T hT FInv v⟫_ℝ = -⟪f, meanPrimitive T hT FInv v⟫_ℝ :=
  existsUnique_mean_weak_solution T hT FInv H (coefficientOperator M hM C hC)
    (boundaryOperator (scaledCutoff ℓ hℓ)) L K (effectiveNegativeBound Be Bc r)
    hK (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0 hH
    (scaled_mean_boundary_lower_bound ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (source_smallness T K Be Bc r hsmall) f

end EulerMeanSourceInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine H¹ label displacements and mean variational tests

The mean Hilbert model uses derivatives of the physical displacement.  A C¹
inverse deformation converts its terminal primitive to an actual H¹ solenoidal
label path, with a constructed Bochner L² derivative.  Conversely, each genuine
solenoidal terminal primitive yields an admissible physical test through F.
-/

noncomputable section


namespace EulerMeanVariationalInverse

open MeasureTheory Set Filter InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerTimeH1OperatorProduct
  EulerMeanSolenoidal EulerVolterraConvolution
open scoped Topology

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv FInv' : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))

/-- The actual L² time derivative of the label path `FInv η`. -/
def labelDerivative : meanDerivatives T hT FInv →L[ℝ] TimeLp T L2 :=
  (productDerivative T hT FInv FInv').comp (meanDerivatives T hT FInv).subtypeL

/-- The real representative of the label displacement. -/
def labelPath (u : meanDerivatives T hT FInv) : ℝ → L2 :=
  productPrimitive T hT FInv (u : TimeLp T L2)

/-- The label path takes values in the actual ordinary solenoidal space. -/
theorem labelPath_solenoidal (u : meanDerivatives T hT FInv) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) T) : labelPath T hT FInv u t ∈ solenoidalSpace := by
  change FInv (projIcc 0 T hT t) (realPrimitive T (u : TimeLp T L2) t) ∈ solenoidalSpace
  simpa only [projIcc_of_mem hT ht, terminalPrimitive_apply] using u.property ⟨t, ht⟩

variable (hFInv : ∀ t : Icc (0 : ℝ) T,
  HasDerivWithinAt (extendPath T hT FInv) (FInv' t) (Icc (0 : ℝ) T) t)

include hFInv in
/-- The actual label displacement is absolutely continuous. -/
theorem labelPath_absolutelyContinuous (u : meanDerivatives T hT FInv) :
    AbsolutelyContinuousOnInterval (labelPath T hT FInv u) 0 T :=
  productPrimitive_absolutelyContinuous T hT FInv FInv' hFInv (u : TimeLp T L2)

include hFInv in
/-- Its L² derivative is obtained from the literal product rule. -/
theorem labelPath_hasDerivAt_ae (u : meanDerivatives T hT FInv) :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (labelPath T hT FInv u) (labelDerivative T hT FInv FInv' u t) t :=
  productPrimitive_hasDerivAt_ae T hT FInv FInv' hFInv (u : TimeLp T L2)

include hFInv in
/-- Integration recovers the actual H¹ label path from that derivative. -/
theorem labelPath_eq_realPrimitive (u : meanDerivatives T hT FInv) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) T) :
    labelPath T hT FInv u t = realPrimitive T (labelDerivative T hT FInv FInv' u) t :=
  productPrimitive_eq_realPrimitive T hT FInv FInv' hFInv (u : TimeLp T L2) t ht

include hFInv in
/-- Differentiating a path in the closed solenoidal subspace preserves its
constraint almost everywhere; this is an actual L² membership statement. -/
theorem labelDerivative_solenoidal_ae (u : meanDerivatives T hT FInv) :
    ∀ᵐ t ∂timeMeasure T, labelDerivative T hT FInv FInv' u t ∈ solenoidalSpace := by
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem, labelPath_hasDerivAt_ae T hT FInv FInv' hFInv u] with t ht hd
  have hp := solenoidalProjection.hasFDerivAt.comp_hasDerivAt t hd
  have heq : labelPath T hT FInv u =ᶠ[𝓝 t]
      fun s => solenoidalProjection (labelPath T hT FInv u s) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (solenoidalSpace.starProjection_eq_self_iff.mpr
      (labelPath_solenoidal T hT FInv u s hs)).symm
  exact solenoidalSpace.starProjection_eq_self_iff.mp
    ((hp.congr_of_eventuallyEq heq).unique hd)

/-- The norm comparison required by the source H¹ model follows from the
actual coefficient bounds and the sharp terminal Poincaré bound. -/
theorem labelDerivative_norm_le (u : meanDerivatives T hT FInv) :
    ‖labelDerivative T hT FInv FInv' u‖ ≤
      (‖FInv'‖ * Real.sqrt (T^2/2) + ‖FInv‖) * ‖u‖ :=
  productDerivative_norm_le T hT FInv FInv' (u : TimeLp T L2)

/-- Squaring the genuine derivative comparison gives the source energy control. -/
theorem labelDerivative_norm_sq_le (u : meanDerivatives T hT FInv) :
    ‖labelDerivative T hT FInv FInv' u‖^2 ≤
      (‖FInv'‖ * Real.sqrt (T^2/2) + ‖FInv‖)^2 * ‖u‖^2 := by
  calc
    _ ≤ ((‖FInv'‖ * Real.sqrt (T^2/2) + ‖FInv‖) * ‖u‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (labelDerivative_norm_le T hT FInv FInv' u) 2
    _ = _ := mul_pow _ _ _

variable (F F' : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))

/-- Restrict the physical deformation to actual solenoidal label fields. -/
def solenoidalFrame : C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) :=
  ⟨fun t => (F t).comp solenoidalSpace.subtypeL,
    F.continuous.clm_comp continuous_const⟩

/-- Differentiating the restricted frame is literal bounded-map composition. -/
theorem solenoidalFrame_hasDerivWithinAt
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F' t) (Icc (0 : ℝ) T) t) :
    ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT (solenoidalFrame T F))
        (solenoidalFrame T F' t) (Icc (0 : ℝ) T) t := by
  intro t
  have h := (hF t).clm_comp
    (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) solenoidalSpace.subtypeL)
  change HasDerivWithinAt (fun s => (extendPath T hT F s).comp solenoidalSpace.subtypeL)
    ((F' t).comp solenoidalSpace.subtypeL) (Icc (0 : ℝ) T) t
  simpa only [ContinuousLinearMap.comp_zero, add_zero] using h

variable (hF : ∀ t : Icc (0 : ℝ) T,
  HasDerivWithinAt (extendPath T hT F) (F' t) (Icc (0 : ℝ) T) t)
  (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)

include hF hInv in
/-- Every solenoidal terminal H¹ path supplies an admissible physical test. -/
theorem productDerivative_mem_mean (v : TimeLp T solenoidalSpace) :
    productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F') v ∈
      meanDerivatives T hT FInv := by
  intro t
  rw [terminalPrimitive_productDerivative T hT (solenoidalFrame T F)
    (solenoidalFrame T F') (solenoidalFrame_hasDerivWithinAt T hT F F' hF) v t]
  change FInv t (F t ((terminalPrimitive T hT v t : solenoidalSpace) : L2)) ∈ solenoidalSpace
  rw [hInv]
  exact (terminalPrimitive T hT v t).property

/-- A genuine bounded map from solenoidal label derivatives to admissible mean tests. -/
def meanTestMap : TimeLp T solenoidalSpace →L[ℝ] meanDerivatives T hT FInv :=
  (productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F')).codRestrict
    (meanDerivatives T hT FInv) (productDerivative_mem_mean T hT FInv F F' hF hInv)

/-- The test derivative is the actual product-rule L² field. -/
@[simp] theorem meanTestMap_coe (v : TimeLp T solenoidalSpace) :
    (meanTestMap T hT FInv F F' hF hInv v : TimeLp T L2) =
      productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F') v := rfl

/-- Its displacement primitive is the actual physical test `F b`. -/
theorem meanTestMap_primitive (v : TimeLp T solenoidalSpace) :
    meanPrimitive T hT FInv (meanTestMap T hT FInv F F' hF hInv v) =
      timeMultiplier T hT (solenoidalFrame T F) (primitiveTimeLp T hT v) :=
  primitiveTimeLp_productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F')
    (solenoidalFrame_hasDerivWithinAt T hT F F' hF) v

/-- The initial trace of the physical test is exactly `F(0) b(0)`. -/
theorem meanTestMap_trace (v : TimeLp T solenoidalSpace) :
    meanTrace T hT FInv (meanTestMap T hT FInv F F' hF hInv v) =
      F ⟨0, le_rfl, hT⟩ ((initialTrace T hT v : solenoidalSpace) : L2) :=
  initialTrace_productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F')
    (solenoidalFrame_hasDerivWithinAt T hT F F' hF) v

/-- Therefore zero-endpoint label tests remove both actual initial boundary terms. -/
theorem meanTestMap_trace_zero (v : TimeLp T solenoidalSpace) (hv : initialTrace T hT v = 0) :
    meanTrace T hT FInv (meanTestMap T hT FInv F F' hF hInv v) = 0 := by
  rw [meanTestMap_trace T hT FInv F F' hF hInv v, hv]
  exact map_zero _

end EulerMeanVariationalInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual coefficient adapters for the mean solenoidal frame

A bounded inverse deformation supplies a strictly positive lower frame bound
on the ordinary infinite-dimensional solenoidal Hilbert space. The actual mean
constraint supplies the range property needed to reconstruct coordinates.
-/

noncomputable section

namespace EulerMeanVariationalInverse

open Set ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive EulerMeanSolenoidal

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))

/-- A concrete positive Gram lower-bound constant from the actual inverse path. -/
def meanFrameCoercivity : ℝ := ((‖FInv‖+1)^2)⁻¹

theorem meanFrameCoercivity_pos : 0 < meanFrameCoercivity T FInv := by
  unfold meanFrameCoercivity
  positivity

/-- Bounded left inversion of F gives genuine coercivity of the solenoidal frame. -/
theorem solenoidalFrame_lower
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (t : Icc (0 : ℝ) T) (z : solenoidalSpace) :
    meanFrameCoercivity T FInv * ‖z‖^2 ≤ ‖solenoidalFrame T F t z‖^2 := by
  have hd : 0 < ‖FInv‖+1 := by positivity
  have hn : ‖z‖ ≤ (‖FInv‖+1)*‖solenoidalFrame T F t z‖ := by
    calc
      ‖z‖ = ‖FInv t (F t (z : L2))‖ := by rw [hInv]; rfl
      _ ≤ ‖FInv t‖ * ‖F t (z : L2)‖ := (FInv t).le_opNorm _
      _ ≤ (‖FInv‖+1) * ‖solenoidalFrame T F t z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (FInv.norm_coe_le_norm t).trans (by linarith)
  have hs := pow_le_pow_left₀ (norm_nonneg z) hn 2
  calc
    meanFrameCoercivity T FInv * ‖z‖^2 = ‖z‖^2 / (‖FInv‖+1)^2 := by
      simp only [meanFrameCoercivity, div_eq_mul_inv]
      ring
    _ ≤ ‖solenoidalFrame T F t z‖^2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hd)).2
      nlinarith only [hs]

/-- The actual mean constraint and right inversion place every physical
primitive in the range of the solenoidal frame, at every time. -/
theorem meanPrimitive_in_frame_range
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x)
    (u : meanDerivatives T hT FInv) (t : Icc (0 : ℝ) T) :
    ∃ z : solenoidalSpace, solenoidalFrame T F t z = realPrimitive T (u : TimeLp T L2) t := by
  have hz : FInv t (realPrimitive T (u : TimeLp T L2) t) ∈ solenoidalSpace := by
    simpa only [terminalPrimitive_apply] using u.property t
  refine ⟨⟨FInv t (realPrimitive T (u : TimeLp T L2) t), hz⟩, ?_⟩
  exact hRight t _

/-- The genuine deformation ODE descends to its restriction to solenoidal fields. -/
theorem solenoidalFrame_ode
    (F₂ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (hODE : ∀ t, F₂ t = -(H t).comp (F t)) (t : Icc (0 : ℝ) T) :
    solenoidalFrame T F₂ t = -(H t).comp (solenoidalFrame T F t) := by
  apply ContinuousLinearMap.ext
  intro z
  change F₂ t (z : L2) = -(H t (F t (z : L2)))
  simpa only [neg_apply, comp_apply] using congrArg (fun A : L2 →L[ℝ] L2 => A (z : L2)) (hODE t)

end EulerMeanVariationalInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine mean momentum regularity from the variational solve

Zero-initial-trace solenoidal test primitives are mapped by F into the actual
mean test space. The two original boundary terms then vanish, and the weak
identity constructs an AC representative of `Pσ F* η_t`. This is a regularity
conclusion, not an assumed momentum equation or an assumed second derivative.
-/

noncomputable section


namespace EulerMeanVariationalInverse

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerVolterraConvolution EulerMeanSolenoidal
  EulerTimeH1OperatorProduct EulerTimeWeakDerivative EulerTransverseMomentumRegularity

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv F F' : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))

/-- The frame adjoint is the actual ordinary solenoidal projection of `F*`. -/
theorem solenoidalFrame_adjoint (t : Icc (0 : ℝ) T) :
    (solenoidalFrame T F t).adjoint =
      solenoidalSpace.orthogonalProjectionOnto.comp (F t).adjoint := by
  change ((F t).comp solenoidalSpace.subtypeL).adjoint = _
  calc
    _ = solenoidalSpace.subtypeL.adjoint.comp (F t).adjoint :=
      adjoint_comp _ _
    _ = _ := congrArg (fun A : L2 →L[ℝ] solenoidalSpace => A.comp (F t).adjoint)
      (Submodule.adjoint_subtypeL solenoidalSpace)

/-- Thus the momentum's actual representative is `Pσ F* u`, with ordinary
spatial L² projection and no abstract replacement of the solenoidal space. -/
theorem meanMomentum_ae (u : TimeLp T L2) :
    (fun t => ((momentum T hT (solenoidalFrame T F) u t : solenoidalSpace) : L2))
      =ᵐ[timeMeasure T]
      fun t => solenoidalProjection ((extendPath T hT F t).adjoint (u t)) := by
  filter_upwards [momentum_ae T hT (solenoidalFrame T F) u] with t ht
  rw [ht]
  change (((solenoidalFrame T F (projIcc 0 T hT t)).adjoint (u t) : solenoidalSpace) : L2) = _
  exact congrArg (fun A : L2 →L[ℝ] solenoidalSpace => (A (u t) : L2))
    (solenoidalFrame_adjoint T F (projIcc 0 T hT t))

/-- The exact mean variational identity determines the weak derivative of its
actual projected momentum after the trace-zero test restriction. -/
theorem meanMomentum_weak
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F' t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L : ℝ)
    (u : meanDerivatives T hT FInv) (f : TimeLp T L2)
    (hu : ∀ w : meanDerivatives T hT FInv,
      ⟪(u : TimeLp T L2), (w : TimeLp T L2)⟫_ℝ-
        ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv w⟫_ℝ+
        ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv w⟫_ℝ+
        L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv w⟫_ℝ =
        -⟪f, meanPrimitive T hT FInv w⟫_ℝ)
    (v : TimeLp T solenoidalSpace) (hv : initialTrace T hT v = 0) :
    ⟪momentum T hT (solenoidalFrame T F) (u : TimeLp T L2), v⟫_ℝ =
      -⟪momentumForcing T hT (solenoidalFrame T F) (solenoidalFrame T F') H
        (u : TimeLp T L2) f, primitiveTimeLp T hT v⟫_ℝ := by
  apply momentum_weak_of_product_tests T hT (solenoidalFrame T F) (solenoidalFrame T F')
    (solenoidalFrame_hasDerivWithinAt T hT F F' hF) H (u : TimeLp T L2) f v
  have h := hu (meanTestMap T hT FInv F F' hF hInv v)
  simpa only [meanTestMap_trace_zero T hT FInv F F' hF hInv v hv,
    inner_zero_right, mul_zero, add_zero, meanPrimitive, comp_apply,
    Submodule.subtypeL_apply, meanTestMap_coe] using h

/-- An actual weak mean solution has an AC momentum representative with the
explicit Bochner L² derivative forced by the variational identity. -/
theorem meanMomentum_ac (hTpos : 0 < T)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F' t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L : ℝ)
    (u : meanDerivatives T hT FInv) (f : TimeLp T L2)
    (hu : ∀ w : meanDerivatives T hT FInv,
      ⟪(u : TimeLp T L2), (w : TimeLp T L2)⟫_ℝ-
        ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), meanPrimitive T hT FInv w⟫_ℝ+
        ⟪M0 (meanTrace T hT FInv u), meanTrace T hT FInv w⟫_ℝ+
        L*⟪A (meanTrace T hT FInv u), meanTrace T hT FInv w⟫_ℝ =
        -⟪f, meanPrimitive T hT FInv w⟫_ℝ) :
    ∃ p : ℝ → solenoidalSpace,
      AbsolutelyContinuousOnInterval p 0 T ∧
      (momentum T hT (solenoidalFrame T F) (u : TimeLp T L2) : ℝ → solenoidalSpace)
        =ᵐ[timeMeasure T] p ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt p (momentumForcing T hT (solenoidalFrame T F) (solenoidalFrame T F')
          H (u : TimeLp T L2) f t) t := by
  apply exists_ac_representative_of_weak T hTpos
  intro v hv
  exact meanMomentum_weak T hT FInv F F' hF hInv H M0 A L u f hu v hv

/-- In particular the already constructed mean variational inverse has genuine
projected momentum regularity. The coefficient/boundary lower bounds are used
only by that solve; no regularity of the answer is assumed. -/
theorem meanSolver_momentum_ac (hTpos : 0 < T)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F' t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2)
    (L K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K*‖z‖^2)
    (hboundary : ∀ z : L2, z ∈ solenoidalSpace →
      -B*‖z‖^2 ≤ ⟪M0 z, z⟫_ℝ+L*⟪A z, z⟫_ℝ)
    (hsmall : K*(T^2/2)+B*T ≤ 1/2) (f : TimeLp T L2) :
    let u : TimeLp T L2 :=
      meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f
    ∃ p : ℝ → solenoidalSpace,
      AbsolutelyContinuousOnInterval p 0 T ∧
      (momentum T hT (solenoidalFrame T F) u : ℝ → solenoidalSpace) =ᵐ[timeMeasure T] p ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt p (momentumForcing T hT (solenoidalFrame T F) (solenoidalFrame T F') H u f t) t :=
  meanMomentum_ac T hT FInv F F' hTpos hF hInv H M0 A L
    (meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f) f
    (meanSolver_weak T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f)

end EulerMeanVariationalInverse
end
end EulerChunkUnit


