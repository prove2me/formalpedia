-- Prove2me | Definitions.hex_e0.hex_c4.Def_EulerChunk3641_011gb2
-- name    : EulerChunk3641_011gb2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:33:46.174648+00:00
-- url     : https://prove2.me/theorems/e0c45471-7fcb-570f-8a5d-9332674cc1ab
-- title:
--   EulerChunk3641_011gb2
-- statement:
--   EulerChunk3641_011gb2 following staged handoff handoffs/euler/011gb2/chunk_011gb2.lean (gate run147 restage of EulerChunk3641_011gb). Euler chunk 011gb2 continuing the EulerChunk3641 sequence; predecessor EulerChunk3641_011ga2 is now published (job 2da4b4af PUBLISHED tid a4d721a6-23a2-510b-be7e-83020ec8125f, published module Definitions.Def_EulerChunk3641_011ga2). The staged 011gb file imported the never-published Def_EulerChunk3641_011ga; gate147 re-pointed only that import line to Def_EulerChunk3641_011ga2, with the remaining imports and body byte-identical. Sandbox-validated under Lean v4.33.1 (lake build EXIT0).
-- source:
--   Local v4.33.1 port; see handoffs/euler/011gb2/chunk_011gb2.lean (gate run147).

import Definitions.hex_a4.hex_d7.Def_EulerChunk3641_011ga2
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
# Recovering the actual initial trace from a full time weak identity

The terminal primitive and its exact integration-by-parts identity identify
both an absolutely continuous representative and its initial trace.  The
boundary value is a conclusion of testing against all terminal-zero H¹ paths.
-/

noncomputable section

namespace EulerTimeWeakBoundary

open MeasureTheory Set InnerProductSpace EulerTimeLp EulerTerminalTimePrimitive
  EulerTimeWeakDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The full weak identity determines the integration constant explicitly. -/
theorem weak_boundary_eq_primitive_add_constant (T : ℝ) (hT : 0 ≤ T)
    (p h : TimeLp T E) (b : E)
    (hweak : ∀ v : TimeLp T E,
      ⟪p, v⟫_ℝ + ⟪h, primitiveTimeLp T hT v⟫_ℝ + ⟪b, initialTrace T hT v⟫_ℝ = 0) :
    p = primitiveTimeLp T hT h + constantField T hT (b-initialTrace T hT h) := by
  apply ext_inner_right ℝ
  intro v
  have hp := hweak v
  have hj := primitive_inner_identity T hT h v
  rw [inner_add_left, constantField_inner, inner_sub_left]
  linarith only [hp, hj]

/-- The actual AC representative with the boundary value forced by the weak form. -/
def boundaryRepresentative (T : ℝ) (hT : 0 ≤ T) (h : TimeLp T E) (b : E) : ℝ → E :=
  fun t => realPrimitive T h t + (b-initialTrace T hT h)

omit [CompleteSpace E] in
/-- This representative has precisely the initial value appearing in the weak form. -/
@[simp] theorem boundaryRepresentative_initial (T : ℝ) (hT : 0 ≤ T) (h : TimeLp T E) (b : E) :
    boundaryRepresentative T hT h b 0 = b := by
  change initialTrace T hT h + (b-initialTrace T hT h) = b
  abel

omit [CompleteSpace E] in
/-- The explicitly reconstructed representative is genuinely absolutely continuous. -/
theorem boundaryRepresentative_absolutelyContinuous (T : ℝ) (hT : 0 ≤ T)
    (h : TimeLp T E) (b : E) :
    AbsolutelyContinuousOnInterval (boundaryRepresentative T hT h b) 0 T :=
  (realPrimitive_absolutelyContinuous T h).add
    ((LipschitzWith.const (b-initialTrace T hT h)).lipschitzOnWith.absolutelyContinuousOnInterval)

/-- Its a.e. derivative is the actual L² field in the weak identity. -/
theorem boundaryRepresentative_hasDerivAt_ae (T : ℝ) (hT : 0 ≤ T) (h : TimeLp T E) (b : E) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (boundaryRepresentative T hT h b) (h t) t := by
  filter_upwards [realPrimitive_hasDerivAt_ae T h] with t ht
  exact ht.add_const (b-initialTrace T hT h)

/-- The full weak identity identifies its original L² field with this actual
representative, not merely with a formal boundary functional. -/
theorem weak_boundary_representation (T : ℝ) (hT : 0 ≤ T) (p h : TimeLp T E) (b : E)
    (hweak : ∀ v : TimeLp T E,
      ⟪p, v⟫_ℝ + ⟪h, primitiveTimeLp T hT v⟫_ℝ + ⟪b, initialTrace T hT v⟫_ℝ = 0) :
    (p : ℝ → E) =ᵐ[timeMeasure T] boundaryRepresentative T hT h b := by
  rw [weak_boundary_eq_primitive_add_constant T hT p h b hweak]
  filter_upwards [Lp.coeFn_add (primitiveTimeLp T hT h)
      (constantField T hT (b-initialTrace T hT h)),
    primitiveTimeLp_ae T hT h, constantField_ae T hT (b-initialTrace T hT h)]
    with t hadd hj hc
  simpa only [Pi.add_apply, boundaryRepresentative, hj, hc] using hadd

/-- Existence of a genuine AC representative with the derived initial trace and
prescribed a.e. derivative; this also covers the degenerate zero-length interval. -/
theorem exists_ac_representative_with_initial (T : ℝ) (hT : 0 ≤ T)
    (p h : TimeLp T E) (b : E)
    (hweak : ∀ v : TimeLp T E,
      ⟪p, v⟫_ℝ + ⟪h, primitiveTimeLp T hT v⟫_ℝ + ⟪b, initialTrace T hT v⟫_ℝ = 0) :
    ∃ η : ℝ → E, AbsolutelyContinuousOnInterval η 0 T ∧ η 0 = b ∧
      (p : ℝ → E) =ᵐ[timeMeasure T] η ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt η (h t) t :=
  ⟨boundaryRepresentative T hT h b, boundaryRepresentative_absolutelyContinuous T hT h b,
    boundaryRepresentative_initial T hT h b, weak_boundary_representation T hT p h b hweak,
    boundaryRepresentative_hasDerivAt_ae T hT h b⟩

end EulerTimeWeakBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The mean variational solve determines its actual initial momentum trace

All solenoidal terminal-H¹ tests, including those nonzero initially, identify
an explicit AC momentum representative. Its initial value is the adjoint
frame applied to the original `M0 + L A` boundary force.
-/

noncomputable section


namespace EulerMeanVariationalInverse

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerTimeLp
  EulerTerminalTimePrimitive EulerMeanSolenoidal EulerVolterraConvolution
  EulerTimeH1OperatorProduct EulerTransverseMomentumRegularity EulerTimeWeakBoundary

-- Cache the nested Hilbert-space instances used throughout the operator identities.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv F F' : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))

/-- The original initial boundary force, expressed in the actual solenoidal coordinate space. -/
def meanBoundaryFlux (M0 A : L2 →L[ℝ] L2) (L : ℝ) (u : meanDerivatives T hT FInv) :
    solenoidalSpace :=
  (solenoidalFrame T F ⟨0, le_rfl, hT⟩).adjoint
    ((M0+L • A) (meanTrace T hT FInv u))

/-- The full mean weak equation, in actual momentum variables, retains the
original boundary force for every genuine solenoidal terminal-H¹ test. -/
theorem meanMomentum_full_weak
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
    (v : TimeLp T solenoidalSpace) :
    ⟪momentum T hT (solenoidalFrame T F) (u : TimeLp T L2), v⟫_ℝ+
      ⟪momentumForcing T hT (solenoidalFrame T F) (solenoidalFrame T F') H
        (u : TimeLp T L2) f, primitiveTimeLp T hT v⟫_ℝ+
      ⟪meanBoundaryFlux T hT FInv F M0 A L u, initialTrace T hT v⟫_ℝ = 0 := by
  have h := hu (meanTestMap T hT FInv F F' hF hInv v)
  have htrace := meanTestMap_trace T hT FInv F F' hF hInv v
  change meanTrace T hT FInv (meanTestMap T hT FInv F F' hF hInv v) =
    solenoidalFrame T F ⟨0, le_rfl, hT⟩ (initialTrace T hT v) at htrace
  have hp := meanTestMap_primitive T hT FInv F F' hF hInv v
  have hk := congrArg (fun w : TimeLp T L2 => ⟪(u : TimeLp T L2), w⟫_ℝ)
    (meanTestMap_coe T hT FInv F F' hF hInv v)
  have hpot := congrArg
    (fun w : TimeLp T L2 => ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u), w⟫_ℝ) hp
  have hforce := congrArg (fun w : TimeLp T L2 => ⟪f, w⟫_ℝ) hp
  have hm := congrArg (fun x : L2 => ⟪M0 (meanTrace T hT FInv u), x⟫_ℝ) htrace
  have ha := congrArg (fun x : L2 => L*⟪A (meanTrace T hT FInv u), x⟫_ℝ) htrace
  have htest :
      ⟪(u : TimeLp T L2), productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F') v⟫_ℝ-
        ⟪timeMultiplier T hT H (meanPrimitive T hT FInv u),
          timeMultiplier T hT (solenoidalFrame T F) (primitiveTimeLp T hT v)⟫_ℝ+
        ⟪M0 (meanTrace T hT FInv u),
          solenoidalFrame T F ⟨0, le_rfl, hT⟩ (initialTrace T hT v)⟫_ℝ+
        L*⟪A (meanTrace T hT FInv u),
          solenoidalFrame T F ⟨0, le_rfl, hT⟩ (initialTrace T hT v)⟫_ℝ =
        -⟪f, timeMultiplier T hT (solenoidalFrame T F) (primitiveTimeLp T hT v)⟫_ℝ := by
    linarith only [h, hk, hpot, hforce, hm, ha]
  simp only [meanPrimitive, comp_apply, Submodule.subtypeL_apply,
    productDerivative, add_apply, inner_add_right] at htest
  simp only [momentum, momentumForcing, meanBoundaryFlux, inner_add_left,
    inner_sub_left, adjoint_inner_left, add_apply, smul_apply, real_inner_smul_left]
  linarith only [htest]

/-- The weak mean solution has a genuine AC momentum representative whose initial
value is derived from the original boundary form. -/
theorem meanMomentum_with_initial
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
    ∃ p : ℝ → solenoidalSpace, AbsolutelyContinuousOnInterval p 0 T ∧
      p 0 = meanBoundaryFlux T hT FInv F M0 A L u ∧
      (momentum T hT (solenoidalFrame T F) (u : TimeLp T L2) : ℝ → solenoidalSpace)
        =ᵐ[timeMeasure T] p ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt p (momentumForcing T hT (solenoidalFrame T F) (solenoidalFrame T F')
          H (u : TimeLp T L2) f t) t :=
  exists_ac_representative_with_initial T hT
    (momentum T hT (solenoidalFrame T F) (u : TimeLp T L2))
    (momentumForcing T hT (solenoidalFrame T F) (solenoidalFrame T F') H (u : TimeLp T L2) f)
    (meanBoundaryFlux T hT FInv F M0 A L u)
    (meanMomentum_full_weak T hT FInv F F' hF hInv H M0 A L u f hu)

/-- The constructed mean inverse therefore has the genuine derived initial
momentum trace, before cancellation with the initial deformation derivative. -/
theorem meanSolver_momentum_with_initial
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
    let u := meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f
    ∃ p : ℝ → solenoidalSpace, AbsolutelyContinuousOnInterval p 0 T ∧
      p 0 = meanBoundaryFlux T hT FInv F M0 A L u ∧
      (momentum T hT (solenoidalFrame T F) (u : TimeLp T L2) : ℝ → solenoidalSpace)
        =ᵐ[timeMeasure T] p ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt p (momentumForcing T hT (solenoidalFrame T F) (solenoidalFrame T F')
          H (u : TimeLp T L2) f t) t :=
  meanMomentum_with_initial T hT FInv F F' hF hInv H M0 A L
    (meanSolver T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f) f
    (meanSolver_weak T hT FInv H M0 A L K B hK hB hF0 hH hboundary hsmall f)

end EulerMeanVariationalInverse
end
end EulerChunkUnit


