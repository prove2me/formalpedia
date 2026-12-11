-- Prove2me | Definitions.hex_8f.hex_b9.Def_EulerChunk3641_013bb2
-- name    : EulerChunk3641_013bb2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:23:33.388187+00:00
-- url     : https://prove2.me/theorems/8fb9da92-c10e-5002-8fb8-334c0a87ebca
-- title:
--   EulerChunk3641_013bb2
-- statement:
--   EulerChunk3641_013bb2 is a continuation chunk in the Euler mean-packet development, following the published chunk 013ba2. It continues the concrete mean inverse and forcing constructions in the literal jets used by the packet recursion, with the same proofs as the staged 013bb development repointed to the published 013ba2 predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/euler/013bb2/chunk_013bb2.lean (gate run182).

import Definitions.hex_a9.hex_af.Def_EulerChunk3641_013ba2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

section EulerChunkUnit

/-! The concrete mean inverse in the literal jets used by the packet recursion. -/

noncomputable section

namespace EulerMeanPacketProvider

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanScalarPressure
  EulerMeanVariationalInverse EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

/-- The pressure jet is the ordinary spatial derivative at fixed time and angle. -/
theorem pressureJet_spatial_derivative (p : ScalarField) (t : ℝ) (x : Space) (θ : ℝ)
    (hp : DifferentiableAt ℝ (fun y : Space × ℝ => p (t,y)) (x,θ)) :
    (pressureJet p (t,(x,θ))).2.comp spatialInjection =
      fderiv ℝ (fun y : Space => p (t,(y,θ))) x := by
  have hi : HasFDerivAt (fun y : Space => (y,θ))
      ((ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const θ x)
  have hd := hp.hasFDerivAt.comp x hi
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, pressureJet_space]
  have he := congrArg (fun A : Space →L[ℝ] ℝ => A v) hd.fderiv
  simpa only [Function.comp_def, comp_apply, prod_apply, id_apply, zero_apply] using he.symm

theorem slowPressure_pressureJet (FInv : Space →L[ℝ] Space)
    (p : ScalarField) (t : ℝ) (x : Space) (θ : ℝ)
    (hp : DifferentiableAt ℝ (fun y : Space × ℝ => p (t,y)) (x,θ)) :
    slowPressure FInv (pressureJet p (t,(x,θ))) =
      FInv.adjoint (gradient (fun y => p (t,(y,θ))) x) := by
  change FInv.adjoint ((toDual ℝ Space).symm ((pressureJet p (t,(x,θ))).2.comp spatialInjection)) = _
  rw [pressureJet_spatial_derivative p t x θ hp]
  rfl

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

theorem slicedJet_time (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    (slicedJet (Icc (0 : ℝ) D.T) G.vector (t,(x,θ))).2 timeDirection =
      G.vectorDerivative (t,(x,θ)) :=
  slicedJet_time_eq _ _ _ _ ((uniqueDiffOn_Icc D.T_pos) _ t.property)
    (G.vector_hasDerivWithinAt t x θ)

/-- This is exactly the pointwise mean equation required by the grade recursion. -/
theorem jet_equation (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) D.T) G.vector (t,(x,θ)))+
      slowPressure (D.inverseFrame (t,(x,θ))) (pressureJet G.scalar (t,(x,θ))) =
        raw (t,(x,θ)) := by
  change (slicedJet (Icc (0 : ℝ) D.T) G.vector (t,(x,θ))).2 timeDirection+
    D.strain (t,(x,θ)) (G.vector (t,(x,θ)))+_ = _
  rw [G.slicedJet_time, slowPressure_pressureJet _ G.scalar t x θ
    ((G.scalar_spatial_smooth t).differentiable (by simp) (x,θ))]
  exact G.equation t x θ

theorem vector_angle_jet (t : ℝ) (x : Space) (θ : ℝ) :
    (slicedJet (Icc (0 : ℝ) D.T) G.vector (t,(x,θ))).2 angleDirection = 0 := by
  rw [EulerPacketPointJets.slicedJet_angle]
  have hfst : HasFDerivAt (Prod.fst : Space × ℝ → Space)
      (ContinuousLinearMap.fst ℝ Space ℝ) (x,θ) := hasFDerivAt_fst
  have hd := ((pathRepresentative_smooth D.T G.velocityPath G.velocityPath_orbit (D.clamp t)).differentiable
    (by simp) x).hasFDerivAt.comp (x,θ) hfst
  change (fderiv ℝ (fun y : Space × ℝ =>
    pathRepresentative D.T G.velocityPath G.velocityPath_orbit (D.clamp t) y.1) (x,θ)) (0,1) = 0
  have he := congrArg (fun A : (Space × ℝ) →L[ℝ] Space => A (0,1)) hd.fderiv
  simpa only [Function.comp_def, comp_apply, ContinuousLinearMap.coe_fst', map_zero] using he

theorem scalar_angle_jet (t : ℝ) (x : Space) (θ : ℝ) :
    (pressureJet G.scalar (t,(x,θ))).2 angleDirection = 0 := by
  rw [pressureJet_angle]
  have hs := (pressureScalar_spec D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit (D.clamp t)).1
  have hfst : HasFDerivAt (Prod.fst : Space × ℝ → Space)
      (ContinuousLinearMap.fst ℝ Space ℝ) (x,θ) := hasFDerivAt_fst
  have hd := (hs.differentiable (by simp) x).hasFDerivAt.comp (x,θ) hfst
  change (fderiv ℝ (fun y : Space × ℝ =>
    pressureScalar D.T D.T_pos.le D.F D.F₁ D.opInv G.solution D.frameLower D.frameLower_pos
      D.frame_lower G.path G.pressureForcePath_orbit (D.clamp t) y.1) (x,θ)) (0,1) = 0
  have he := congrArg (fun A : (Space × ℝ) →L[ℝ] ℝ => A (0,1)) hd.fderiv
  simpa only [Function.comp_def, comp_apply, ContinuousLinearMap.coe_fst', map_zero] using he

end Forcing

/-- The total operator discharges the literal packet mean-jet interface on admissible inputs. -/
theorem meanSolve_jet_equation (D : Data) (raw : VectorField) (h : Nonempty (Forcing D raw))
    (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) D.T) (meanSolve D raw).1 (t,(x,θ)))+
      slowPressure (D.inverseFrame (t,(x,θ))) (pressureJet (meanSolve D raw).2 (t,(x,θ))) =
        raw (t,(x,θ)) := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).jet_equation t x θ

end EulerMeanPacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual mean pressure enters the lifted gradient closure.
Only its genuine L² gradient is embedded; its scalar potential need not be L². -/

noncomputable section

namespace EulerMeanPacketProvider.Forcing

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanCoefficients EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketCylinderField EulerPacketPressure EulerCylinderSpatialEmbedding
open scoped ContDiff

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

theorem path_ae_raw_zeroAngle (t : Icc (0 : ℝ) D.T) :
    (G.path t : Space → Space) =ᵐ[volume] fun x => raw (t,(x,0)) := by
  rw [G.path_eq]
  filter_upwards [(G.slices t).toLp_ae] with x hx
  exact hx.trans (G.raw_eq t x 0).symm

/-- The classical gradient constructed from the radial potential is the same
ordinary L² element as the projected pressure residual. -/
theorem scalarGradient_path_eq (t : Icc (0 : ℝ) D.T) :
    G.scalarGradientForcing.path t = (D.opF t).adjoint (G.pressureForcePath t) := by
  change G.scalarGradientForcing.path t =
    (EulerMeanCoefficients.multiplier (D.F.field t)).adjoint (G.pressureForcePath t)
  rw [← multiplier_adjointField]
  apply Lp.ext
  filter_upwards [G.scalarGradientForcing.path_ae_raw_zeroAngle t,
    G.pressureForceForcing.path_ae_raw_zeroAngle t,
    multiplier_ae (adjointField (D.F.field t)) (G.pressureForcePath t)] with x hg hp hm
  change G.scalarGradientForcing.path t x =
    (EulerMeanCoefficients.multiplier (adjointField (D.F.field t)) (G.pressureForcePath t)) x
  rw [hg,hm,adjointField_apply]
  change G.scalarGradient (t,(x,0)) = (D.F.field t x).adjoint (G.pressureForceForcing.path t x)
  rw [hp,G.scalarGradient_eq]

theorem scalarGradient_path_mem (t : Icc (0 : ℝ) D.T) :
    G.scalarGradientForcing.path t ∈ EulerMeanSolenoidal.gradientSpace := by
  rw [G.scalarGradient_path_eq]
  exact G.solution.pressurePath_gradient D.frameLower D.frameLower_pos D.frame_lower G.path t

theorem pressureGradient_eq_scalarGradient (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    pressureGradient G.scalar (t,(x,θ)) = G.scalarGradient (t,(x,θ)) := by
  change (toDual ℝ Space).symm ((pressureJet G.scalar (t,(x,θ))).2.comp spatialInjection) = _
  rw [pressureJet_spatial_derivative G.scalar t x θ
    ((G.scalar_spatial_smooth t).differentiable (by simp) (x,θ))]
  rfl

/-- This witness uses the actual projected mean equation to prove membership,
without any compact-support or integrability premise on the scalar potential. -/
def pressureGradientWitness (P κ : ℝ) [Fact (0 < P)] (m : Space) :
    GradientWitness P D.T κ m G.scalar where
  smooth t := G.scalar_spatial_smooth t
  field := ((G.scalarGradientForcing.toCylinderField P).smul κ).congr (fun t x θ => by
    rw [rawGradient,G.scalar_angle_jet,zero_smul,add_zero,
      G.pressureGradient_eq_scalarGradient]
    rfl)
  gradient_mem t :=
    smul_embedding_gradient_mem P κ m (G.scalarGradientForcing.path t) (G.scalarGradient_path_mem t)

end EulerMeanPacketProvider.Forcing
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Algebra and coercivity of actual full-space L² multipliers

The bounded-field multiplier preserves composition and adjoints. Pointwise
frame lower bounds and Hessian upper bounds hold on the full Bochner L²
space. Measurable spatial cutoffs are self-adjoint and commute with these
rectangular multipliers. Thus support preservation of a variational inverse
can be proved by its actual uniqueness theorem.
-/

noncomputable section

namespace EulerLpOperatorField

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerLpSupportedSubspace
  EulerBoundedFieldCalculus
open scoped BoundedContinuousFunction

variable {α U E F : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] (μ : Measure α)

section Composition

variable [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiplication by the actual product field is composition on L². -/
theorem full_comp (A : α →ᵇ E →L[ℝ] F) (B : α →ᵇ U →L[ℝ] E) :
    full μ (compositionMap A B) = (full μ A).comp (full μ B) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [full_ae μ (compositionMap A B) u,
    full_ae μ A (full μ B u),full_ae μ B u] with x hab ha hb
  change full μ (compositionMap A B) u x = full μ A (full μ B u) x
  rw [hab,ha,hb]
  rfl

theorem full_neg (A : α →ᵇ E →L[ℝ] F) : full μ (-A) = -full μ A :=
  map_neg (fullMap μ) A

/-- A literal coefficient identity can be lifted without introducing a new
operator hypothesis. -/
theorem full_eq_neg_comp (C : α →ᵇ U →L[ℝ] F)
    (A : α →ᵇ E →L[ℝ] F) (B : α →ᵇ U →L[ℝ] E)
    (hC : ∀ x u, C x u = -(A x (B x u))) :
    full μ C = -(full μ A).comp (full μ B) := by
  have hc : C = -compositionMap A B := by
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousLinearMap.ext
    intro u
    exact hC x u
  rw [hc,full_neg,full_comp]

end Composition

section Hilbert

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A pointwise lower frame bound is a lower bound on genuine full-space L². -/
theorem full_norm_sq_lower (A : α →ᵇ E →L[ℝ] F) (c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ x v, c*‖v‖^2 ≤ ‖A x v‖^2) (u : Lp E 2 μ) :
    c*‖u‖^2 ≤ ‖full μ A u‖^2 := by
  have hroot : (Real.sqrt c)^2 = c := Real.sq_sqrt hc
  have h : ‖Real.sqrt c • u‖ ≤ ‖full μ A u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [full_ae μ A u,Lp.coeFn_smul (Real.sqrt c) u] with x ha hs
    rw [ha,hs,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg c)]
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _)) (norm_nonneg _)).1
    rw [mul_pow,hroot]
    exact hA x (u x)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg c)] at h
  have hs := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _)) (norm_nonneg _)).2 h
  simpa only [mul_pow,hroot] using hs

/-- The actual L² Hessian inherits its pointwise quadratic upper bound. -/
theorem full_quadratic_upper (A : α →ᵇ E →L[ℝ] E) (C : ℝ)
    (hA : ∀ x v, ⟪A x v,v⟫_ℝ ≤ C*‖v‖^2) (u : Lp E 2 μ) :
    ⟪full μ A u,u⟫_ℝ ≤ C*‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner (full μ A u) u)
    ((L2.integrable_inner u u).const_mul C)
  filter_upwards [full_ae μ A u] with x hx
  rw [hx,real_inner_self_eq_norm_sq]
  exact hA x (u x)

/-- A rectangular coefficient commutes with literal spatial localization. -/
theorem full_cutoff (S : Set α) (hS : MeasurableSet S)
    (A : α →ᵇ E →L[ℝ] F) (u : Lp E 2 μ) :
    full μ A (cutoffOperator μ S hS u) = cutoffOperator μ S hS (full μ A u) := by
  apply Lp.ext
  filter_upwards [full_ae μ A (cutoffOperator μ S hS u),cutoff_ae μ S hS u,
    cutoff_ae μ S hS (full μ A u),full_ae μ A u] with x ha hi ho hu
  change full μ A (cutoffOperator μ S hS u) x = cutoff μ S hS (full μ A u) x
  change cutoffOperator μ S hS u x = _ at hi
  rw [ha,hi,ho]
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx,hu]
  · simp only [indicator_of_notMem hx,map_zero]

variable [CompleteSpace E] [CompleteSpace F]

/-- The L² adjoint is multiplication by the pointwise adjoint field. -/
theorem full_adjoint (A : α →ᵇ E →L[ℝ] F) :
    (full μ A).adjoint = full μ (adjointMap A) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [full_ae μ A v,full_ae μ (adjointMap A) u] with x ha hadj
  rw [ha,hadj,adjointMap_apply,adjoint_inner_left]

end Hilbert

end EulerLpOperatorField

namespace EulerLpSupportedSubspace

open Set MeasureTheory ContinuousLinearMap InnerProductSpace

variable {α E : Type*} [MeasurableSpace α] (μ : Measure α)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set α) (hS : MeasurableSet S)

/-- The genuine measurable spatial cutoff is an orthogonal projection. -/
theorem cutoffOperator_adjoint :
    (cutoffOperator (V := E) μ S hS).adjoint = cutoffOperator μ S hS := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoff_ae μ S hS v,cutoff_ae μ S hS u] with x hv hu
  change ⟪u x,cutoff μ S hS v x⟫_ℝ = ⟪cutoff μ S hS u x,v x⟫_ℝ
  rw [hv,hu]
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx,inner_zero_left,inner_zero_right]

end EulerLpSupportedSubspace
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual transverse inverse on a fixed Hilbert space

The domain is the kernel of the ordinary time initial-trace operator, independent
of the spatial label, angle, or frame. The transported form and its actual
coercive inverse are constructed here and identified with the original physical
transverse solve. This is the fixed-space starting point for parameter estimates.
-/

noncomputable section

namespace EulerTransverseFixedSpaceInverse

open Set InnerProductSpace ContinuousLinearMap MeasureTheory
  EulerTimeLp EulerTerminalTimePrimitive EulerVolterraConvolution
  EulerTimeH1OperatorProduct EulerTimeH1FrameTransport EulerCoerciveProjection
  EulerTransverseVariationalInverse EulerTransverseCoordinateRegularity

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))

/-- The actual physical derivative associated to a fixed zero-trace coordinate derivative. -/
def fixedFrameDerivative : zeroTraceDerivatives (U := U) T hT →L[ℝ] TimeLp T E :=
  (productDerivative T hT Q Q₁).comp (zeroTraceDerivatives (U := U) T hT).subtypeL

/-- The actual physical displacement associated to a fixed coordinate derivative. -/
def fixedFramePrimitive : zeroTraceDerivatives (U := U) T hT →L[ℝ] TimeLp T E :=
  (primitiveTimeLp T hT).comp (fixedFrameDerivative T hT Q Q₁)

/-- The transported Dirichlet operator on the fixed coordinate Hilbert space. -/
def fixedFrameOperator :
    zeroTraceDerivatives (U := U) T hT →L[ℝ] zeroTraceDerivatives (U := U) T hT :=
  (fixedFrameDerivative T hT Q Q₁).adjoint.comp
    ((dirichletOperator (primitiveTimeLp T hT) (timeMultiplier T hT H)).comp
      (fixedFrameDerivative T hT Q Q₁))

/-- The transported operator has exactly the source displacement form. -/
theorem fixedFrameOperator_inner (u v : zeroTraceDerivatives (U := U) T hT) :
    ⟪fixedFrameOperator T hT Q Q₁ H u, v⟫_ℝ =
      ⟪fixedFrameDerivative T hT Q Q₁ u, fixedFrameDerivative T hT Q Q₁ v⟫_ℝ -
      ⟪timeMultiplier T hT H (fixedFramePrimitive T hT Q Q₁ u),
        fixedFramePrimitive T hT Q Q₁ v⟫_ℝ := by
  change ⟪(fixedFrameDerivative T hT Q Q₁).adjoint
    (dirichletOperator (primitiveTimeLp T hT) (timeMultiplier T hT H)
      (fixedFrameDerivative T hT Q Q₁ u)), v⟫_ℝ = _
  rw [adjoint_inner_left, dirichletOperator_inner]
  rfl

variable (c : ℝ) (hc : 0 < c) (hQ : ∀ t x, c * ‖x‖^2 ≤ ‖Q t x‖^2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖^2)
  (hsmall : K * (T^2/2) ≤ 1/2)

/-- A polynomial quantitative coercivity constant on the fixed coordinate space. -/
def fixedCoercivity : ℝ := (transportCost T Q Q₁ c)⁻¹ ^ 2 / 2

omit [CompleteSpace U] [CompleteSpace E] in
include hT hc in
/-- The transported coercivity constant is strictly positive. -/
theorem fixedCoercivity_pos : 0 < fixedCoercivity T Q Q₁ c := by
  unfold fixedCoercivity
  exact div_pos (pow_pos (inv_pos.mpr (transportCost_pos T hT Q Q₁ c hc)) 2) (by norm_num)

include hc hQ hd K hK hH hsmall in
/-- The actual transported form is coercive, with a proved coefficient-only constant. -/
theorem fixedFrameOperator_coercive (v : zeroTraceDerivatives (U := U) T hT) :
    fixedCoercivity T Q Q₁ c * ‖v‖^2 ≤ ⟪fixedFrameOperator T hT Q Q₁ H v, v⟫_ℝ := by
  have hlow := productDerivative_norm_sq_lower T hT Q Q₁ c hc hQ hd (v : TimeLp T U)
  have hphys := dirichletOperator_coercive (primitiveTimeLp T hT) (timeMultiplier T hT H)
    (T^2/2) K hK (primitiveTimeLp_norm_sq_le T hT)
    (timeMultiplier_quadratic_upper T hT H K hH) hsmall (fixedFrameDerivative T hT Q Q₁ v)
  calc
    fixedCoercivity T Q Q₁ c * ‖v‖^2 =
        (1/2 : ℝ) * ((transportCost T Q Q₁ c)⁻¹ ^ 2 * ‖v‖^2) := by
      unfold fixedCoercivity
      ring
    _ ≤ (1/2 : ℝ) * ‖fixedFrameDerivative T hT Q Q₁ v‖^2 :=
      mul_le_mul_of_nonneg_left hlow (by norm_num)
    _ ≤ ⟪fixedFrameOperator T hT Q Q₁ H v, v⟫_ℝ := by
      change _ ≤ ⟪(fixedFrameDerivative T hT Q Q₁).adjoint
        (dirichletOperator (primitiveTimeLp T hT) (timeMultiplier T hT H)
          (fixedFrameDerivative T hT Q Q₁ v)), v⟫_ℝ
      rw [adjoint_inner_left]
      exact hphys

/-- The genuine fixed-space inverse, constructed from the transported coercive form. -/
def fixedFrameSolver : TimeLp T E →L[ℝ] zeroTraceDerivatives (U := U) T hT :=
  (coerciveInverse (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
    (fixedCoercivity_pos T hT Q Q₁ c hc)
    (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)).comp
      (-(fixedFramePrimitive T hT Q Q₁).adjoint)

/-- The actual fixed-space solution obeys the entire source variational form. -/
theorem fixedFrameSolver_weak (f : TimeLp T E) (v : zeroTraceDerivatives (U := U) T hT) :
    let u := fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall f
    ⟪fixedFrameDerivative T hT Q Q₁ u, fixedFrameDerivative T hT Q Q₁ v⟫_ℝ -
      ⟪timeMultiplier T hT H (fixedFramePrimitive T hT Q Q₁ u),
        fixedFramePrimitive T hT Q Q₁ v⟫_ℝ = -⟪f, fixedFramePrimitive T hT Q Q₁ v⟫_ℝ := by
  dsimp only
  rw [← fixedFrameOperator_inner]
  change ⟪fixedFrameOperator T hT Q Q₁ H
    (coerciveInverse (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
      (fixedCoercivity_pos T hT Q Q₁ c hc)
      (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)
      (-(fixedFramePrimitive T hT Q Q₁).adjoint f)), v⟫_ℝ = _
  rw [operator_inverse_apply, inner_neg_left, adjoint_inner_left]

/-- The fixed-space variational inverse is unique. -/
theorem fixedFrameSolver_unique (f : TimeLp T E) (u : zeroTraceDerivatives (U := U) T hT)
    (hu : ∀ v : zeroTraceDerivatives (U := U) T hT,
      ⟪fixedFrameDerivative T hT Q Q₁ u, fixedFrameDerivative T hT Q Q₁ v⟫_ℝ -
        ⟪timeMultiplier T hT H (fixedFramePrimitive T hT Q Q₁ u),
          fixedFramePrimitive T hT Q Q₁ v⟫_ℝ = -⟪f, fixedFramePrimitive T hT Q Q₁ v⟫_ℝ) :
    u = fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall f := by
  apply (coerciveEquiv (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
    (fixedCoercivity_pos T hT Q Q₁ c hc)
    (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)).injective
  simp only [coerciveEquiv_apply]
  apply ext_inner_right ℝ
  intro v
  rw [fixedFrameOperator_inner, hu, fixedFrameOperator_inner, fixedFrameSolver_weak]

/-- The new fixed-space inverse is exactly the coordinates of the original
physical transverse solve, rather than a separate unconnected construction. -/
theorem fixedFrameSolver_eq_transverse (m : Icc (0 : ℝ) T → E)
    (hTangent : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (f : TimeLp T E) :
    fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall f =
      transverseBackward T hT Q Q₁ c hc hQ hd m
        (transverseSolver T hT m H K hK hH hsmall f) := by
  symm
  apply fixedFrameSolver_unique T hT Q Q₁ H c hc hQ hd K hK hH hsmall
  intro v
  let u := transverseSolver T hT m H K hK hH hsmall f
  have h := transverseSolver_weak T hT m H K hK hH hsmall f
    (transverseForward T hT Q Q₁ hd m hTangent v)
  have hu := congrArg (fun z : transverseDerivatives T hT m => (z : TimeLp T E))
    (transverseForward_backward T hT Q Q₁ c hc hQ hd m hTangent hRange u)
  change fixedFrameDerivative T hT Q Q₁ (transverseBackward T hT Q Q₁ c hc hQ hd m u) =
    (u : TimeLp T E) at hu
  change ⟪fixedFrameDerivative T hT Q Q₁ (transverseBackward T hT Q Q₁ c hc hQ hd m u),
      fixedFrameDerivative T hT Q Q₁ v⟫_ℝ -
    ⟪timeMultiplier T hT H (primitiveTimeLp T hT
        (fixedFrameDerivative T hT Q Q₁ (transverseBackward T hT Q Q₁ c hc hQ hd m u))),
      fixedFramePrimitive T hT Q Q₁ v⟫_ℝ = _
  rw [hu]
  exact h

end EulerTransverseFixedSpaceInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual fixed-coordinate Dirichlet inverse satisfies the strong equation

This version uses the range of the frame directly. It applies to supported
spatial or cylinder L² spaces, where a pointwise transverse constraint must
not be replaced by orthogonality to a single Hilbert-space vector.
-/

noncomputable section

namespace EulerTransverseFixedStrong

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerTimeLp
  EulerTerminalTimePrimitive EulerVolterraConvolution EulerTimeH1OperatorProduct
  EulerTimeH1FrameTransport EulerTransverseFixedSpaceInverse
  EulerTransverseCoordinateRegularity EulerTransverseMomentumRegularity
  EulerTransverseStrongEquation EulerTransverseGramInverse

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (H : C(Icc (0 : ℝ) T,E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t v, ⟪H t v,v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2) ≤ 1/2)

/-- The actual derivative of the physical displacement from the fixed inverse. -/
def physicalDerivative : TimeLp T E →L[ℝ] TimeLp T E :=
  (fixedFrameDerivative T hT Q Q₁).comp
    (fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall)

theorem physicalDerivative_range (f : TimeLp T E) (t : Icc (0 : ℝ) T) :
    ∃ v : U, Q t v = realPrimitive T
      (physicalDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) t := by
  let w := fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall f
  refine ⟨terminalPrimitive T hT (w : TimeLp T U) t, ?_⟩
  exact (terminalPrimitive_productDerivative T hT Q Q₁ hd (w : TimeLp T U) t).symm

/-- The existing coordinate derivative is exactly the solved fixed-space field. -/
theorem coordinateDerivative_eq (f : TimeLp T E) :
    coordinateDerivative T hT Q Q₁ c hc hQ
      (physicalDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) =
      (fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall f : TimeLp T U) :=
  coordinateDerivative_productDerivative T hT Q Q₁ c hc hQ hd _

/-- Actual product tests supply the weak momentum identity for this inverse. -/
theorem momentum_weak (f : TimeLp T E) (v : TimeLp T U)
    (hv : initialTrace T hT v = 0) :
    ⟪momentum T hT Q (physicalDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall f),v⟫_ℝ =
      -⟪momentumForcing T hT Q Q₁ H
        (physicalDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) f,
        primitiveTimeLp T hT v⟫_ℝ := by
  apply momentum_weak_of_product_tests T hT Q Q₁ hd H
    (physicalDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) f v
  exact fixedFrameSolver_weak T hT Q Q₁ H c hc hQ hd K hK hH hsmall f ⟨v,hv⟩

variable (Q₂ : C(Icc (0 : ℝ) T,U →L[ℝ] E))
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))

include hd₁ hframe in
/-- A true H¹ coordinate velocity and equation (10) follow from the fixed
coercive solve. There is no assumed strong solution or ambient normal. -/
theorem exists_strong (hTpos : 0 < T) (f : TimeLp T E) :
    let u := physicalDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall f
    ∃ v : ℝ → U,
      AbsolutelyContinuousOnInterval v 0 T ∧
      (fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall f : ℝ → U) =ᵐ[timeMeasure T] v ∧
      (∀ᵐ t ∂timeMeasure T,
        HasDerivAt v (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) t) ∧
      ∀ᵐ t ∂timeMeasure T,
        gram (extendPath T hT Q t) (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) =
          (extendPath T hT Q t).adjoint (f t-(2 : ℝ) • extendPath T hT Q₁ t (v t)) := by
  let u := physicalDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall f
  obtain ⟨v,_,hv,hrep,_,hder,heq⟩ := exists_strong_of_weak_momentum T hT Q Q₁ Q₂ c hc hQ hd hd₁
    hTpos H u f (physicalDerivative_range T hT Q Q₁ H c hc hQ hd K hK hH hsmall f)
    hframe (momentum_weak T hT Q Q₁ H c hc hQ hd K hK hH hsmall f)
  refine ⟨v,hv,?_,hder,heq⟩
  change (coordinateDerivative T hT Q Q₁ c hc hQ
    (physicalDerivative T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) : ℝ → U) =ᵐ[timeMeasure T] v at hrep
  rw [coordinateDerivative_eq T hT Q Q₁ H c hc hQ hd K hK hH hsmall f] at hrep
  exact hrep

end EulerTransverseFixedStrong
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Continuous coordinate velocity of the actual fixed Dirichlet inverse

The acceleration is constructed by the true Gram inverse. The weak solve
proves it is the derivative of the solved coordinate velocity; bounded H¹
reconstruction then supplies the actual continuous history path.
-/

noncomputable section

namespace EulerTransverseFixedEvolution

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerTimeLp
  EulerTerminalTimePrimitive EulerVolterraConvolution EulerTimeH1OperatorProduct
  EulerTimeH1FrameTransport EulerTransverseFixedSpaceInverse EulerTransverseFixedStrong
  EulerTransverseCoordinateRegularity EulerTransverseMomentumRegularity
  EulerTransverseStrongEquation EulerTransverseGramInverse EulerTransverseGramPath
  EulerTimeLpGramInverse EulerTimeH1Reconstruction

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (H : C(Icc (0 : ℝ) T,E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t v, ⟪H t v,v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2) ≤ 1/2)

def velocityLp : TimeLp T E →L[ℝ] TimeLp T U :=
  (zeroTraceDerivatives (U := U) T hT).subtypeL.comp
    (fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall)

def accelerationLp : TimeLp T E →L[ℝ] TimeLp T U :=
  (gramSolver T hT Q c hc hQ).comp ((timeMultiplier T hT Q).adjoint.comp
    (ContinuousLinearMap.id ℝ (TimeLp T E)-(2 : ℝ) • (timeMultiplier T hT Q₁).comp
      (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall)))

def velocityPath : TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T,U) :=
  (valuePart T hT).comp (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall)+
    (derivativePart T hT).comp (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall)

theorem velocityLp_zero_trace (f : TimeLp T E) :
    initialTrace T hT (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) = 0 :=
  (fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall f).property

theorem accelerationLp_ae (f : TimeLp T E) :
    (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f : ℝ → U) =ᵐ[timeMeasure T]
      fun t => gramInverse (Q (projIcc 0 T hT t)) c hc (hQ (projIcc 0 T hT t))
        ((Q (projIcc 0 T hT t)).adjoint (f t-(2 : ℝ) • Q₁ (projIcc 0 T hT t)
          (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t))) := by
  let v := velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f
  let w := f-(2 : ℝ) • timeMultiplier T hT Q₁ v
  change (gramSolver T hT Q c hc hQ ((timeMultiplier T hT Q).adjoint w) : ℝ → U) =ᵐ[timeMeasure T] _
  rw [gramSolver_eq_multiplier]
  filter_upwards [timeMultiplier_ae T hT (gramInversePath T Q c hc hQ)
      ((timeMultiplier T hT Q).adjoint w), momentum_ae T hT Q w,
    Lp.coeFn_sub f ((2 : ℝ) • timeMultiplier T hT Q₁ v),
    Lp.coeFn_smul (2 : ℝ) (timeMultiplier T hT Q₁ v),timeMultiplier_ae T hT Q₁ v]
      with t ha hm hw hs hv
  change w t = _ at hw
  change ((timeMultiplier T hT Q).adjoint w) t = _ at hm
  rw [ha,hm,hw,Pi.sub_apply,hs,Pi.smul_apply,hv]
  rfl

theorem accelerationLp_equation (f : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T,
      gram (extendPath T hT Q t) (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t) =
        (extendPath T hT Q t).adjoint (f t-(2 : ℝ) • extendPath T hT Q₁ t
          (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t)) := by
  filter_upwards [accelerationLp_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall f] with t ht
  change gram (Q (projIcc 0 T hT t)) _ = _
  rw [ht]
  exact gram_inverse_apply _ c hc (hQ (projIcc 0 T hT t)) _

variable (Q₂ : C(Icc (0 : ℝ) T,U →L[ℝ] E))
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))

include hd₁ hframe in
theorem velocityLp_h1 (hTpos : 0 < T) (f : TimeLp T E) :
    ∃ v : ℝ → U, AbsolutelyContinuousOnInterval v 0 T ∧
      (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f : ℝ → U) =ᵐ[timeMeasure T] v ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt v (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t) t := by
  obtain ⟨v,hv,hrep,hder,heq⟩ := EulerTransverseFixedStrong.exists_strong T hT Q Q₁ H c hc hQ
    hd K hK hH hsmall Q₂ hd₁ hframe hTpos f
  refine ⟨v,hv,hrep,?_⟩
  filter_upwards [hder,heq,hrep,accelerationLp_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall f]
    with t hdt het hvt hat
  dsimp only [extendPath] at het
  have hi := congrArg (gramInverse (Q (projIcc 0 T hT t)) c hc (hQ (projIcc 0 T hT t))) het
  rw [inverse_gram_apply] at hi
  change (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) t = v t at hvt
  rw [← hvt,← hat] at hi
  rw [← hi]
  exact hdt

theorem velocityPath_eq (hTpos : 0 < T) (f : TimeLp T E) (v : ℝ → U)
    (hv : AbsolutelyContinuousOnInterval v 0 T)
    (hrep : (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f : ℝ → U) =ᵐ[timeMeasure T] v)
    (hder : ∀ᵐ t ∂timeMeasure T,
      HasDerivAt v (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t) t)
    (t : Icc (0 : ℝ) T) :
    velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t = v t :=
  reconstruction_eq_path T hTpos _ _ v hv hrep hder t

include hd₁ hframe in
theorem velocityPath_ae (hTpos : 0 < T) (f : TimeLp T E) :
    (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f : ℝ → U) =ᵐ[timeMeasure T]
      extendPath T hT (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) := by
  obtain ⟨v,hv,hrep,hder⟩ := velocityLp_h1 T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe hTpos f
  filter_upwards [hrep,ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [ht]
  change v t = velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f (projIcc 0 T hT t)
  rw [projIcc_of_mem hT hmem]
  exact (velocityPath_eq T hT Q Q₁ H c hc hQ hd K hK hH hsmall hTpos f v hv hrep hder ⟨t,hmem⟩).symm

end EulerTransverseFixedEvolution
end
end EulerChunkUnit


