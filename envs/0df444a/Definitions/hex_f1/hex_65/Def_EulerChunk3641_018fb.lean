-- Prove2me | Definitions.hex_f1.hex_65.Def_EulerChunk3641_018fb
-- name    : EulerChunk3641_018fb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:06:37.144902+00:00
-- url     : https://prove2.me/theorems/f16540f8-67bf-581f-8986-6639b8cc8e6c
-- title:
--   EulerChunk3641_018fb
-- statement:
--   EulerChunk3641_018fb-REPAIRED is the next chunk of the Euler equation development (POST-SEQUENCE row116, order idx132, pred 018fa row115), importing only the published server module Def_EulerChunk3641_018fa (sole L1 SERVER; PUBLISHED run503 2nd poll, job 76810723, tid 71d99b55-3477-506f-af19-55f48cd967f1, server sha 77153766) plus Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff (repair import: ContDiffAt.localInverse homed there; sole-L1 form EXIT1 unknown identifier per report-018fbstaging.md). It carries the EulerChunkUnit sections verbatim from the canonical chunk_018fb modulo imports (131 canonical imports stripped incl trailing-import trap, body byte-identical from first section; metadata FULL64==disk). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018fa; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate503 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_018fb (4.5s) WALL 6.47s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted, gate-copied pre-build; scoped sandbox-clear), FULL64 recomputed fresh == keeper metadata handoffs/euler/018fb-successor/metadata.json. NEVER post e390db9d sole-L1 superseded (17816B EXIT1). Gate order ...018eb->018fa->018fb, one step per run.

import Definitions.hex_71.hex_d9.Def_EulerChunk3641_018fa
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

section EulerChunkUnit

/-! A graph-tangent lifted velocity has the same ordinary divergence
as its three-dimensional graph restriction. This identifies the
volume-preservation hypothesis for the actual physical-label flow. -/

noncomputable section

namespace EulerGraphInvariantFlow

open ContinuousLinearMap EulerLiftedGradientSpace

variable (k : ℝ) (m : Vector3) (f : LiftTangent → LiftTangent)

def graphVelocity (x : Vector3) : Vector3 := (f (graphLinear k m x)).1

theorem graphVelocity_trace (hf : Differentiable ℝ f)
    (hgraph : ∀ z, graphConstraint k m (f z)=0) (x : Vector3) :
    LinearMap.trace ℝ Vector3 (fderiv ℝ (graphVelocity k m f) x).toLinearMap =
      LinearMap.trace ℝ LiftTangent (fderiv ℝ f (graphLinear k m x)).toLinearMap := by
  let J := graphLinear k m
  let F := fst ℝ Vector3 ℝ
  let D := fderiv ℝ f (J x)
  have hfun : (J.comp F) ∘ f = f := by
    funext z
    apply Prod.ext
    · rfl
    · exact (sub_eq_zero.mp (hgraph z)).symm
  have hD : D = J.comp (F.comp D) := by
    have hd := ((J.comp F).hasFDerivAt.comp (J x) (hf (J x)).hasFDerivAt).fderiv
    rw [hfun] at hd
    exact hd
  have hg := (F.hasFDerivAt.comp x ((hf (J x)).hasFDerivAt.comp x J.hasFDerivAt)).fderiv
  change fderiv ℝ (graphVelocity k m f) x = F.comp (D.comp J) at hg
  rw [hg]
  calc
    _ = LinearMap.trace ℝ LiftTangent (J.comp (F.comp D)).toLinearMap :=
      LinearMap.trace_comp_comm' J.toLinearMap (F.comp D).toLinearMap
    _ = LinearMap.trace ℝ LiftTangent D.toLinearMap := by rw [← hD]

theorem graphVelocity_trace_zero (hf : Differentiable ℝ f)
    (hgraph : ∀ z, graphConstraint k m (f z)=0)
    (hdiv : ∀ z, LinearMap.trace ℝ LiftTangent (fderiv ℝ f z).toLinearMap=0)
    (x : Vector3) :
    LinearMap.trace ℝ Vector3 (fderiv ℝ (graphVelocity k m f) x).toLinearMap=0 := by
  rw [graphVelocity_trace k m f hf hgraph]
  exact hdiv _

end EulerGraphInvariantFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! Construction of the flow and its continuous inverse from a genuine
bounded continuous velocity on the prescribed finite time interval.
Endpoint extension only defines the auxiliary velocity outside that
interval; all stated ODE identities use the original velocity. -/

noncomputable section

open Set Metric
open scoped Topology NNReal BoundedContinuousFunction

namespace EulerBoundedLipschitzFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ofTimeInterval (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, E →ᵇ E)) (K : ℝ≥0)
    (hLip : ∀ t, LipschitzWith K (u t)) : Data E where
  velocity t x := u (projIcc 0 T hT t) x
  continuous := by fun_prop
  lipschitzConstant := K
  lipschitz t := hLip (projIcc 0 T hT t)
  speedBound := ‖u‖₊
  speed t x := ((u (projIcc 0 T hT t)).norm_coe_le_norm x).trans
    (u.norm_coe_le_norm (projIcc 0 T hT t))

omit [NormedSpace ℝ E] in
@[simp] theorem ofTimeInterval_velocity (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, E →ᵇ E)) (K : ℝ≥0)
    (hLip : ∀ t, LipschitzWith K (u t)) (t : Icc (0 : ℝ) T) (x : E) :
    (ofTimeInterval T hT u K hLip).velocity t x = u t x := by
  simp only [ofTimeInterval, projIcc_of_mem _ t.property]

variable [CompleteSpace E]

/-- The actual finite-time flow has an actual two-sided continuous inverse.
No flow map, inverse map or ODE solution is assumed. -/
theorem exists_flow_and_inverse (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, E →ᵇ E)) (K : ℝ≥0)
    (hLip : ∀ t, LipschitzWith K (u t)) :
    ∃ X Y : ℝ → E → E,
      (∀ x, X 0 x = x) ∧ (∀ x, Y 0 x = x) ∧
      Continuous (Function.uncurry X) ∧ Continuous (Function.uncurry Y) ∧
      (∀ t x, Y t (X t x) = x) ∧ (∀ t x, X t (Y t x) = x) ∧
      (∀ (t : Icc (0 : ℝ) T) x,
        HasDerivAt (fun s => X s x) (u t (X t x)) t) ∧
      (∀ (t : Icc (0 : ℝ) T) x, dist (X t x) x ≤ ‖u‖*|t.1|) := by
  let V := ofTimeInterval T hT u K hLip
  refine ⟨V.forward, V.backward, V.forward_zero, V.backward_zero,
    V.forward_joint_continuous, V.backward_joint_continuous,
    V.backward_forward, V.forward_backward, ?_, ?_⟩
  · intro t x
    have h := V.forward_hasDerivAt t x
    simpa only [V, ofTimeInterval_velocity] using h
  · intro t x
    exact V.forward_displacement t x

end EulerBoundedLipschitzFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! A continuous, already constructed solution of a smooth identity is
smooth when the derivative in its value variable is invertible. The local
inverse theorem proves regularity; no new solution is postulated. -/

noncomputable section

open Filter Function
open scoped Topology ContDiff

namespace EulerSmoothImplicitLift

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffAt_of_identity
    (Y : P → E) (G : E → F) (H : P → F) (x : P) (n : ℕ∞ω)
    (hn : n ≠ 0) (hY : ContinuousAt Y x)
    (hG : ContDiffAt ℝ n G (Y x)) (hH : ContDiffAt ℝ n H x)
    (L : E ≃L[ℝ] F) (hL : HasFDerivAt G (L : E →L[ℝ] F) (Y x))
    (heq : ∀ y, G (Y y) = H y) : ContDiffAt ℝ n Y x := by
  let J := hG.localInverse hL hn
  have hJ : ContDiffAt ℝ n J (H x) := by
    rw [← heq x]
    exact hG.to_localInverse hL hn
  have hleft : ∀ᶠ z in 𝓝 (Y x), J (G z) = z :=
    (hG.hasStrictFDerivAt' hL hn).eventually_left_inverse
  have he : Y =ᶠ[𝓝 x] J ∘ H := by
    filter_upwards [hY.tendsto.eventually hleft] with y hy
    change Y y = J (H y)
    rw [← heq y]
    exact hy.symm
  exact (hJ.comp x hH).congr_of_eventuallyEq he

end EulerSmoothImplicitLift
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Smooth dependence of the constructed flow on its initial position

The actual Picard flow is a continuous family of paths. Its integral
equation is inverted locally on the path Banach space: the derivative is
the genuine Volterra operator, whose two-sided inverse was constructed
from the linear ODE. This proves smooth label dependence at every order.
-/

noncomputable section


open scoped ContDiff BoundedContinuousFunction NNReal

namespace EulerSmoothBanachFlow

open Set EulerContinuousTimeIntegral
  EulerBoundedLipschitzFlow EulerLinearDuhamel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

omit [CompleteSpace E] in
theorem velocity_lipschitz (t : Icc (0 : ℝ) T) :
    LipschitzWith ‖A.derivative.field‖₊ (A.field t : E → E) := by
  apply lipschitzWith_of_nnnorm_fderiv_le ((A.smooth t).differentiable (by simp))
  intro x
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ (A.field t : E → E) x‖ ≤ ‖A.derivative.field‖
  rw [← A.derivativeField_eq]
  exact ((A.derivative.field t).norm_coe_le_norm x).trans
    (A.derivative.field.norm_coe_le_norm t)

def flowData : EulerBoundedLipschitzFlow.Data E :=
  ofTimeInterval T hT A.field ‖A.derivative.field‖₊ (velocity_lipschitz T A)

def pathFamily : C(E, C(Icc (0 : ℝ) T, E)) :=
  (⟨fun p : E × Icc (0 : ℝ) T => (flowData T hT A).forward p.2 p.1,
    (flowData T hT A).forward_joint_continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩ :
        C(E × Icc (0 : ℝ) T, E)).curry

@[simp] theorem pathFamily_apply (x : E) (t : Icc (0 : ℝ) T) :
    pathFamily T hT A x t = (flowData T hT A).forward t x := rfl

def pathOperator (u : C(Icc (0 : ℝ) T, E)) : C(Icc (0 : ℝ) T, E) :=
  u - EulerContinuousTimeIntegral.integral T hT (A.superposition u)

theorem pathOperator_contDiff : ContDiff ℝ ∞ (pathOperator T hT A) := by
  have hI := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) T, E)) (F := C(Icc (0 : ℝ) T, E))
    (EulerContinuousTimeIntegral.integral T hT)
  exact contDiff_id.sub (ContDiff.comp
    (g := EulerContinuousTimeIntegral.integral T hT) (f := A.superposition)
    hI A.superposition_contDiff)

theorem pathOperator_hasFDerivAt (u : C(Icc (0 : ℝ) T, E)) :
    HasFDerivAt (pathOperator T hT A)
      (volterraOperator T hT (A.derivative.superposition u)) u := by
  have hI : HasFDerivAt
      (EulerContinuousTimeIntegral.integral T hT :
        C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E))
      (EulerContinuousTimeIntegral.integral T hT) (A.superposition u) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
      (E := C(Icc (0 : ℝ) T, E)) (F := C(Icc (0 : ℝ) T, E))
      (x := A.superposition u) (EulerContinuousTimeIntegral.integral (E := E) T hT)
  exact (hasFDerivAt_id u).sub (HasFDerivAt.comp
    (E := C(Icc (0 : ℝ) T, E)) (F := C(Icc (0 : ℝ) T, E))
    (G := C(Icc (0 : ℝ) T, E)) u hI (A.superposition_hasFDerivAt u))

theorem pathFamily_hasDerivWithinAt (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => (flowData T hT A).forward s x)
      (A.superposition (pathFamily T hT A x) t) (Icc (0 : ℝ) T) t := by
  have h := (flowData T hT A).forward_hasDerivAt t x
  have hv : (flowData T hT A).velocity t ((flowData T hT A).forward t x) =
      A.superposition (pathFamily T hT A x) t := by
    change (ofTimeInterval T hT A.field ‖A.derivative.field‖₊ (velocity_lipschitz T A)).velocity
      t ((flowData T hT A).forward t x) = _
    rw [ofTimeInterval_velocity]
    rfl
  rw [hv] at h
  exact h.hasDerivWithinAt

theorem pathFamily_integral (x : E) :
    pathFamily T hT A x = (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) x +
      EulerContinuousTimeIntegral.integral T hT (A.superposition (pathFamily T hT A x)) := by
  apply ContinuousMap.ext
  intro t
  have h := eq_initial_add_integral T hT (A.superposition (pathFamily T hT A x))
    (fun s => (flowData T hT A).forward s x) (pathFamily_hasDerivWithinAt T hT A x) t
  change (flowData T hT A).forward t x = x +
    EulerContinuousTimeIntegral.integral T hT (A.superposition (pathFamily T hT A x)) t
  simpa only [(flowData T hT A).forward_zero] using h

theorem pathOperator_pathFamily (x : E) :
    pathOperator T hT A (pathFamily T hT A x) =
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) x :=
  sub_eq_iff_eq_add.mpr (pathFamily_integral T hT A x)

/-- The actual nonlinear flow has smooth dependence on its initial point,
in the uniform path norm on the whole prescribed time interval. -/
theorem pathFamily_contDiff : ContDiff ℝ ∞ (pathFamily T hT A) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let U := constructedEvolution T hT (A.derivative.superposition (pathFamily T hT A x))
  have hconst := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := E) (F := C(Icc (0 : ℝ) T, E))
    (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T))
  apply EulerSmoothImplicitLift.contDiffAt_of_identity
    (pathFamily T hT A) (pathOperator T hT A)
    (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) x ∞ (by simp)
    (pathFamily T hT A).continuous.continuousAt (pathOperator_contDiff T hT A).contDiffAt
    hconst.contDiffAt U.volterraEquiv
  · exact pathOperator_hasFDerivAt T hT A (pathFamily T hT A x)
  · exact pathOperator_pathFamily T hT A

theorem forward_contDiff (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (fun x => (flowData T hT A).forward t x) := by
  exact (ContinuousMap.evalCLM ℝ t).contDiff.comp (pathFamily_contDiff T hT A)

end EulerSmoothBanachFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! An actual continuous inverse has the inverse Jacobian as its derivative.
This is the easy half of the inverse function theorem; no differentiability
of the inverse is an independent assumption. -/

noncomputable section

open scoped Topology

namespace EulerContinuousInverseDerivative

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasFDerivAt_inverse
    (X : F → E) (Y : E → F) (x : E)
    (J : F →L[ℝ] E) (I : E →L[ℝ] F)
    (hY : ContinuousAt Y x) (hX : HasFDerivAt X J (Y x))
    (hXY : ∀ᶠ y in 𝓝 x, X (Y y) = y)
    (hI : Function.LeftInverse I J) : HasFDerivAt Y I x := by
  have h := HasFDerivAt.of_comp_of_leftInverse (f'symm := I)
    hY hX (hasFDerivAt_id x) hXY hI
  simpa only [ContinuousLinearMap.comp_id] using h

end EulerContinuousInverseDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The genuine invertible Jacobian of the constructed nonlinear flow

Differentiating the path-space equation identifies its derivative with
the actual homogeneous linear evolution. The already constructed inverse
flow is therefore differentiable and smooth; its derivative is the actual
inverse fundamental operator, without an independent inverse assumption.
-/

noncomputable section


open scoped ContDiff Topology

namespace EulerSmoothBanachFlow

open Set EulerContinuousTimeIntegral EulerLinearDuhamel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

def jacobianEvolution (x : E) :
    Evolution T hT (A.derivative.superposition (pathFamily T hT A x)) :=
  constructedEvolution T hT (A.derivative.superposition (pathFamily T hT A x))

private theorem volterra_initialOperator {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}
    (U : Evolution T hT B) (v : E) :
    volterraOperator T hT B (U.initialOperator v) =
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) v := by
  have h := U.solution_integral 0 v
  rw [U.solution_eq_operators, map_zero, add_zero, add_zero] at h
  exact sub_eq_iff_eq_add.mpr h

theorem pathFamily_fderiv (x : E) :
    fderiv ℝ (pathFamily T hT A) x = (jacobianEvolution T hT A x).initialOperator := by
  have hp := ((pathFamily_contDiff T hT A).differentiable (by simp) x).hasFDerivAt
  have hc := (pathOperator_hasFDerivAt T hT A (pathFamily T hT A x)).comp x hp
  have he : (pathOperator T hT A) ∘ pathFamily T hT A =
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) :=
    funext (pathOperator_pathFamily T hT A)
  rw [he] at hc
  have hconst := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (E := E) (F := C(Icc (0 : ℝ) T,E)) (x := x)
    (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T))
  have hD := hc.unique hconst
  apply ContinuousLinearMap.ext
  intro v
  apply (jacobianEvolution T hT A x).volterraOperator_injective
  rw [volterra_initialOperator]
  exact congrArg (fun L : E →L[ℝ] C(Icc (0 : ℝ) T,E) => L v) hD

theorem jacobianEvolution_backward_initial (x : E) :
    (jacobianEvolution T hT A x).backward ⟨0,le_rfl,hT⟩ = ContinuousLinearMap.id ℝ E := by
  have h := (jacobianEvolution T hT A x).backward_forward ⟨0,le_rfl,hT⟩
  simpa only [jacobianEvolution, constructedEvolution_initial, ContinuousLinearMap.comp_id] using h

theorem initialOperator_evaluation (x : E) (t : Icc (0 : ℝ) T) :
    (ContinuousMap.evalCLM ℝ t).comp (jacobianEvolution T hT A x).initialOperator =
      (jacobianEvolution T hT A x).forward t := by
  apply ContinuousLinearMap.ext
  intro v
  change (jacobianEvolution T hT A x).forward t
    ((jacobianEvolution T hT A x).backward ⟨0,le_rfl,hT⟩ v) = _
  rw [jacobianEvolution_backward_initial, ContinuousLinearMap.id_apply]

theorem forward_hasFDerivAt_label (t : Icc (0 : ℝ) T) (x : E) :
    HasFDerivAt (fun y => (flowData T hT A).forward t y)
      ((jacobianEvolution T hT A x).forward t) x := by
  have h := (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp x
    (((pathFamily_contDiff T hT A).differentiable (by simp) x).hasFDerivAt)
  rw [pathFamily_fderiv, initialOperator_evaluation] at h
  exact h

theorem forward_fderiv (t : Icc (0 : ℝ) T) (x : E) :
    fderiv ℝ (fun y => (flowData T hT A).forward t y) x =
      (jacobianEvolution T hT A x).forward t :=
  (forward_hasFDerivAt_label T hT A t x).fderiv

def jacobianEquiv (t : Icc (0 : ℝ) T) (x : E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse ((jacobianEvolution T hT A x).forward t)
    ((jacobianEvolution T hT A x).backward t)
    (fun v => congrArg (fun L : E →L[ℝ] E => L v)
      ((jacobianEvolution T hT A x).backward_forward t))
    (fun v => congrArg (fun L : E →L[ℝ] E => L v)
      ((jacobianEvolution T hT A x).forward_backward t))

theorem backward_hasFDerivAt_label (t : Icc (0 : ℝ) T) (x : E) :
    HasFDerivAt (fun y => (flowData T hT A).backward t y)
      ((jacobianEvolution T hT A ((flowData T hT A).backward t x)).backward t) x := by
  apply EulerContinuousInverseDerivative.hasFDerivAt_inverse
    (fun y => (flowData T hT A).forward t y) (fun y => (flowData T hT A).backward t y) x
    ((jacobianEvolution T hT A ((flowData T hT A).backward t x)).forward t)
  · exact ((flowData T hT A).backward_joint_continuous.comp
      (continuous_const.prodMk continuous_id)).continuousAt
  · exact forward_hasFDerivAt_label T hT A t _
  · exact Filter.Eventually.of_forall ((flowData T hT A).forward_backward t)
  · intro v
    exact congrArg (fun L : E →L[ℝ] E => L v)
      ((jacobianEvolution T hT A ((flowData T hT A).backward t x)).backward_forward t)

theorem backward_contDiff (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (fun y => (flowData T hT A).backward t y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  apply EulerSmoothImplicitLift.contDiffAt_of_identity
    (fun y => (flowData T hT A).backward t y)
    (fun y => (flowData T hT A).forward t y) id x ∞ (by simp)
    (((flowData T hT A).backward_joint_continuous.comp
      (continuous_const.prodMk continuous_id)).continuousAt)
    (forward_contDiff T hT A t).contDiffAt contDiff_id.contDiffAt
    (jacobianEquiv T hT A t ((flowData T hT A).backward t x))
  · exact forward_hasFDerivAt_label T hT A t _
  · exact (flowData T hT A).forward_backward t

end EulerSmoothBanachFlow
end
end EulerChunkUnit


