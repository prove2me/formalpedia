-- Prove2me | Definitions.hex_9c.hex_5e.Def_EulerChunk3641_018g
-- name    : EulerChunk3641_018g
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:10:07.79605+00:00
-- url     : https://prove2.me/theorems/9c5e189d-c947-5d1b-bc52-3950546b57e0
-- title:
--   EulerChunk3641_018g
-- statement:
--   EulerChunk3641_018g is the next chunk of the Euler equation development (POST-SEQUENCE row117, order idx133, pred 018fb row116), importing only the published server module Def_EulerChunk3641_018fb (sole L1 SERVER; PUBLISHED run505 2nd poll, job a88b02d9, tid f16540f8-67bf-581f-8986-6639b8cc8e6c, server sha 6a489fc6) with NO header repair needed per report-018gstaging.md Status COMPLETE sole-L1 (keeper EXIT0). It carries the EulerChunkUnit sections verbatim from the canonical chunk_018g modulo imports (132 canonical imports stripped, body byte-identical from first section; metadata FULL64==disk). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018fb exactly as in 018fb submit metadata run503; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate505 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_018g (4.0s) WALL 6.27s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted, gate-copied pre-build; scoped sandbox-clear), FULL64 recomputed fresh == keeper metadata handoffs/euler/018g-successor/metadata.json. NEVER post e390db9d sole-L1-018fb superseded (17816B EXIT1). Gate order ...018fa->018fb->018g, one step per run.

import Definitions.hex_f1.hex_65.Def_EulerChunk3641_018fb

section EulerChunkUnit

/-! Jacobi's formula in every finite dimension, and determinant preservation
for the actual linear evolution with trace-free coefficient. -/

noncomputable section


namespace EulerLinearEvolutionDeterminant

open Set Matrix EulerVolterraConvolution EulerLinearDuhamel
open scoped Matrix.Norms.Elementwise

private def determinantRows (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

theorem matrixJacobi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F M : ℝ → Matrix ι ι ℝ) (S : Set ℝ) (t : ℝ)
    (hF : HasDerivWithinAt F (M t * F t) S t) :
    HasDerivWithinAt (fun s => (F s).det) ((M t).trace * (F t).det) S t := by
  have h := (determinantRows ι).hasFDerivAt (F t) |>.comp_hasDerivWithinAt t hF
  have he : (determinantRows ι).linearDeriv (F t) (M t * F t) =
      (M t).trace * (F t).det := by
    calc
      _ = ∑ i, ((F t).updateRow i ((M t * F t) i)).det :=
        (determinantRows ι).linearDeriv_apply (fun i j => F t i j)
          (fun i j => (M t * F t) i j)
      _ = _ := ?_
    rw [Matrix.trace, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hr : (M t * F t) i = ∑ j, M t i j • F t j := by
      funext j
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hr, Matrix.det_updateRow_sum]
    rfl
  exact h.congr_deriv he

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def operatorCoordinates :
    (E →L[ℝ] E) →L[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  ((LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)).toLinearMap.comp
    (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

private theorem operatorCoordinates_comp (A B : E →L[ℝ] E) :
    operatorCoordinates (A.comp B) = operatorCoordinates A * operatorCoordinates B := by
  exact LinearMap.toMatrix_comp (Module.finBasis ℝ E) (Module.finBasis ℝ E)
    (Module.finBasis ℝ E) A.toLinearMap B.toLinearMap

private theorem operatorCoordinates_det (A : E →L[ℝ] E) :
    (operatorCoordinates A).det = A.det :=
  LinearMap.det_toMatrix (Module.finBasis ℝ E) A.toLinearMap

private theorem operatorCoordinates_trace (A : E →L[ℝ] E) :
    (operatorCoordinates A).trace = LinearMap.trace ℝ E A.toLinearMap :=
  (LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E) A.toLinearMap).symm

/-- The finite-dimensional Jacobi formula does not assume invertibility. -/
theorem operatorJacobi (F M : ℝ → (E →L[ℝ] E)) (S : Set ℝ) (t : ℝ)
    (hF : HasDerivWithinAt F ((M t).comp (F t)) S t) :
    HasDerivWithinAt (fun s => (F s).det)
      (LinearMap.trace ℝ E (M t).toLinearMap * (F t).det) S t := by
  have hc := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (E := E →L[ℝ] E)
    (F := Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (x := F t) (operatorCoordinates (E := E))
  have hm := HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ)
    (F := E →L[ℝ] E)
    (E := Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) t hc hF
  have hm' := hm.congr_deriv (operatorCoordinates_comp (M t) (F t))
  have h := matrixJacobi (fun s => operatorCoordinates (F s))
    (fun s => operatorCoordinates (M s)) S t hm'
  simpa only [operatorCoordinates_det, operatorCoordinates_trace] using h

end Operators

end EulerLinearEvolutionDeterminant

namespace EulerLinearDuhamel.Evolution

open Set EulerVolterraConvolution EulerLinearEvolutionDeterminant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}

theorem det_forward_eq_initial (U : Evolution T hT B)
    (htrace : ∀ t, LinearMap.trace ℝ E (B t).toLinearMap = 0)
    (t : Icc (0 : ℝ) T) : (U.forward t).det = (U.forward ⟨0,le_rfl,hT⟩).det := by
  have hd : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r => (extendPath T hT U.forward r).det) 0 (Icc 0 T) s := by
    intro s hs
    have hF := U.derivative ⟨s,hs⟩
    have h := operatorJacobi (extendPath T hT U.forward) (extendPath T hT B)
      (Icc 0 T) s (by
        simpa only [extendPath, projIcc_of_mem hT hs] using hF)
    simpa only [extendPath, projIcc_of_mem hT hs, htrace, zero_mul] using h
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun s hs => by simp) (convex_Icc (0 : ℝ) T)
    (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) t.property
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, extendPath,
    projIcc_of_mem hT t.property, projIcc_of_mem hT ⟨le_rfl,hT⟩] using h

end EulerLinearDuhamel.Evolution

namespace EulerLinearDuhamel

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem constructedEvolution_det_one (T : ℝ) (hT : 0 ≤ T)
    (B : C(Icc (0 : ℝ) T,E →L[ℝ] E))
    (htrace : ∀ t, LinearMap.trace ℝ E (B t).toLinearMap = 0)
    (t : Icc (0 : ℝ) T) : ((constructedEvolution T hT B).forward t).det = 1 := by
  rw [(constructedEvolution T hT B).det_forward_eq_initial htrace t,
    constructedEvolution_initial]
  exact LinearMap.det_id

end EulerLinearDuhamel
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual flow of a trace-free smooth bounded velocity preserves its
Jacobian determinant and Haar volume, in every finite dimension. -/

noncomputable section


namespace EulerSmoothBanachFlow

open Set MeasureTheory EulerLinearDuhamel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)
  (hdiv : ∀ t x, LinearMap.trace ℝ E (fderiv ℝ (A.field t : E → E) x).toLinearMap = 0)

include hdiv in
theorem jacobianEvolution_det_one (t : Icc (0 : ℝ) T) (x : E) :
    ((jacobianEvolution T hT A x).forward t).det = 1 := by
  apply constructedEvolution_det_one
  intro s
  change LinearMap.trace ℝ E (A.derivativeField s (pathFamily T hT A x s)).toLinearMap = 0
  rw [A.derivativeField_eq]
  exact hdiv s _

include hdiv in
theorem forward_det_one (t : Icc (0 : ℝ) T) (x : E) :
    (fderiv ℝ (fun y => (flowData T hT A).forward t y) x).det = 1 := by
  rw [forward_fderiv]
  exact jacobianEvolution_det_one T hT A hdiv t x

variable [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

include hdiv in
theorem forward_measurePreserving (t : Icc (0 : ℝ) T) :
    MeasurePreserving ((flowData T hT A).forward t) μ μ := by
  apply EulerDeformationVolume.measurePreserving_of_det_one μ
    ((flowData T hT A).forward t) (fun x => (jacobianEvolution T hT A x).forward t)
    (forward_hasFDerivAt_label T hT A t)
  · exact ((flowData T hT A).flowHomeomorph 0 t).bijective
  · exact jacobianEvolution_det_one T hT A hdiv t

include hdiv in
theorem backward_measurePreserving (t : Icc (0 : ℝ) T) :
    MeasurePreserving ((flowData T hT A).backward t) μ μ := by
  let e := (flowData T hT A).flowHomeomorph 0 t
  have hm : MeasurePreserving e.toMeasurableEquiv μ μ :=
    forward_measurePreserving T hT A hdiv μ t
  exact MeasurePreserving.symm e.toMeasurableEquiv hm

end EulerSmoothBanachFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual time identities for all spatial jets of the constructed flow

The spatial derivative is taken in the full continuous-path Banach space.
The bounded time integral commutes with it at every order. Reassembling
the tensor paths therefore gives genuine within-time derivatives of all
jets, without assuming differentiability of an ODE solution family.
-/

noncomputable section


open scoped ContDiff BoundedContinuousFunction

namespace EulerSmoothBanachFlow

open Set EulerContinuousTimeIntegral EulerVolterraConvolution EulerFinitePathTensor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

def velocityFamily (x : E) : C(Icc (0 : ℝ) T,E) :=
  A.superposition (pathFamily T hT A x)

theorem velocityFamily_contDiff : ContDiff ℝ ∞ (velocityFamily T hT A) :=
  A.superposition_contDiff.comp (pathFamily_contDiff T hT A)

def displacementFamily (x : E) : C(Icc (0 : ℝ) T,E) :=
  pathFamily T hT A x - (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) x

theorem displacementFamily_contDiff : ContDiff ℝ ∞ (displacementFamily T hT A) := by
  exact (pathFamily_contDiff T hT A).sub
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := E)
      (F := C(Icc (0 : ℝ) T,E)) (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)))

theorem displacementFamily_integral (x : E) :
    displacementFamily T hT A x = integral T hT (velocityFamily T hT A x) := by
  unfold displacementFamily velocityFamily
  exact sub_eq_iff_eq_add.mpr (by
    simpa only [add_comm] using pathFamily_integral T hT A x)

def jetPath (n : ℕ) (x : E) : C(Icc (0 : ℝ) T,E [×n]→L[ℝ] E) :=
  tensorPathMap n (iteratedFDeriv ℝ n (pathFamily T hT A) x)

def velocityJetPath (n : ℕ) (x : E) : C(Icc (0 : ℝ) T,E [×n]→L[ℝ] E) :=
  tensorPathMap n (iteratedFDeriv ℝ n (velocityFamily T hT A) x)

def displacementJetPath (n : ℕ) (x : E) : C(Icc (0 : ℝ) T,E [×n]→L[ℝ] E) :=
  tensorPathMap n (iteratedFDeriv ℝ n (displacementFamily T hT A) x)

theorem jetPath_apply (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    jetPath T hT A n x t = iteratedFDeriv ℝ n
      (fun y => (flowData T hT A).forward t y) x :=
  tensorPath_iteratedFDeriv _ (pathFamily_contDiff T hT A) n x t

theorem velocityJetPath_apply (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    velocityJetPath T hT A n x t = iteratedFDeriv ℝ n
      (fun y => A.field t ((flowData T hT A).forward t y)) x :=
  tensorPath_iteratedFDeriv _ (velocityFamily_contDiff T hT A) n x t

theorem displacementJetPath_integral (n : ℕ) (x : E) :
    displacementJetPath T hT A n x = integral T hT (velocityJetPath T hT A n x) := by
  have he : displacementFamily T hT A =
      (integral T hT) ∘ velocityFamily T hT A :=
    funext (displacementFamily_integral T hT A)
  unfold displacementJetPath
  rw [he, (integral T hT).iteratedFDeriv_comp_left
    (velocityFamily_contDiff T hT A).contDiffAt ENat.LEInfty.out]
  exact tensorPath_integral T hT n _

theorem displacementJetPath_hasDerivWithinAt (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (displacementJetPath T hT A n x))
      (velocityJetPath T hT A n x t) (Icc (0 : ℝ) T) t := by
  rw [displacementJetPath_integral]
  exact integral_hasDerivWithinAt T hT _ t

/-- The clamped extension is used only to state derivatives on the closed
time interval; there it is exactly the constructed flow minus its label. -/
def displacement (t : ℝ) (x : E) : E :=
  extendPath T hT (displacementFamily T hT A x) t

theorem displacement_eq (t : Icc (0 : ℝ) T) (x : E) :
    displacement T hT A t x = (flowData T hT A).forward t x - x := by
  simp only [displacement, extendPath, projIcc_of_mem hT t.property]
  rfl

theorem displacement_contDiff (t : ℝ) : ContDiff ℝ ∞ (displacement T hT A t) := by
  change ContDiff ℝ ∞ ((ContinuousMap.evalCLM ℝ (projIcc 0 T hT t)) ∘
    displacementFamily T hT A)
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) T,E)) (F := E)
    (ContinuousMap.evalCLM ℝ (projIcc 0 T hT t))).comp
      (displacementFamily_contDiff T hT A)

theorem displacement_zero : displacement T hT A 0 = 0 := by
  funext x
  rw [show (0 : ℝ) = (⟨0,le_rfl,hT⟩ : Icc (0 : ℝ) T).val from rfl, displacement_eq]
  simp only [EulerBoundedLipschitzFlow.Data.forward_zero, sub_self, Pi.zero_apply]

theorem displacementJetPath_apply (n : ℕ) (x : E) (t : ℝ) :
    extendPath T hT (displacementJetPath T hT A n x) t =
      iteratedFDeriv ℝ n (displacement T hT A t) x :=
  tensorPath_iteratedFDeriv _ (displacementFamily_contDiff T hT A) n x (projIcc 0 T hT t)

theorem velocityJetPath_displacement (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    velocityJetPath T hT A n x t =
      iteratedFDeriv ℝ n (fun y => A.field t (y + displacement T hT A t y)) x := by
  rw [velocityJetPath_apply]
  congr 1
  funext y
  rw [displacement_eq]
  congr 1
  abel

/-- Every actual spatial tensor has the differentiated ODE as its genuine
time derivative, including one-sided derivatives at both endpoints. -/
theorem displacement_jet_hasDerivWithinAt (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => iteratedFDeriv ℝ n (displacement T hT A s) x)
      (iteratedFDeriv ℝ n (fun y => A.field t (y + displacement T hT A t y)) x)
      (Icc (0 : ℝ) T) t := by
  have he : (fun s => iteratedFDeriv ℝ n (displacement T hT A s) x) =
      extendPath T hT (displacementJetPath T hT A n x) :=
    funext (fun s => (displacementJetPath_apply T hT A n x s).symm)
  rw [he, ← velocityJetPath_displacement]
  exact displacementJetPath_hasDerivWithinAt T hT A n x t

theorem displacement_jet_continuous (n : ℕ) (x : E) :
    Continuous (fun t => iteratedFDeriv ℝ n (displacement T hT A t) x) := by
  have he : (fun t => iteratedFDeriv ℝ n (displacement T hT A t) x) =
      extendPath T hT (displacementJetPath T hT A n x) :=
    funext (fun t => (displacementJetPath_apply T hT A n x t).symm)
  rw [he]
  exact extendPath_continuous T hT _

theorem velocity_jet_continuous (n : ℕ) (x : E) :
    Continuous (fun t : Icc (0 : ℝ) T => iteratedFDeriv ℝ n
      (fun y => A.field t (y + displacement T hT A t y)) x) := by
  have he : (fun t : Icc (0 : ℝ) T => iteratedFDeriv ℝ n
      (fun y => A.field t (y + displacement T hT A t y)) x) =
      velocityJetPath T hT A n x :=
    funext (fun t => (velocityJetPath_displacement T hT A n x t).symm)
  rw [he]
  exact (velocityJetPath T hT A n x).continuous

end EulerSmoothBanachFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! The graph restriction of the actual lifted flow is the actual flow
of a smooth three-dimensional velocity. It preserves ordinary spatial
volume when the original lifted velocity has zero trace. -/

noncomputable section

namespace EulerGraphInvariantFlow

open Set MeasureTheory ContinuousLinearMap EulerLiftedGradientSpace EulerSmoothBanachFlow
open scoped ContDiff

variable (k : ℝ) (m : Vector3) (T : ℝ) (hT : 0 ≤ T)
  (A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)

def graphCoefficient : SmoothTimeField (Icc (0 : ℝ) T) Vector3 Vector3 :=
  (A.precompLinear (graphLinear k m)).map (fst ℝ Vector3 ℝ)

@[simp] theorem graphCoefficient_apply (t : Icc (0 : ℝ) T) (x : Vector3) :
    (graphCoefficient k m T A).field t x = (A.field t (graphLinear k m x)).1 := rfl

theorem graphCoefficient_timeDerivative
    (A₁ : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
    (htime : SmoothTimeField.TimeDerivative T hT A A₁) :
    SmoothTimeField.TimeDerivative T hT (graphCoefficient k m T A) (graphCoefficient k m T A₁) :=
  (htime.precompLinear (graphLinear k m)).map (fst ℝ Vector3 ℝ)

variable (hgraph : ∀ t z, graphConstraint k m (A.field t z)=0)

include hgraph in
theorem flowData_tangent (r : ℝ) (z : LiftTangent) :
    graphConstraint k m ((flowData T hT A).velocity r z)=0 :=
  hgraph (projIcc 0 T hT r) z

include hgraph in
theorem graph_flow_eq (s t : ℝ) (x : Vector3) :
    graphFlow k m (flowData T hT A) s t x =
      (flowData T hT (graphCoefficient k m T A)).flow s t x := by
  let V := flowData T hT (graphCoefficient k m T A)
  have hd (r : ℝ) : HasDerivAt (fun q => graphFlow k m (flowData T hT A) s q x)
      (V.velocity r (graphFlow k m (flowData T hT A) s r x)) r :=
    graphFlow_hasDerivAt k m (flowData T hT A) (flowData_tangent k m T hT A hgraph) s r x
  exact congrFun (V.flow_unique s x (fun q => graphFlow k m (flowData T hT A) s q x)
    hd (graphFlow_initial k m (flowData T hT A) s x)) t

include hgraph in
theorem graph_flow_cover (s t : ℝ) (x : Vector3) :
    (flowData T hT A).flow s t (graphLinear k m x) =
      graphLinear k m ((flowData T hT (graphCoefficient k m T A)).flow s t x) := by
  rw [graphFlow_invariant k m (flowData T hT A) (flowData_tangent k m T hT A hgraph),
    graph_flow_eq k m T hT A hgraph]

include hgraph in
theorem graph_displacement_eq (t : Icc (0 : ℝ) T) (x : Vector3) :
    (displacement T hT A t (graphLinear k m x)).1 =
      displacement T hT (graphCoefficient k m T A) t x := by
  rw [displacement_eq,displacement_eq]
  change ((flowData T hT A).flow 0 t (graphLinear k m x)-graphLinear k m x).1 = _
  rw [graph_flow_cover k m T hT A hgraph]
  rfl

include hgraph in
theorem graph_forward_contDiff (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (graphFlow k m (flowData T hT A) 0 t) := by
  have he : graphFlow k m (flowData T hT A) 0 t =
      (flowData T hT (graphCoefficient k m T A)).forward t :=
    funext (graph_flow_eq k m T hT A hgraph 0 t)
  rw [he]
  exact forward_contDiff T hT (graphCoefficient k m T A) t

variable (hdiv : ∀ t z,
  LinearMap.trace ℝ LiftTangent (fderiv ℝ (A.field t : LiftTangent → LiftTangent) z).toLinearMap=0)

include hgraph hdiv in
theorem graphCoefficient_trace_zero (t : Icc (0 : ℝ) T) (x : Vector3) :
    LinearMap.trace ℝ Vector3
      (fderiv ℝ ((graphCoefficient k m T A).field t : Vector3 → Vector3) x).toLinearMap=0 :=
  graphVelocity_trace_zero k m (A.field t) ((A.smooth t).differentiable (by simp))
    (hgraph t) (hdiv t) x

include hgraph hdiv in
theorem graph_forward_measurePreserving (t : Icc (0 : ℝ) T) :
    MeasurePreserving (graphFlow k m (flowData T hT A) 0 t) volume volume := by
  have he : graphFlow k m (flowData T hT A) 0 t =
      (flowData T hT (graphCoefficient k m T A)).forward t :=
    funext (graph_flow_eq k m T hT A hgraph 0 t)
  rw [he]
  exact forward_measurePreserving T hT (graphCoefficient k m T A)
    (graphCoefficient_trace_zero k m T A hgraph hdiv) volume t

include hgraph hdiv in
theorem graph_backward_measurePreserving (t : Icc (0 : ℝ) T) :
    MeasurePreserving (graphFlow k m (flowData T hT A) t 0) volume volume := by
  have he : graphFlow k m (flowData T hT A) t 0 =
      (flowData T hT (graphCoefficient k m T A)).backward t :=
    funext (graph_flow_eq k m T hT A hgraph t 0)
  rw [he]
  exact backward_measurePreserving T hT (graphCoefficient k m T A)
    (graphCoefficient_trace_zero k m T A hgraph hdiv) volume t

end EulerGraphInvariantFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! Finite-order small-flow estimates.  The only evolution input is the
literal integral (or, in the final theorem, differential) equation for
the actual spatial derivatives.  The nonlinear majorant is derived here
from Faà di Bruno; no bound on the flow derivatives is assumed. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Interval

namespace EulerGevreyFlowFinite

open EulerGevreyGeneratingComposition EulerGevreyGeneratingDerivatives
  EulerGevreyFlowBootstrap

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem derivativeSum_continuousOn (f : ℝ → E → F) (N : ℕ) (z T : ℝ) (x : E)
    (hc : ∀ n ∈ Finset.Icc 1 N,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (f t) x) (Icc 0 T)) :
    ContinuousOn (fun t => derivativeSum (f t) N z x) (Icc 0 T) := by
  unfold derivativeSum generatingSum normalizedJet ftaylorSeries
  exact continuousOn_finsetSum _ fun n hn => ((hc n hn).norm.div_const _).mul_const _

theorem derivativeSum_zero (N : ℕ) (z : ℝ) (x : E) :
    derivativeSum (0 : E → F) N z x = 0 := by
  simp [derivativeSum, generatingSum, normalizedJet, ftaylorSeries, iteratedFDeriv_zero]

theorem derivative_term_le_sum (f : E → F) (N n : ℕ) (z : ℝ) (x : E)
    (hn : n ∈ Finset.Icc 1 N) (hz : 0 ≤ z) :
    ‖iteratedFDeriv ℝ n f x‖/(n.factorial : ℝ)^2*z^n ≤ derivativeSum f N z x := by
  unfold derivativeSum generatingSum normalizedJet ftaylorSeries
  exact Finset.single_le_sum
    (fun j _ => mul_nonneg
      (div_nonneg (norm_nonneg (iteratedFDeriv ℝ j f x)) (sq_nonneg (j.factorial : ℝ)))
      (pow_nonneg hz j)) hn

theorem derivativeSum_le_integral [CompleteSpace F]
    (f : E → F) (v : ℝ → E → F) (N : ℕ) (z t : ℝ) (x : E)
    (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hc : ∀ n ∈ Finset.Icc 1 N,
      ContinuousOn (fun s => iteratedFDeriv ℝ n (v s) x) (Icc 0 t))
    (heq : ∀ n ∈ Finset.Icc 1 N,
      iteratedFDeriv ℝ n f x = ∫ s in 0..t, iteratedFDeriv ℝ n (v s) x) :
    derivativeSum f N z x ≤ ∫ s in 0..t, derivativeSum (v s) N z x := by
  unfold derivativeSum generatingSum normalizedJet ftaylorSeries
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_le_sum
    intro n hn
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, heq n hn]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz n)
    exact div_le_div_of_nonneg_right (intervalIntegral.norm_integral_le_integral_norm ht)
      (sq_nonneg _)
  · intro n hn
    exact (((hc n hn).norm.div_const _).mul_const _).intervalIntegrable_of_Icc ht

variable [CompleteSpace E]

/-- Uniform finite-order bound for a genuine flow displacement, from its
actual differentiated integral equation.  The smallness condition and the
resulting radius are independent of N. -/
theorem flow_generating_sum_bound
    (ψ b : ℝ → E → E) (N : ℕ) (T B R : ℝ)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
    (hψ : ∀ t ∈ Icc 0 T, ContDiff ℝ N (ψ t))
    (hb : ∀ t ∈ Icc 0 T, ContDiff ℝ N (b t)) (hψ0 : ψ 0 = 0)
    (hbjet : ∀ t ∈ Icc 0 T, ∀ y, ∀ n ∈ Finset.Icc 1 N,
      ‖iteratedFDeriv ℝ n (b t) y‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (hcψ : ∀ n ∈ Finset.Icc 1 N, ∀ x,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (ψ t) x) (Icc 0 T))
    (hcv : ∀ n ∈ Finset.Icc 1 N, ∀ x,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (b t ∘ (id+ψ t)) x) (Icc 0 T))
    (heq : ∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Icc 0 T, ∀ x,
      iteratedFDeriv ℝ n (ψ t) x =
        ∫ s in 0..t, iteratedFDeriv ℝ n (b s ∘ (id+ψ s)) x) :
    ∀ t ∈ Icc 0 T, ∀ x,
      derivativeSum (ψ t) N ((4*R)⁻¹) x ≤ B*t := by
  intro t ht x
  have hz : 0 ≤ (4*R)⁻¹ := by positivity
  have hfc := derivativeSum_continuousOn ψ N ((4*R)⁻¹) T x (fun n hn => hcψ n hn x)
  have hf0 : derivativeSum (ψ 0) N ((4*R)⁻¹) x = 0 := by
    rw [hψ0, derivativeSum_zero]
  apply (rational_integral_bootstrap
    (fun s => derivativeSum (ψ s) N ((4*R)⁻¹) x) T B R hT hB hR hsmall hfc hf0 ?_ t ht).1
  intro s hs hbefore
  have hbase := derivativeSum_le_integral (ψ s) (fun r => b r ∘ (id+ψ r))
    N ((4*R)⁻¹) s x hs.1 hz
    (fun n hn => (hcv n hn x).mono (Icc_subset_Icc_right hs.2))
    (fun n hn => heq n hn s hs x)
  have hcontV := derivativeSum_continuousOn (fun r => b r ∘ (id+ψ r))
    N ((4*R)⁻¹) s x (fun n hn => (hcv n hn x).mono (Icc_subset_Icc_right hs.2))
  have hcontF := hfc.mono (Icc_subset_Icc_right hs.2)
  have hden : ∀ r ∈ Icc 0 s,
      1-R*((4*R)⁻¹+derivativeSum (ψ r) N ((4*R)⁻¹) x) ≠ 0 := by
    intro r hr
    have hh := hbefore r hr
    linarith
  have hrate : ContinuousOn
      (fun r => rationalRate B R ((4*R)⁻¹) (derivativeSum (ψ r) N ((4*R)⁻¹) x))
      (Icc 0 s) := by
    unfold rationalRate
    exact (continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.add hcontF))).div
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.add hcontF))) hden
  apply hbase.trans
  apply intervalIntegral.integral_mono_on hs.1
    (hcontV.intervalIntegrable_of_Icc hs.1) (hrate.intervalIntegrable_of_Icc hs.1)
  intro r hr
  have hrT : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans hs.2⟩
  exact derivativeSum_comp_id_add_le (ψ r) (b r) N ((4*R)⁻¹) B R x hz hB hR.le
    (hψ r hrT).contDiffAt (hb r hrT).contDiffAt
    (hbjet r hrT _) (lt_of_le_of_lt (hbefore r hr) (by norm_num))

omit [CompleteSpace E] in
/-- Extracting one term from the same finite sum gives a single fixed
Gevrey radius, rather than a radius enlarged at each derivative order. -/
theorem derivative_bound_of_generating_sum (f : E → F) (N n : ℕ) (R A : ℝ)
    (x : E) (hR : 0 < R) (hn : n ∈ Finset.Icc 1 N)
    (hbound : derivativeSum f N ((4*R)⁻¹) x ≤ A) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ A*(4*R)^n*(n.factorial : ℝ)^2 := by
  have hw := (derivative_term_le_sum f N n ((4*R)⁻¹) x hn (by positivity)).trans hbound
  have hm := mul_le_mul_of_nonneg_right hw (pow_nonneg (show 0 ≤ 4*R by positivity) n)
  have hid : ((4*R)⁻¹)^n*(4*R)^n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (show 4*R ≠ 0 by positivity), one_pow]
  rw [mul_assoc, hid, mul_one] at hm
  exact (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ)^2)).mp hm

/-- The integral equation used above follows from the actual within-time
derivative identity on the closed interval, including a degenerate end. -/
theorem jet_integral_of_hasDerivWithinAt
    (ψ v : ℝ → E → E) (n : ℕ) (T : ℝ) (hψ0 : ψ 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, ∀ x,
      HasDerivWithinAt (fun s => iteratedFDeriv ℝ n (ψ s) x)
        (iteratedFDeriv ℝ n (v t) x) (Icc 0 T) t)
    (hc : ∀ x, ContinuousOn (fun t => iteratedFDeriv ℝ n (v t) x) (Icc 0 T))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
    iteratedFDeriv ℝ n (ψ t) x = ∫ s in 0..t, iteratedFDeriv ℝ n (v s) x := by
  have hcp : ContinuousOn (fun s => iteratedFDeriv ℝ n (ψ s) x) (Icc 0 t) :=
    fun s hs => (hd s ⟨hs.1,hs.2.trans ht.2⟩ x).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcp
    (fun s hs => (hd s ⟨hs.1.le,(hs.2.trans_le ht.2).le⟩ x).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    (((hc x).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  simpa only [hψ0, iteratedFDeriv_zero, Pi.zero_apply, sub_zero] using he.symm

/-- The finite flow bound using genuine time derivatives of the spatial
jets, with no independent integral-equation assumption. -/
theorem flow_generating_sum_bound_of_jet_derivative
    (ψ b : ℝ → E → E) (N : ℕ) (T B R : ℝ)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
    (hψ : ∀ t ∈ Icc 0 T, ContDiff ℝ N (ψ t))
    (hb : ∀ t ∈ Icc 0 T, ContDiff ℝ N (b t)) (hψ0 : ψ 0 = 0)
    (hbjet : ∀ t ∈ Icc 0 T, ∀ y, ∀ n ∈ Finset.Icc 1 N,
      ‖iteratedFDeriv ℝ n (b t) y‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (hd : ∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Icc 0 T, ∀ x,
      HasDerivWithinAt (fun s => iteratedFDeriv ℝ n (ψ s) x)
        (iteratedFDeriv ℝ n (b t ∘ (id+ψ t)) x) (Icc 0 T) t)
    (hcv : ∀ n ∈ Finset.Icc 1 N, ∀ x,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (b t ∘ (id+ψ t)) x) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ∀ x, derivativeSum (ψ t) N ((4*R)⁻¹) x ≤ B*t := by
  apply flow_generating_sum_bound ψ b N T B R hT hB hR hsmall hψ hb hψ0 hbjet
  · exact fun n hn x t ht => (hd n hn t ht x).continuousWithinAt
  · exact hcv
  · intro n hn t ht x
    exact jet_integral_of_hasDerivWithinAt ψ (fun s => b s ∘ (id+ψ s))
      n T hψ0 (hd n hn) (hcv n hn) t ht x

/-- All positive spatial orders have the same radius 4R and the same
linear amplitude B*t.  Smoothness and the jet equation are qualitative
inputs; the derivative estimates are conclusions. -/
theorem flow_positive_derivative_bound
    (ψ b : ℝ → E → E) (T B R : ℝ)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
    (hψ : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (ψ t))
    (hb : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (b t)) (hψ0 : ψ 0 = 0)
    (hbjet : ∀ t ∈ Icc 0 T, ∀ y, ∀ n, 0 < n →
      ‖iteratedFDeriv ℝ n (b t) y‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (hd : ∀ n, 0 < n → ∀ t ∈ Icc 0 T, ∀ x,
      HasDerivWithinAt (fun s => iteratedFDeriv ℝ n (ψ s) x)
        (iteratedFDeriv ℝ n (b t ∘ (id+ψ t)) x) (Icc 0 T) t)
    (hcv : ∀ n, 0 < n → ∀ x,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (b t ∘ (id+ψ t)) x) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ∀ x, ∀ n, 0 < n →
      ‖iteratedFDeriv ℝ n (ψ t) x‖ ≤ B*t*(4*R)^n*(n.factorial : ℝ)^2 := by
  intro t ht x n hn
  apply derivative_bound_of_generating_sum (ψ t) n n R (B*t) x hR
    (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  exact flow_generating_sum_bound_of_jet_derivative ψ b n T B R hT hB hR hsmall
    (fun s hs => (hψ s hs).of_le ENat.LEInfty.out)
    (fun s hs => (hb s hs).of_le ENat.LEInfty.out) hψ0
    (fun s hs y j hj => hbjet s hs y j (Finset.mem_Icc.mp hj).1)
    (fun j hj => hd j (Finset.mem_Icc.mp hj).1)
    (fun j hj => hcv j (Finset.mem_Icc.mp hj).1) t ht x

end EulerGevreyFlowFinite
end
end EulerChunkUnit


