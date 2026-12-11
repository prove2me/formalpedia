-- Prove2me | Definitions.hex_f4.hex_01.Def_EulerChunk3641_019ca
-- name    : EulerChunk3641_019ca
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:35:13.589451+00:00
-- url     : https://prove2.me/theorems/f401c626-e076-5d69-a0c5-3e371bb47cdd
-- title:
--   EulerChunk3641_019ca
-- statement:
--   EulerChunk3641_019ca is the next chunk after EulerChunk3641_019bb in the Euler chunk development. Its sole first import is Definitions.Def_EulerChunk3641_019bb, now published on the server (PUBLISHED run514 2nd poll, job 9b8dfbe1-fd79-41cb-88d7-c8220b4d34b1, theorem_id 5363d379-eacb-5ebf-bb63-00d13181e942, server sha a693a89f == posted). The header is complete with sole L1 to 019bb per staging metadata (108 imports stripped). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments; gate514 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019ca (9.1s) WALL 10.77s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (wave2/euler-chunk/sandbox; sandbox byte-identical, sha asserted; sandbox-clear 0s, cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/euler/019ca-successor/metadata.json (c9a28a2d).

import Definitions.hex_53.hex_63.Def_EulerChunk3641_019bb

section EulerChunkUnit

/-! Composition with identity plus a bounded smooth displacement preserves
the actual continuous-time bounded spatial jets. The finite Faà di Bruno
formula is evaluated in the sup norm, with no extra time derivative. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction BigOperators NNReal

universe u

namespace SmoothTimeField

open EulerBoundedFieldPullback EulerBoundedFieldCalculus

variable {K E V : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

theorem field_lipschitz (A : SmoothTimeField K E V) (t : K) :
    LipschitzWith ‖A.jet 1‖₊ (A.field t) := by
  apply lipschitzWith_of_nnnorm_fderiv_le ((A.smooth t).differentiable (by simp))
  intro x
  change ‖fderiv ℝ (A.field t : E → V) x‖ ≤ ‖A.jet 1‖
  rw [← norm_iteratedFDeriv_one, ← A.jet_eq]
  exact ((A.jet 1 t).norm_coe_le_norm x).trans ((A.jet 1).norm_coe_le_norm t)

omit [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem positive_identity_jet (n : ℕ) (hn : 0 < n) (x : E) :
    iteratedFDeriv ℝ n (id : E → E) 0 = iteratedFDeriv ℝ n (id : E → E) x := by
  have hid : fderiv ℝ (id : E → E) = fun _ : E => ContinuousLinearMap.id ℝ E :=
    funext (fun _ => fderiv_id)
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_eq_add_one, iteratedFDeriv_succ_eq_comp_right, hid, Function.comp_apply]
    cases n with
    | zero => rfl
    | succ n => simp only [iteratedFDeriv_succ_const, Pi.zero_apply]

def displacedJet (D : SmoothTimeField K E E) (n : ℕ) :
    C(K,E →ᵇ (E [×n]→L[ℝ] E)) :=
  ContinuousMap.const K (BoundedContinuousFunction.const E
    (iteratedFDeriv ℝ n (id : E → E) 0)) + D.jet n

theorem displacedJet_apply (D : SmoothTimeField K E E) (n : ℕ) (hn : 0 < n)
    (t : K) (x : E) :
    displacedJet D n t x = iteratedFDeriv ℝ n (fun y => y+D.field t y) x := by
  change iteratedFDeriv ℝ n (id : E → E) 0 + D.jet n t x = _
  rw [positive_identity_jet n hn x, D.jet_eq]
  exact (iteratedFDeriv_add_apply contDiffAt_id ((D.smooth t).contDiffAt.of_le ENat.LEInfty.out)).symm

def pulledJet (A : SmoothTimeField K E V) (D : SmoothTimeField K E E) (n : ℕ) :
    C(K,E →ᵇ (E [×n]→L[ℝ] V)) :=
  pathPullback (A.jet n) D.field ‖A.jet (n+1)‖₊ (A.jet_lipschitz n)

@[simp] theorem pulledJet_apply (A : SmoothTimeField K E V) (D : SmoothTimeField K E E)
    (n : ℕ) (t : K) (x : E) :
    pulledJet A D n t x = iteratedFDeriv ℝ n (A.field t : E → V) (x+D.field t x) := by
  change A.jet n t (x+D.field t x) = _
  exact A.jet_eq n t _

def partitionJet (A : SmoothTimeField K E V) (D : SmoothTimeField K E E)
    {n : ℕ} (c : OrderedFinpartition n) : C(K,E →ᵇ (E [×n]→L[ℝ] V)) := by
  let L := (c.compAlongOrderedFinpartitionL ℝ E E V).flipMultilinear
  let M := multilinearMap (α := E) L
  let J : C(K,E →ᵇ ((E [×c.length]→L[ℝ] V) →L[ℝ] (E [×n]→L[ℝ] V))) :=
    ⟨fun t => M (fun i => displacedJet D (c.partSize i) t),
      M.cont.comp (continuous_pi (fun i => (displacedJet D (c.partSize i)).continuous))⟩
  let O := pulledJet A D c.length
  let B := bilinearMap (α := E) (ContinuousLinearMap.id ℝ
    ((E [×c.length]→L[ℝ] V) →L[ℝ] (E [×n]→L[ℝ] V)))
  exact ⟨fun t => B (J t) (O t), (B.continuous.comp J.continuous).clm_apply O.continuous⟩

theorem partitionJet_apply (A : SmoothTimeField K E V) (D : SmoothTimeField K E E)
    {n : ℕ} (c : OrderedFinpartition n) (t : K) (x : E) :
    partitionJet A D c t x = c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length (A.field t : E → V) (x+D.field t x))
      (fun i => iteratedFDeriv ℝ (c.partSize i) (fun y => y+D.field t y) x) := by
  change c.compAlongOrderedFinpartition (pulledJet A D c.length t x)
    (fun i => displacedJet D (c.partSize i) t x) = _
  rw [pulledJet_apply]
  congr 1
  funext i
  exact displacedJet_apply D (c.partSize i) (c.partSize_pos i) t x

def compDisplacement (A : SmoothTimeField K E V) (D : SmoothTimeField K E E) :
    SmoothTimeField K E V where
  field := pathPullback A.field D.field ‖A.jet 1‖₊ A.field_lipschitz
  smooth t := (A.smooth t).comp (contDiff_id.add (D.smooth t))
  jet n := ∑ c : OrderedFinpartition n, partitionJet A D c
  jet_eq n t x := by
    change (∑ c : OrderedFinpartition n, partitionJet A D c) t x =
      iteratedFDeriv ℝ n ((A.field t : E → V) ∘ (fun y => y+D.field t y)) x
    have hinner : ContDiff ℝ ∞ (fun y : E => y+D.field t y) :=
      contDiff_id.add (D.smooth t)
    rw [iteratedFDeriv_comp (i := n) (f := fun y : E => y+D.field t y)
      (g := (A.field t : E → V)) (A.smooth t).contDiffAt hinner.contDiffAt ENat.LEInfty.out]
    simp only [ContinuousMap.sum_apply, BoundedContinuousFunction.sum_apply,
      FormalMultilinearSeries.taylorComp, FormalMultilinearSeries.compAlongOrderedFinpartition]
    apply Finset.sum_congr rfl
    intro c _
    exact partitionJet_apply A D c t x

@[simp] theorem compDisplacement_apply (A : SmoothTimeField K E V) (D : SmoothTimeField K E E)
    (t : K) (x : E) :
    (A.compDisplacement D).field t x = A.field t (x+D.field t x) := rfl

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Norms of literal derivative coefficient paths. Currying incurs no
constant, and the bound is uniform in both the time and label variables. -/

noncomputable section

open scoped BoundedContinuousFunction

universe u

namespace SmoothTimeField

variable {K E V : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] V))) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] V))) := inferInstance

theorem derivative_jet_norm_le (A : SmoothTimeField K E V) (n : ℕ) :
    ‖A.derivative.jet n‖ ≤ ‖A.jet (n+1)‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  intro x
  change ‖continuousMultilinearCurryRightEquiv' ℝ n E V (A.jet (n+1) t x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((A.jet (n+1) t).norm_coe_le_norm x).trans ((A.jet (n+1)).norm_coe_le_norm t)

theorem derivative_field_norm_le (A : SmoothTimeField K E V) :
    ‖A.derivative.field‖ ≤ ‖A.jet 1‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  intro x
  change ‖continuousMultilinearCurryFin1 ℝ E V (A.jet 1 t x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((A.jet 1 t).norm_coe_le_norm x).trans ((A.jet 1).norm_coe_le_norm t)

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual deformation, first time derivative, and second time derivative
as smooth bounded coefficient paths. Every spatial jet is continuous in
the sup norm; no third time derivative is used for the acceleration. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction

namespace EulerSmoothBanachFlow

open Set EulerVolterraConvolution EulerSmoothFlowGevrey

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] E)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] (E →L[ℝ] E)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] (E →L[ℝ] E)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] E))) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] E))) := inferInstance

variable (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
  (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
  (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)

def accelerationCoefficient : SmoothTimeField (Icc (0 : ℝ) T) E E :=
  (A₁.add (SmoothTimeField.bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) A.derivative A)).compDisplacement
    (displacementCoefficient T hT A B R hB hR hsmall hb)

@[simp] theorem accelerationCoefficient_apply (t : Icc (0 : ℝ) T) (x : E) :
    (accelerationCoefficient T hT A B R hB hR hsmall hb A₁).field t x =
      accelerationFamily T hT A A₁ x t := by
  change A₁.field t (x+(displacementCoefficient T hT A B R hB hR hsmall hb).field t x) +
    A.derivative.field t (x+(displacementCoefficient T hT A B R hB hR hsmall hb).field t x)
      (A.field t (x+(displacementCoefficient T hT A B R hB hR hsmall hb).field t x)) = _
  rw [displacementCoefficient_apply]
  have he : x+((flowData T hT A).forward t x-x) = (flowData T hT A).forward t x := by abel
  rw [he]
  change A₁.field t ((flowData T hT A).forward t x) +
    A.derivativeField t ((flowData T hT A).forward t x)
      (A.field t ((flowData T hT A).forward t x)) = _
  rw [A.derivativeField_eq]
  exact (accelerationFamily_apply T hT A A₁ x t).symm

def deformationCoefficient : SmoothTimeField (Icc (0 : ℝ) T) E (E →L[ℝ] E) :=
  (SmoothTimeField.constant (ContinuousLinearMap.id ℝ E)).add
    (displacementCoefficient T hT A B R hB hR hsmall hb).derivative

@[simp] theorem deformationCoefficient_apply (t : Icc (0 : ℝ) T) (x : E) :
    (deformationCoefficient T hT A B R hB hR hsmall hb).field t x =
      fderiv ℝ (fun y => (flowData T hT A).forward t y) x := by
  change ContinuousLinearMap.id ℝ E+
    (displacementCoefficient T hT A B R hB hR hsmall hb).derivativeField t x = _
  rw [SmoothTimeField.derivativeField_eq]
  have he : ((displacementCoefficient T hT A B R hB hR hsmall hb).field t : E → E) =
      fun y => (flowData T hT A).forward t y-y :=
    funext (fun y => displacementCoefficient_apply T hT A B R hB hR hsmall hb t y)
  rw [he]
  have hd : fderiv ℝ (fun y => (flowData T hT A).forward t y-y) x =
      fderiv ℝ (fun y => (flowData T hT A).forward t y) x - ContinuousLinearMap.id ℝ E := by
    simpa only [Pi.sub_def, id_eq, fderiv_id] using
      (fderiv_sub (𝕜 := ℝ) (f := fun y => (flowData T hT A).forward t y) (g := id)
        ((forward_contDiff T hT A t).differentiable (by simp) x) differentiableAt_id)
  rw [hd]
  abel

variable (htime : SmoothTimeField.TimeDerivative T hT A A₁)
  (B₁ R₁ : ℝ) (hB₁ : 0 ≤ B₁) (hR₁ : 0 ≤ R₁)
  (hb₁ : ∀ n, ‖A₁.jet n‖ ≤ B₁*R₁^n*(n.factorial : ℝ)^2)

def deformationTimeCoefficient : SmoothTimeField (Icc (0 : ℝ) T) E (E →L[ℝ] E) :=
  (velocityCoefficient T hT A B R hB hR hsmall hb A₁ htime B₁ R₁ hB₁ hR₁ hb₁).derivative

def deformationSecondCoefficient : SmoothTimeField (Icc (0 : ℝ) T) E (E →L[ℝ] E) :=
  (accelerationCoefficient T hT A B R hB hR hsmall hb A₁).derivative

theorem displacementCoefficient_time : SmoothTimeField.TimeDerivative T hT
    (displacementCoefficient T hT A B R hB hR hsmall hb)
    (velocityCoefficient T hT A B R hB hR hsmall hb A₁ htime B₁ R₁ hB₁ hR₁ hb₁) := by
  intro t x
  exact displacementFamily_time_derivative T hT A x t

theorem velocityCoefficient_time : SmoothTimeField.TimeDerivative T hT
    (velocityCoefficient T hT A B R hB hR hsmall hb A₁ htime B₁ R₁ hB₁ hR₁ hb₁)
    (accelerationCoefficient T hT A B R hB hR hsmall hb A₁) := by
  intro t x
  rw [accelerationCoefficient_apply]
  exact velocityFamily_time_derivative T hT A A₁ htime x t

theorem deformationCoefficient_time : SmoothTimeField.TimeDerivative T hT
    (deformationCoefficient T hT A B R hB hR hsmall hb)
    (deformationTimeCoefficient T hT A B R hB hR hsmall hb A₁ htime B₁ R₁ hB₁ hR₁ hb₁) := by
  have hd := SmoothTimeField.TimeDerivative.derivative T hT _ _
    (displacementCoefficient_time T hT A B R hB hR hsmall hb A₁ htime B₁ R₁ hB₁ hR₁ hb₁)
  intro t x
  exact (hd t x).const_add (ContinuousLinearMap.id ℝ E)

theorem deformationTimeCoefficient_time : SmoothTimeField.TimeDerivative T hT
    (deformationTimeCoefficient T hT A B R hB hR hsmall hb A₁ htime B₁ R₁ hB₁ hR₁ hb₁)
    (deformationSecondCoefficient T hT A B R hB hR hsmall hb A₁) :=
  SmoothTimeField.TimeDerivative.derivative T hT _ _
    (velocityCoefficient_time T hT A B R hB hR hsmall hb A₁ htime B₁ R₁ hB₁ hR₁ hb₁)

end EulerSmoothBanachFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual continuous bounded coefficient paths for the graph-flow
displacement, velocity, and acceleration. No extra supremum estimate on
the time derivative of the lifted velocity is required. -/

noncomputable section

namespace EulerPhysicalGraphFlowBounds.Data

open Set EulerLiftedGradientSpace EulerSmoothBanachFlow EulerSmoothFlowGevrey
  EulerGraphInvariantFlow EulerVolterraConvolution

variable {P T : ℝ} [Fact (0 < P)] (G : EulerPhysicalGraphFlowBounds.Data P T)

def coverDisplacementCoefficient : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent :=
  displacementCoefficient T G.time_nonneg G.A G.B G.R G.B_nonneg G.R_pos G.small G.sup_bound

def coverVelocityCoefficient : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent :=
  G.A.compDisplacement G.coverDisplacementCoefficient

def coverAccelerationCoefficient : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent :=
  accelerationCoefficient T G.time_nonneg G.A G.B G.R G.B_nonneg G.R_pos G.small G.sup_bound G.A₁

@[simp] theorem coverDisplacementCoefficient_apply (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    G.coverDisplacementCoefficient.field t x = (flowData T G.time_nonneg G.A).forward t x-x := rfl

@[simp] theorem coverVelocityCoefficient_apply (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    G.coverVelocityCoefficient.field t x = velocityFamily T G.time_nonneg G.A x t := by
  change G.A.field t (x+G.coverDisplacementCoefficient.field t x) = _
  rw [G.coverDisplacementCoefficient_apply]
  have he : x+((flowData T G.time_nonneg G.A).forward t x-x) =
      (flowData T G.time_nonneg G.A).forward t x := by abel
  rw [he]
  rfl

@[simp] theorem coverAccelerationCoefficient_apply (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    G.coverAccelerationCoefficient.field t x = accelerationFamily T G.time_nonneg G.A G.A₁ x t :=
  accelerationCoefficient_apply T G.time_nonneg G.A G.B G.R G.B_nonneg G.R_pos G.small G.sup_bound G.A₁ t x

theorem coverDisplacementCoefficient_time : SmoothTimeField.TimeDerivative T G.time_nonneg
    G.coverDisplacementCoefficient G.coverVelocityCoefficient := by
  intro t x
  have he : (fun s => G.coverDisplacementCoefficient.realField T G.time_nonneg s x) =
      extendPath T G.time_nonneg (displacementFamily T G.time_nonneg G.A x) := rfl
  rw [he,G.coverVelocityCoefficient_apply]
  exact displacementFamily_time_derivative T G.time_nonneg G.A x t

theorem coverVelocityCoefficient_time : SmoothTimeField.TimeDerivative T G.time_nonneg
    G.coverVelocityCoefficient G.coverAccelerationCoefficient := by
  intro t x
  have he : (fun s => G.coverVelocityCoefficient.realField T G.time_nonneg s x) =
      extendPath T G.time_nonneg (velocityFamily T G.time_nonneg G.A x) := by
    funext s
    exact G.coverVelocityCoefficient_apply (projIcc 0 T G.time_nonneg s) x
  rw [he,G.coverAccelerationCoefficient_apply]
  exact velocityFamily_time_derivative T G.time_nonneg G.A G.A₁ G.time_derivative x t

def physicalDisplacementCoefficient (k : ℝ) (m : Vector3) (ell : ℝ) :
    SmoothTimeField (Icc (0 : ℝ) T) Vector3 Vector3 :=
  physicalCoefficient k m T G.coverDisplacementCoefficient ell

def physicalVelocityCoefficient (k : ℝ) (m : Vector3) (ell : ℝ) :
    SmoothTimeField (Icc (0 : ℝ) T) Vector3 Vector3 :=
  physicalCoefficient k m T G.coverVelocityCoefficient ell

def physicalAccelerationCoefficient (k : ℝ) (m : Vector3) (ell : ℝ) :
    SmoothTimeField (Icc (0 : ℝ) T) Vector3 Vector3 :=
  physicalCoefficient k m T G.coverAccelerationCoefficient ell

theorem physicalDisplacementCoefficient_time (k : ℝ) (m : Vector3) (ell : ℝ) :
    SmoothTimeField.TimeDerivative T G.time_nonneg
      (G.physicalDisplacementCoefficient k m ell) (G.physicalVelocityCoefficient k m ell) :=
  physicalCoefficient_timeDerivative k m T G.time_nonneg
    G.coverDisplacementCoefficient G.coverVelocityCoefficient ell G.coverDisplacementCoefficient_time

theorem physicalVelocityCoefficient_time (k : ℝ) (m : Vector3) (ell : ℝ) :
    SmoothTimeField.TimeDerivative T G.time_nonneg
      (G.physicalVelocityCoefficient k m ell) (G.physicalAccelerationCoefficient k m ell) :=
  physicalCoefficient_timeDerivative k m T G.time_nonneg
    G.coverVelocityCoefficient G.coverAccelerationCoefficient ell G.coverVelocityCoefficient_time

theorem physicalDisplacementCoefficient_eq (k : ℝ) (m : Vector3) (ell : ℝ) (hell : 0 < ell)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    (G.physicalDisplacementCoefficient k m ell).field t x = (G.displacementField k m ell hell t).field x := by
  rw [physicalDisplacementCoefficient,physicalCoefficient_apply,G.coverDisplacementCoefficient_apply]
  change ell • ((flowData T G.time_nonneg G.A).forward t _ - _).1 =
    ell • (displacement T G.time_nonneg G.A t _).1
  rw [displacement_eq]
  simp only [graphLinear_apply,EulerGraphPullback.graphMap_apply]

theorem physicalVelocityCoefficient_eq (k : ℝ) (m : Vector3) (ell : ℝ) (hell : 0 < ell)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    (G.physicalVelocityCoefficient k m ell).field t x = (G.velocityField k m ell hell t).field x := by
  rw [physicalVelocityCoefficient,physicalCoefficient_apply,G.coverVelocityCoefficient_apply]
  rfl

theorem physicalAccelerationCoefficient_eq (k : ℝ) (m : Vector3) (ell : ℝ) (hell : 0 < ell)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    (G.physicalAccelerationCoefficient k m ell).field t x = (G.accelerationFieldL2 k m ell hell t).field x := by
  rw [physicalAccelerationCoefficient,physicalCoefficient_apply,G.coverAccelerationCoefficient_apply]
  rw [accelerationFamily_apply]
  rfl

end EulerPhysicalGraphFlowBounds.Data
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine time product and chain rules for the constructed smooth
bounded coefficient paths. The closed-interval statements include both
one-sided endpoints, obtained from the actual Bochner integral identity. -/

noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace SmoothTimeField

open Set EulerVolterraConvolution

section Application

variable {K E V W : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def applyField (A : SmoothTimeField K E (V →L[ℝ] W)) (B : SmoothTimeField K E V) :
    SmoothTimeField K E W :=
  bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) A B

@[simp] theorem applyField_apply (A : SmoothTimeField K E (V →L[ℝ] W))
    (B : SmoothTimeField K E V) (t : K) (x : E) :
    (applyField A B).field t x = A.field t x (B.field t x) := rfl

end Application

variable {E V W Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {T : ℝ} {hT : 0 ≤ T}

theorem TimeDerivative.congr_fields
    {A A₁ B B₁ : SmoothTimeField (Icc (0 : ℝ) T) E V}
    (hA : TimeDerivative T hT A A₁)
    (he : ∀ t x, A.field t x=B.field t x)
    (he₁ : ∀ t x, A₁.field t x=B₁.field t x) :
    TimeDerivative T hT B B₁ := by
  intro t x
  have hf : (fun s => B.realField T hT s x) = (fun s => A.realField T hT s x) := by
    funext s
    exact (he (projIcc 0 T hT s) x).symm
  rw [hf,← he₁]
  exact hA t x

theorem TimeDerivative.bilinear (L : V →L[ℝ] W →L[ℝ] Z)
    {A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E V}
    {B B₁ : SmoothTimeField (Icc (0 : ℝ) T) E W}
    (hA : TimeDerivative T hT A A₁) (hB : TimeDerivative T hT B B₁) :
    TimeDerivative T hT (bilinear L A B) ((bilinear L A₁ B).add (bilinear L A B₁)) := by
  intro t x
  have hL := L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (hA t x)
  have h := hL.clm_apply (hB t x)
  change HasDerivWithinAt (fun s => L (A.realField T hT s x) (B.realField T hT s x))
    (L (A₁.field t x) (B.field t x)+L (A.field t x) (B₁.field t x)) (Icc (0 : ℝ) T) t
  simpa only [Function.comp_def,realField_apply] using h

theorem TimeDerivative.applyField
    {A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E (V →L[ℝ] W)}
    {B B₁ : SmoothTimeField (Icc (0 : ℝ) T) E V}
    (hA : TimeDerivative T hT A A₁) (hB : TimeDerivative T hT B B₁) :
    TimeDerivative T hT (applyField A B) ((applyField A₁ B).add (applyField A B₁)) :=
  hA.bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hB

theorem compDisplacement_time_interior
    (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E V)
    (D D₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)
    (hA : TimeDerivative T hT A A₁) (hD : TimeDerivative T hT D D₁)
    (t : Icc (0 : ℝ) T) (ht : (t : ℝ) ∈ Ioo 0 T) (x : E) :
    HasDerivAt (fun s => (A.compDisplacement D).realField T hT s x)
      (A₁.field t (x+D.field t x)+A.derivative.field t (x+D.field t x) (D₁.field t x)) t := by
  have hi := (hasDerivAt_id (t : ℝ)).prodMk
    (((hD t x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).const_add x)
  have ho := realField_hasFDerivAt T hT A A₁ hA (t : ℝ) ht (x+D.realField T hT t x)
  have h := ho.comp_hasDerivAt (t : ℝ) hi
  change HasDerivAt (fun s => A.realField T hT s (x+D.realField T hT s x)) _ _
  simpa only [Function.comp_def,Function.uncurry_def,id_eq,jointDerivative,ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply,one_smul,realField_apply] using h

variable [CompleteSpace V]

theorem TimeDerivative.compDisplacement
    {A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E V}
    {D D₁ : SmoothTimeField (Icc (0 : ℝ) T) E E}
    (hA : TimeDerivative T hT A A₁) (hD : TimeDerivative T hT D D₁) :
    TimeDerivative T hT (A.compDisplacement D)
      ((A₁.compDisplacement D).add (SmoothTimeField.applyField (A.derivative.compDisplacement D) D₁)) := by
  intro t x
  let C := A.compDisplacement D
  let C₁ := (A₁.compDisplacement D).add (SmoothTimeField.applyField (A.derivative.compDisplacement D) D₁)
  have hh := EulerSeparatingTimeDerivative.hasDerivWithinAt T hT
    (sliceFamily T C x) (sliceFamily T C₁ x)
    (fun _ : Unit => ContinuousLinearMap.id ℝ V)
    (by intro u v huv; exact congrFun huv ())
    (by
      intro _ s hs
      exact compDisplacement_time_interior A A₁ D D₁ hA hD ⟨s,hs.1.le,hs.2.le⟩ hs x)
    t
  exact hh

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal child map X(t,Y(t,a)), its actual velocity, and its
actual acceleration, as continuous smooth coefficient paths. -/

noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace EulerChildParticleTime

open Set SmoothTimeField

variable {K E : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def firstTerm (P D V : SmoothTimeField K E E) : SmoothTimeField K E E :=
  applyField (P.derivative.compDisplacement D) V

def secondTerm (P D V : SmoothTimeField K E E) : SmoothTimeField K E E :=
  applyField (applyField (P.derivative.derivative.compDisplacement D) V) V

def displacement (P D : SmoothTimeField K E E) : SmoothTimeField K E E :=
  (P.compDisplacement D).add D

def velocity (P P₁ D D₁ : SmoothTimeField K E E) : SmoothTimeField K E E :=
  ((P₁.compDisplacement D).add D₁).add (firstTerm P D D₁)

def acceleration (P P₁ P₂ D D₁ D₂ : SmoothTimeField K E E) : SmoothTimeField K E E :=
  (((((P₂.compDisplacement D).add (firstTerm P₁ D D₁)).add
    (firstTerm P₁ D D₁)).add (secondTerm P D D₁)).add D₂).add (firstTerm P D D₂)

@[simp] theorem firstTerm_apply (P D V : SmoothTimeField K E E) (t : K) (x : E) :
    (firstTerm P D V).field t x = fderiv ℝ (P.field t : E → E) (x+D.field t x) (V.field t x) := by
  change P.derivativeField t (x+D.field t x) (V.field t x) = _
  rw [P.derivativeField_eq]

@[simp] theorem secondTerm_apply (P D V : SmoothTimeField K E E) (t : K) (x : E) :
    (secondTerm P D V).field t x =
      fderiv ℝ (fderiv ℝ (P.field t : E → E)) (x+D.field t x) (V.field t x) (V.field t x) := by
  change P.derivative.derivativeField t (x+D.field t x) (V.field t x) (V.field t x) = _
  rw [P.derivative.derivativeField_eq]
  have he : (P.derivative.field t : E → E →L[ℝ] E) = fderiv ℝ (P.field t : E → E) :=
    funext (P.derivativeField_eq t)
  rw [he]

@[simp] theorem displacement_apply (P D : SmoothTimeField K E E) (t : K) (x : E) :
    (displacement P D).field t x = P.field t (x+D.field t x)+D.field t x := rfl

@[simp] theorem velocity_apply (P P₁ D D₁ : SmoothTimeField K E E) (t : K) (x : E) :
    (velocity P P₁ D D₁).field t x = P₁.field t (x+D.field t x)+D₁.field t x+
      fderiv ℝ (P.field t : E → E) (x+D.field t x) (D₁.field t x) := by
  simp only [velocity,SmoothTimeField.add_apply,compDisplacement_apply,firstTerm_apply]

@[simp] theorem acceleration_apply (P P₁ P₂ D D₁ D₂ : SmoothTimeField K E E) (t : K) (x : E) :
    (acceleration P P₁ P₂ D D₁ D₂).field t x = P₂.field t (x+D.field t x)+
      fderiv ℝ (P₁.field t : E → E) (x+D.field t x) (D₁.field t x)+
      fderiv ℝ (P₁.field t : E → E) (x+D.field t x) (D₁.field t x)+
      fderiv ℝ (fderiv ℝ (P.field t : E → E)) (x+D.field t x) (D₁.field t x) (D₁.field t x)+
      D₂.field t x+fderiv ℝ (P.field t : E → E) (x+D.field t x) (D₂.field t x) := by
  simp only [acceleration,SmoothTimeField.add_apply,compDisplacement_apply,firstTerm_apply,secondTerm_apply]

theorem map_composition (P D : SmoothTimeField K E E) (t : K) (x : E) :
    x+(displacement P D).field t x =
      (x+D.field t x)+P.field t (x+D.field t x) := by
  rw [displacement_apply]
  abel

section Time

variable {T : ℝ} {hT : 0 ≤ T} [CompleteSpace E]
  {P P₁ P₂ D D₁ D₂ : SmoothTimeField (Icc (0 : ℝ) T) E E}

theorem displacement_time (hP : TimeDerivative T hT P P₁) (hD : TimeDerivative T hT D D₁) :
    TimeDerivative T hT (displacement P D) (velocity P P₁ D D₁) := by
  have h := (hP.compDisplacement hD).add hD
  apply h.congr_fields (fun _ _ => rfl)
  intro t x
  simp only [velocity,firstTerm,SmoothTimeField.add_apply,applyField_apply,compDisplacement_apply]
  abel

variable [FiniteDimensional ℝ E]

theorem velocity_time (hP : TimeDerivative T hT P P₁) (hP₁ : TimeDerivative T hT P₁ P₂)
    (hD : TimeDerivative T hT D D₁) (hD₁ : TimeDerivative T hT D₁ D₂) :
    TimeDerivative T hT (velocity P P₁ D D₁) (acceleration P P₁ P₂ D D₁ D₂) := by
  have hd := SmoothTimeField.TimeDerivative.derivative T hT P P₁ hP
  have hp := (hd.compDisplacement hD).applyField hD₁
  have h := ((hP₁.compDisplacement hD).add hD₁).add hp
  apply h.congr_fields (fun _ _ => rfl)
  intro t x
  simp only [acceleration,firstTerm,secondTerm,SmoothTimeField.add_apply,applyField_apply,compDisplacement_apply,
    _root_.add_apply]
  abel

end Time
end EulerChildParticleTime
end
end EulerChunkUnit


