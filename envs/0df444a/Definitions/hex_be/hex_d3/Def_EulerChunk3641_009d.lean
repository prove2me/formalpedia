-- Prove2me | Definitions.hex_be.hex_d3.Def_EulerChunk3641_009d
-- name    : EulerChunk3641_009d
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T07:42:56.23248+00:00
-- url     : https://prove2.me/theorems/bed3a480-666d-52a9-a9bc-3f4c7be21cc3
-- title:
--   Euler blowup chunk 009d (#3641)
-- statement:
--   Chunk 009d of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
import Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
import Definitions.hex_76.hex_03.Def_EulerChunk3641_008g
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

import Definitions.hex_c3.hex_f4.Def_EulerChunk3641_009
import Definitions.hex_b3.hex_ba.Def_EulerChunk3641_009c
import Definitions.hex_61.hex_6f.Def_EulerChunk3641_009b
import Definitions.hex_b3.hex_ba.Def_EulerChunk3641_009c
section EulerChunkUnit

/-!
# Time-dependent inverse of a coercive transverse Gram matrix

The coefficient inverse and its derivative are constructed from the frame and
its quantitative lower bound. These are coefficient theorems, independent of
any chosen variational solution.
-/

noncomputable section

namespace EulerTransverseGramPath

open Set ContinuousLinearMap EulerCoerciveProjection EulerInverseRegularity
  EulerTransverseGramInverse EulerTimeH1OperatorProduct EulerVolterraConvolution

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The within-set derivative of an actual adjoint. -/
theorem hasDerivWithinAt_adjoint (Q : ℝ → U →L[ℝ] E) (Q₁ : U →L[ℝ] E)
    (s : Set ℝ) (t : ℝ) (hQ : HasDerivWithinAt Q Q₁ s t) :
    HasDerivWithinAt (fun r => (Q r).adjoint) Q₁.adjoint s t :=
  ((realAdjoint (U := U) (E := E)).hasFDerivAt).comp_hasDerivWithinAt t hQ

/-- The within-set derivative of an actual Gram matrix. -/
theorem hasDerivWithinAt_gram (Q : ℝ → U →L[ℝ] E) (Q₁ : U →L[ℝ] E)
    (s : Set ℝ) (t : ℝ) (hQ : HasDerivWithinAt Q Q₁ s t) :
    HasDerivWithinAt (fun r => gram (Q r))
      (Q₁.adjoint.comp (Q t) + (Q t).adjoint.comp Q₁) s t :=
  (hasDerivWithinAt_adjoint Q Q₁ s t hQ).clm_comp hQ

/-- Actual inverse differentiation is valid within the time interval, including endpoints. -/
theorem hasDerivWithinAt_gramInverse (Q : ℝ → U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ r x, c * ‖x‖ ^ 2 ≤ ‖Q r x‖ ^ 2)
    (Q₁ : U →L[ℝ] E) (s : Set ℝ) (t : ℝ)
    (hd : HasDerivWithinAt Q Q₁ s t) :
    HasDerivWithinAt (fun r => gramInverse (Q r) c hc (hQ r))
      (-(gramInverse (Q t) c hc (hQ t)).comp
        ((Q₁.adjoint.comp (Q t) + (Q t).adjoint.comp Q₁).comp
          (gramInverse (Q t) c hc (hQ t)))) s t := by
  let B := gram (Q t)
  let hB := gram_coercive (Q t) c (hQ t)
  let u : (U →L[ℝ] U)ˣ := (coerciveEquiv B c hc hB).toUnit
  have hu : (u : U →L[ℝ] U) = B := by
    ext x
    exact coerciveEquiv_apply B c hc hB x
  have hui : (↑u⁻¹ : U →L[ℝ] U) = gramInverse (Q t) c hc (hQ t) := rfl
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have hcomp := hi.comp_hasDerivWithinAt t (hasDerivWithinAt_gram Q Q₁ s t hd)
  have hfun : (fun r => gramInverse (Q r) c hc (hQ r)) =
      Ring.inverse ∘ (fun r => gram (Q r)) := by
    funext r
    exact coerciveInverse_eq_ringInverse (gram (Q r)) c hc (gram_coercive (Q r) c (hQ r))
  rw [hfun]
  simpa only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hui,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hcomp

variable (T : ℝ)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c)
  (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)

/-- Continuous Gram coefficient, constructed by the actual adjoint and composition. -/
def gramPath : C(Icc (0 : ℝ) T, U →L[ℝ] U) :=
  ⟨fun t => gram (Q t),
    ((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous).clm_comp Q.continuous⟩

/-- Continuous derivative coefficient of the Gram matrix. -/
def gramDerivativePath : C(Icc (0 : ℝ) T, U →L[ℝ] U) :=
  ⟨fun t => (Q₁ t).adjoint.comp (Q t) + (Q t).adjoint.comp (Q₁ t),
    (((realAdjoint (U := U) (E := E)).continuous.comp Q₁.continuous).clm_comp
      Q.continuous).add
      (((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous).clm_comp
        Q₁.continuous)⟩

/-- The genuinely constructed Gram inverse varies continuously on the interval. -/
def gramInversePath : C(Icc (0 : ℝ) T, U →L[ℝ] U) where
  toFun t := gramInverse (Q t) c hc (hQ t)
  continuous_toFun := by
    have heq : (fun t => gramInverse (Q t) c hc (hQ t)) =
        fun t => Ring.inverse (gram (Q t)) := by
      funext t
      exact coerciveInverse_eq_ringInverse (gram (Q t)) c hc (gram_coercive (Q t) c (hQ t))
    rw [heq, continuous_iff_continuousAt]
    intro t
    let e := coerciveEquiv (gram (Q t)) c hc (gram_coercive (Q t) c (hQ t))
    have he : (e.toUnit : U →L[ℝ] U) = gram (Q t) := by
      ext x
      exact coerciveEquiv_apply (gram (Q t)) c hc (gram_coercive (Q t) c (hQ t)) x
    have hcont := (hasFDerivAt_ringInverse (𝕜 := ℝ) e.toUnit).continuousAt
    rw [he] at hcont
    exact hcont.comp (x := t) (gramPath T Q).continuous.continuousAt

/-- Explicit continuous coefficient of the inverse derivative `-K⁻¹ K' K⁻¹`. -/
def gramInverseDerivativePath : C(Icc (0 : ℝ) T, U →L[ℝ] U) :=
  ⟨fun t => -(gramInversePath T Q c hc hQ t).comp
      ((gramDerivativePath T Q Q₁ t).comp (gramInversePath T Q c hc hQ t)),
    ((gramInversePath T Q c hc hQ).continuous.clm_comp
      ((gramDerivativePath T Q Q₁).continuous.clm_comp
        (gramInversePath T Q c hc hQ).continuous)).neg⟩

/-- The canonical left-inverse coefficient is continuous. -/
def frameLeftInversePath : C(Icc (0 : ℝ) T, E →L[ℝ] U) :=
  ⟨fun t => (gramInversePath T Q c hc hQ t).comp (Q t).adjoint,
    (gramInversePath T Q c hc hQ).continuous.clm_comp
      ((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous)⟩

/-- The continuous coefficient of the derivative of the frame left inverse. -/
def frameLeftInverseDerivativePath : C(Icc (0 : ℝ) T, E →L[ℝ] U) :=
  ⟨fun t => (gramInverseDerivativePath T Q Q₁ c hc hQ t).comp (Q t).adjoint +
      (gramInversePath T Q c hc hQ t).comp (Q₁ t).adjoint,
    ((gramInverseDerivativePath T Q Q₁ c hc hQ).continuous.clm_comp
      ((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous)).add
      ((gramInversePath T Q c hc hQ).continuous.clm_comp
        ((realAdjoint (U := U) (E := E)).continuous.comp Q₁.continuous))⟩

variable (hT : 0 ≤ T)
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)

include hd in
/-- The constructed inverse coefficient has its claimed within-interval derivative. -/
theorem gramInversePath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (gramInversePath T Q c hc hQ))
      (gramInverseDerivativePath T Q Q₁ c hc hQ t) (Icc (0 : ℝ) T) t := by
  have hi := hasDerivWithinAt_gramInverse (extendPath T hT Q) c hc
    (fun r => hQ (projIcc 0 T hT r)) (Q₁ t) (Icc (0 : ℝ) T) t (hd t)
  convert hi using 1
  · rfl
  · simp only [extendPath, projIcc_of_mem hT t.property]
    rfl

include hd in
/-- The constructed frame left inverse has its claimed within-interval derivative. -/
theorem frameLeftInversePath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (frameLeftInversePath T Q c hc hQ))
      (frameLeftInverseDerivativePath T Q Q₁ c hc hQ t) (Icc (0 : ℝ) T) t := by
  have hi := (gramInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd t).clm_comp
    (hasDerivWithinAt_adjoint (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t (hd t))
  convert hi using 1
  · rfl
  · simp only [extendPath, projIcc_of_mem hT t.property]
    rfl

end EulerTransverseGramPath
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Recovering the source's transverse coordinates

The moving plane with normal `(F⁻¹)* m₀` is exactly the image under `F` of
the fixed plane `m₀⊥`.  Orthogonal projection gives a bounded coordinate map,
and on the moving plane its reconstruction is the identity.  These are
coefficient identities, not assumptions about a differential inverse.
-/

noncomputable section

namespace EulerTransverseFrameCoordinates

open InnerProductSpace ContinuousLinearMap

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The fixed reference transverse plane. -/
abbrev referencePlane (m₀ : E) : Submodule ℝ E := (ℝ ∙ m₀)ᗮ

/-- The actual pulled-back normal used by the packet construction. -/
def movingNormal (F : E ≃L[ℝ] E) (m₀ : E) : E := F.symm.toContinuousLinearMap.adjoint m₀

/-- Bounded recovery of fixed-plane coordinates from a physical displacement. -/
def coordinates (F : E ≃L[ℝ] E) (m₀ : E) : E →L[ℝ] referencePlane m₀ :=
  (referencePlane m₀).orthogonalProjectionOnto.comp F.symm.toContinuousLinearMap

/-- Moving tangency is exactly fixed-plane membership after applying `F⁻¹`. -/
theorem tangent_iff (F : E ≃L[ℝ] E) (m₀ η : E) :
    ⟪movingNormal F m₀, η⟫_ℝ = 0 ↔ F.symm η ∈ referencePlane m₀ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  unfold movingNormal
  rw [adjoint_inner_left]
  rfl

/-- Reconstructing a tangent displacement from its recovered coordinates is exact. -/
theorem reconstruct (F : E ≃L[ℝ] E) (m₀ η : E)
    (hη : ⟪movingNormal F m₀, η⟫_ℝ = 0) :
    F (coordinates F m₀ η : E) = η := by
  have hm : F.symm η ∈ referencePlane m₀ := (tangent_iff F m₀ η).1 hη
  have hp := (referencePlane m₀).orthogonalProjectionOnto_mem_subspace_eq_self
    (⟨F.symm η, hm⟩ : referencePlane m₀)
  change F ((referencePlane m₀).orthogonalProjectionOnto (F.symm η) : E) = η
  rw [hp]
  exact F.apply_symm_apply η

omit [CompleteSpace E] in
/-- The coordinate map is a left inverse to `F` restricted to the reference plane. -/
theorem coordinates_leftInverse (F : E ≃L[ℝ] E) (m₀ : E) (ξ : referencePlane m₀) :
    coordinates F m₀ (F (ξ : E)) = ξ := by
  change (referencePlane m₀).orthogonalProjectionOnto (F.symm (F (ξ : E))) = ξ
  rw [F.symm_apply_apply]
  exact (referencePlane m₀).orthogonalProjectionOnto_mem_subspace_eq_self ξ

omit [CompleteSpace E] in
/-- The coordinate map has the expected polynomial bound from the inverse frame. -/
theorem coordinates_norm (F : E ≃L[ℝ] E) (m₀ η : E) :
    ‖coordinates F m₀ η‖ ≤ ‖F.symm.toContinuousLinearMap‖ * ‖η‖ := by
  exact ((referencePlane m₀).norm_orthogonalProjectionOnto_apply_le (F.symm η)).trans
    (F.symm.toContinuousLinearMap.le_opNorm η)

/-- Any orthonormal identification with the fixed plane gives the source's `R⊥` coordinates. -/
def frameCoordinates (F : E ≃L[ℝ] E) (m₀ : E)
    (R : U ≃ₗᵢ[ℝ] referencePlane m₀) : E →L[ℝ] U :=
  R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (coordinates F m₀)

/-- The full source reconstruction `η = F R⊥ ξ` follows from moving tangency. -/
theorem frame_reconstruct (F : E ≃L[ℝ] E) (m₀ η : E)
    (R : U ≃ₗᵢ[ℝ] referencePlane m₀) (hη : ⟪movingNormal F m₀, η⟫_ℝ = 0) :
    F (R (frameCoordinates F m₀ R η) : E) = η := by
  change F (R (R.symm (coordinates F m₀ η)) : E) = η
  rw [R.apply_symm_apply]
  exact reconstruct F m₀ η hη

omit [CompleteSpace E] in
/-- Passing to an orthonormal coordinate basis has no extra norm cost. -/
theorem frameCoordinates_norm (F : E ≃L[ℝ] E) (m₀ η : E)
    (R : U ≃ₗᵢ[ℝ] referencePlane m₀) :
    ‖frameCoordinates F m₀ R η‖ ≤ ‖F.symm.toContinuousLinearMap‖ * ‖η‖ := by
  change ‖R.symm (coordinates F m₀ η)‖ ≤ _
  rw [R.symm.norm_map]
  exact coordinates_norm F m₀ η

section Paths

variable {X : Type*} [TopologicalSpace X]

/-- Applying a continuous inverse-frame path produces actual continuous
transverse coordinates, not separate incompatible pointwise choices. -/
def coordinatePath (m₀ : E) (R : U ≃ₗᵢ[ℝ] referencePlane m₀)
    (A : C(X, E →L[ℝ] E)) (η : C(X, E)) : C(X, U) :=
  ⟨fun t => R.symm ((referencePlane m₀).orthogonalProjectionOnto (A t (η t))),
    R.symm.continuous.comp ((referencePlane m₀).orthogonalProjectionOnto.continuous.comp
      (A.continuous.clm_apply η.continuous))⟩

/-- The recovered continuous coordinates reconstruct every tangent displacement. -/
theorem coordinatePath_reconstruct (m₀ : E) (R : U ≃ₗᵢ[ℝ] referencePlane m₀)
    (F : X → E ≃L[ℝ] E) (A : C(X, E →L[ℝ] E))
    (hA : ∀ t, A t = (F t).symm.toContinuousLinearMap) (η : C(X, E))
    (hη : ∀ t, ⟪movingNormal (F t) m₀, η t⟫_ℝ = 0) (t : X) :
    F t (R (coordinatePath m₀ R A η t) : E) = η t := by
  change F t (R (R.symm ((referencePlane m₀).orthogonalProjectionOnto
    (A t (η t)))) : E) = η t
  rw [hA t]
  exact frame_reconstruct (F t) m₀ (η t) R (hη t)

omit [CompleteSpace E] in
/-- Zero endpoint displacements give zero endpoint coordinates. -/
theorem coordinatePath_zero_at (m₀ : E) (R : U ≃ₗᵢ[ℝ] referencePlane m₀)
    (A : C(X, E →L[ℝ] E)) (η : C(X, E)) (t : X) (hη : η t = 0) :
    coordinatePath m₀ R A η t = 0 := by
  change R.symm ((referencePlane m₀).orthogonalProjectionOnto (A t (η t))) = 0
  simp only [hη, map_zero]

omit [CompleteSpace E] in
/-- Pointwise coordinate control only pays the actual inverse-frame norm. -/
theorem coordinatePath_norm (m₀ : E) (R : U ≃ₗᵢ[ℝ] referencePlane m₀)
    (A : C(X, E →L[ℝ] E)) (η : C(X, E)) (t : X) :
    ‖coordinatePath m₀ R A η t‖ ≤ ‖A t‖ * ‖η t‖ := by
  change ‖R.symm ((referencePlane m₀).orthogonalProjectionOnto (A t (η t)))‖ ≤ _
  rw [R.symm.norm_map]
  exact ((referencePlane m₀).norm_orthogonalProjectionOnto_apply_le (A t (η t))).trans
    ((A t).le_opNorm (η t))

end Paths

end EulerTransverseFrameCoordinates
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual zero-endpoint transverse displacement inverse

We use the derivative of the physical displacement as the Hilbert-space
variable.  Terminal integration supplies the displacement.  Its initial trace
and its moving normal component are bounded linear constraints, hence define a
closed Hilbert subspace.  The kinetic energy is exactly the squared norm on this
space; no norm equivalence or pre-existing differential inverse is assumed.

This constructs the weak transverse inverse in source lines 172--184.  The
coordinate identity `η = F R ξ` and strong coordinate evolution require the
separate frame and regularity arguments; they are not assumed in this file.
-/

noncomputable section

namespace EulerTransverseVariationalInverse

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerVolterraConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Derivatives of actual zero-endpoint displacements tangent to the moving plane. -/
def transverseDerivatives (T : ℝ) (hT : 0 ≤ T) (m : Icc (0 : ℝ) T → E) :
    Submodule ℝ (TimeLp T E) where
  carrier := {u | initialTrace T hT u = 0 ∧
    ∀ t, ⟪m t, terminalPrimitive T hT u t⟫_ℝ = 0}
  zero_mem' := by
    constructor
    · exact map_zero _
    · intro t
      simp only [map_zero, ContinuousMap.zero_apply, inner_zero_right]
  add_mem' := by
    intro u v hu hv
    constructor
    · simp only [map_add, hu.1, hv.1, add_zero]
    · intro t
      simp only [map_add, ContinuousMap.add_apply, inner_add_right, hu.2 t, hv.2 t,
        add_zero]
  smul_mem' := by
    intro a u hu
    constructor
    · simp only [map_smul, hu.1, smul_zero]
    · intro t
      simp only [map_smul, ContinuousMap.smul_apply, inner_smul_right, hu.2 t,
        mul_zero]

/-- The two endpoint and moving tangency conditions are closed constraints. -/
theorem transverseDerivatives_closed (T : ℝ) (hT : 0 ≤ T) (m : Icc (0 : ℝ) T → E) :
    IsClosed (transverseDerivatives T hT m : Set (TimeLp T E)) := by
  change IsClosed {u : TimeLp T E | initialTrace T hT u = 0 ∧
    ∀ t, ⟪m t, terminalPrimitive T hT u t⟫_ℝ = 0}
  rw [Set.ofPred_and, Set.ofPred_forall]
  apply (isClosed_eq (initialTrace T hT).continuous continuous_const).inter
  apply isClosed_iInter
  intro t
  exact isClosed_eq
    (continuous_const.inner ((ContinuousMap.evalCLM ℝ t).continuous.comp
      (terminalPrimitive T hT).continuous)) continuous_const

/-- Closedness supplies completeness for the actual displacement-derivative space. -/
instance transverseDerivatives_complete [CompleteSpace E] (T : ℝ) (hT : 0 ≤ T)
    (m : Icc (0 : ℝ) T → E) : CompleteSpace (transverseDerivatives T hT m) :=
  (transverseDerivatives_closed T hT m).completeSpace_coe

/-- The zero initial trace is exactly the zero-mean condition on the time derivative. -/
theorem transverseDerivatives_integral_zero (T : ℝ) (hT : 0 ≤ T)
    (m : Icc (0 : ℝ) T → E) (u : transverseDerivatives T hT m) :
    (∫ t in 0..T, (u : TimeLp T E) t) = 0 := by
  have hi := u.property.1
  rw [initialTrace_eq_integral] at hi
  exact neg_eq_zero.mp hi

/-- Every genuine absolutely continuous zero-endpoint transverse path with an
L² derivative belongs to this Hilbert model.  Thus the test space is not an
assumed family of already solved displacements. -/
theorem derivative_mem_of_ac [CompleteSpace E] (T : ℝ) (hT : 0 ≤ T)
    (m : Icc (0 : ℝ) T → E) (u : TimeLp T E) (η : ℝ → E)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (u t) t)
    (hzero : η 0 = 0) (hterminal : η T = 0)
    (htangent : ∀ t : Icc (0 : ℝ) T, ⟪m t, η t⟫_ℝ = 0) :
    u ∈ transverseDerivatives T hT m := by
  have heq := eq_realPrimitive_of_ac_hasDerivAt_ae T hT u η hη hder hterminal
  constructor
  · change realPrimitive T u 0 = 0
    rw [← heq 0 ⟨le_rfl, hT⟩, hzero]
  · intro t
    change ⟪m t, realPrimitive T u t⟫_ℝ = 0
    rw [← heq t t.property]
    exact htangent t

/-- The actual terminal primitive restricted to the transverse derivative space. -/
def transversePrimitive (T : ℝ) (hT : 0 ≤ T) (m : Icc (0 : ℝ) T → E) :
    transverseDerivatives T hT m →L[ℝ] TimeLp T E :=
  (primitiveTimeLp T hT).comp (transverseDerivatives T hT m).subtypeL

/-- The sharp time Poincaré bound holds on the actual transverse space. -/
theorem transversePrimitive_norm_sq (T : ℝ) (hT : 0 ≤ T)
    (m : Icc (0 : ℝ) T → E) (u : transverseDerivatives T hT m) :
    ‖transversePrimitive T hT m u‖ ^ 2 ≤ T ^ 2 / 2 * ‖u‖ ^ 2 :=
  primitiveTimeLp_norm_sq_le T hT (u : TimeLp T E)

/-- A convenient polynomial operator bound for the terminal primitive. -/
theorem transversePrimitive_norm_le (T : ℝ) (hT : 0 ≤ T)
    (m : Icc (0 : ℝ) T → E) : ‖transversePrimitive T hT m‖ ≤ T := by
  apply ContinuousLinearMap.opNorm_le_bound _ hT
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT (norm_nonneg u))).1
  calc
    ‖transversePrimitive T hT m u‖ ^ 2 ≤ T ^ 2 / 2 * ‖u‖ ^ 2 :=
      transversePrimitive_norm_sq T hT m u
    _ ≤ T ^ 2 * ‖u‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖u‖)
      nlinarith only [sq_nonneg T]
    _ = (T * ‖u‖) ^ 2 := by ring

variable [CompleteSpace E]
variable (T : ℝ) (hT : 0 ≤ T) (m : Icc (0 : ℝ) T → E)
variable (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
variable (K : ℝ) (hK : 0 ≤ K)
variable (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
variable (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

/-- The actual transverse forcing-to-derivative map, constructed from the
primitive and the given time-dependent Hessian. -/
def transverseSolver : TimeLp T E →L[ℝ] transverseDerivatives T hT m :=
  dirichletSolver (transversePrimitive T hT m) (timeMultiplier T hT H)
    (T ^ 2 / 2) K hK (transversePrimitive_norm_sq T hT m)
    (timeMultiplier_quadratic_upper T hT H K hH) hsmall

/-- The continuous displacement is constructed by integrating its solved derivative. -/
def transverseDisplacement : TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (terminalPrimitive T hT).comp
    ((transverseDerivatives T hT m).subtypeL.comp
      (transverseSolver T hT m H K hK hH hsmall))

/-- The solved displacement vanishes at the initial endpoint. -/
theorem transverseDisplacement_initial (f : TimeLp T E) :
    transverseDisplacement T hT m H K hK hH hsmall f ⟨0, le_rfl, hT⟩ = 0 :=
  (transverseSolver T hT m H K hK hH hsmall f).property.1

/-- The solved displacement vanishes at the terminal endpoint. -/
theorem transverseDisplacement_terminal (f : TimeLp T E) :
    transverseDisplacement T hT m H K hK hH hsmall f ⟨T, hT, le_rfl⟩ = 0 := by
  change terminalPrimitive T hT
    (transverseSolver T hT m H K hK hH hsmall f : TimeLp T E) ⟨T, hT, le_rfl⟩ = 0
  exact terminalPrimitive_terminal T hT
    (transverseSolver T hT m H K hK hH hsmall f : TimeLp T E)

/-- The solved displacement belongs to the actual moving transverse plane. -/
theorem transverseDisplacement_tangent (f : TimeLp T E) (t : Icc (0 : ℝ) T) :
    ⟪m t, transverseDisplacement T hT m H K hK hH hsmall f t⟫_ℝ = 0 :=
  (transverseSolver T hT m H K hK hH hsmall f).property.2 t

/-- The derivative of the constructed displacement is the solved L² field,
as an actual almost-everywhere derivative of its continuous real-time representative. -/
theorem transverseDisplacement_hasDerivAt_ae (f : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (realPrimitive T
        (transverseSolver T hT m H K hK hH hsmall f : TimeLp T E))
        ((transverseSolver T hT m H K hK hH hsmall f : TimeLp T E) t) t :=
  realPrimitive_hasDerivAt_ae T
    (transverseSolver T hT m H K hK hH hsmall f : TimeLp T E)

/-- The actual weak transverse displacement equation, tested against every
zero-endpoint displacement in the same moving plane. -/
theorem transverseSolver_weak (f : TimeLp T E) (v : transverseDerivatives T hT m) :
    let u := transverseSolver T hT m H K hK hH hsmall f
    ⟪(u : TimeLp T E), (v : TimeLp T E)⟫_ℝ -
        ⟪timeMultiplier T hT H (transversePrimitive T hT m u),
          transversePrimitive T hT m v⟫_ℝ =
      -⟪f, transversePrimitive T hT m v⟫_ℝ :=
  dirichletSolver_weak (transversePrimitive T hT m) (timeMultiplier T hT H)
    (T ^ 2 / 2) K hK (transversePrimitive_norm_sq T hT m)
    (timeMultiplier_quadratic_upper T hT H K hH) hsmall f v

/-- The constructed weak inverse is unique in the actual transverse displacement space. -/
theorem transverseSolver_unique (f : TimeLp T E) (u : transverseDerivatives T hT m)
    (hu : ∀ v : transverseDerivatives T hT m,
      ⟪(u : TimeLp T E), (v : TimeLp T E)⟫_ℝ -
          ⟪timeMultiplier T hT H (transversePrimitive T hT m u),
            transversePrimitive T hT m v⟫_ℝ =
        -⟪f, transversePrimitive T hT m v⟫_ℝ) :
    u = transverseSolver T hT m H K hK hH hsmall f :=
  dirichletSolver_unique (transversePrimitive T hT m) (timeMultiplier T hT H)
    (T ^ 2 / 2) K hK (transversePrimitive_norm_sq T hT m)
    (timeMultiplier_quadratic_upper T hT H K hH) hsmall f u hu

/-- The solved derivative has a polynomial finite-time bound, with no exponential in H. -/
theorem transverseSolver_norm (f : TimeLp T E) :
    ‖transverseSolver T hT m H K hK hH hsmall f‖ ≤ 2 * T * ‖f‖ := by
  apply (dirichletSolver_norm (transversePrimitive T hT m) (timeMultiplier T hT H)
    (T ^ 2 / 2) K hK (transversePrimitive_norm_sq T hT m)
    (timeMultiplier_quadratic_upper T hT H K hH) hsmall f).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (transversePrimitive_norm_le T hT m) (by norm_num))
    (norm_nonneg f)

/-- Zero forcing has zero displacement, the pointwise-in-label support preservation property. -/
@[simp] theorem transverseDisplacement_zero :
    transverseDisplacement T hT m H K hK hH hsmall 0 = 0 := map_zero _

/-- The inverse preserves sign, hence oddness in a parameter with unchanged coefficients. -/
theorem transverseDisplacement_neg (f : TimeLp T E) :
    transverseDisplacement T hT m H K hK hH hsmall (-f) =
      -transverseDisplacement T hT m H K hK hH hsmall f := map_neg _ _

/-- A zero angle mean of the forcing gives a zero angle mean of the displacement.
The measure can be the normalized periodic angle measure; coefficients are fixed in this parameter. -/
theorem transverseDisplacement_integral_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → TimeLp T E) (hf : Integrable f μ)
    (hmean : ∫ a, f a ∂μ = 0) :
    (∫ a, transverseDisplacement T hT m H K hK hH hsmall (f a) ∂μ) = 0 := by
  rw [(transverseDisplacement T hT m H K hK hH hsmall).integral_comp_comm hf,
    hmean, map_zero]

include K hK hH hsmall in
/-- Existence and uniqueness follow from the actual sharp time primitive estimate,
the pointwise potential bound, and closed transverse constraints. -/
theorem existsUnique_transverse_weak_solution (f : TimeLp T E) :
    ∃! u : transverseDerivatives T hT m,
      ∀ v : transverseDerivatives T hT m,
        ⟪(u : TimeLp T E), (v : TimeLp T E)⟫_ℝ -
            ⟪timeMultiplier T hT H (transversePrimitive T hT m u),
              transversePrimitive T hT m v⟫_ℝ =
          -⟪f, transversePrimitive T hT m v⟫_ℝ := by
  exact ⟨transverseSolver T hT m H K hK hH hsmall f,
    transverseSolver_weak T hT m H K hK hH hsmall f,
    fun u hu => transverseSolver_unique T hT m H K hK hH hsmall f u hu⟩

include K hK hH hsmall in
/-- The actual weak inverse has the source's form `η = F R⊥ ξ`, with continuous
coordinates and both endpoint conditions.  The frame is prescribed coefficient
data; neither a displacement nor a differential inverse is supplied. -/
theorem exists_transverse_frame_displacement
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (m₀ : E) (R : U ≃ₗᵢ[ℝ] EulerTransverseFrameCoordinates.referencePlane m₀)
    (F : Icc (0 : ℝ) T → E ≃L[ℝ] E)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hA : ∀ t, A t = (F t).symm.toContinuousLinearMap) (f : TimeLp T E) :
    let mF := fun t => EulerTransverseFrameCoordinates.movingNormal (F t) m₀
    ∃ (u : transverseDerivatives T hT mF)
      (η : C(Icc (0 : ℝ) T, E)) (ξ : C(Icc (0 : ℝ) T, U)),
      η = terminalPrimitive T hT (u : TimeLp T E) ∧
      η ⟨0, le_rfl, hT⟩ = 0 ∧ η ⟨T, hT, le_rfl⟩ = 0 ∧
      ξ ⟨0, le_rfl, hT⟩ = 0 ∧ ξ ⟨T, hT, le_rfl⟩ = 0 ∧
      (∀ t, F t (R (ξ t) : E) = η t) ∧
      ‖u‖ ≤ 2 * T * ‖f‖ ∧
      ∀ v : transverseDerivatives T hT mF,
        ⟪(u : TimeLp T E), (v : TimeLp T E)⟫_ℝ -
          ⟪timeMultiplier T hT H (transversePrimitive T hT mF u),
            transversePrimitive T hT mF v⟫_ℝ =
          -⟪f, transversePrimitive T hT mF v⟫_ℝ := by
  let mF := fun t => EulerTransverseFrameCoordinates.movingNormal (F t) m₀
  let u := transverseSolver T hT mF H K hK hH hsmall f
  let η := transverseDisplacement T hT mF H K hK hH hsmall f
  let ξ := EulerTransverseFrameCoordinates.coordinatePath m₀ R A η
  have h0 : η ⟨0, le_rfl, hT⟩ = 0 :=
    transverseDisplacement_initial T hT mF H K hK hH hsmall f
  have hT' : η ⟨T, hT, le_rfl⟩ = 0 :=
    transverseDisplacement_terminal T hT mF H K hK hH hsmall f
  refine ⟨u, η, ξ, rfl, h0, hT', ?_, ?_, ?_,
    transverseSolver_norm T hT mF H K hK hH hsmall f,
    transverseSolver_weak T hT mF H K hK hH hsmall f⟩
  · exact EulerTransverseFrameCoordinates.coordinatePath_zero_at m₀ R A η _ h0
  · exact EulerTransverseFrameCoordinates.coordinatePath_zero_at m₀ R A η _ hT'
  · exact EulerTransverseFrameCoordinates.coordinatePath_reconstruct m₀ R F A hA η
      (transverseDisplacement_tangent T hT mF H K hK hH hsmall f)

end EulerTransverseVariationalInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Recovering actual time derivatives from the zero-endpoint weak identity

The terminal primitive is an explicit integral of an L² equivalence class.
Integration by parts and the kernel of its initial trace identify the strong
momentum representative used by the mean and transverse variational inverses.
-/

noncomputable section

namespace EulerTimeWeakDerivative

open MeasureTheory Set InnerProductSpace EulerTimeLp EulerTerminalTimePrimitive
  EulerVolterraConvolution
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Taking norms preserves absolute continuity by the reverse triangle inequality. -/
theorem absolutelyContinuous_norm {a b : ℝ} {f : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖f t‖) a b := by
  apply squeeze_zero (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) ?_ hf
  intro I
  apply Finset.sum_le_sum
  intro i _
  simpa only [dist_eq_norm] using dist_norm_norm_le (f (I.2 i).1) (f (I.2 i).2)

/-- Real inner products of absolutely continuous Hilbert-valued paths are
absolutely continuous; polarization reduces this to scalar products. -/
theorem absolutelyContinuous_inner {a b : ℝ} {f g : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => ⟪f t, g t⟫_ℝ) a b := by
  have hfn : AbsolutelyContinuousOnInterval (fun t => ‖f t‖) a b :=
    absolutelyContinuous_norm hf
  have hgn : AbsolutelyContinuousOnInterval (fun t => ‖g t‖) a b :=
    absolutelyContinuous_norm hg
  have hsum : AbsolutelyContinuousOnInterval (fun t => ‖f t + g t‖) a b :=
    absolutelyContinuous_norm (hf.add hg)
  have he : (fun t => ⟪f t, g t⟫_ℝ) =
      (fun t => (1 / 2 : ℝ) *
        (‖f t + g t‖ * ‖f t + g t‖ - ‖f t‖ * ‖f t‖ - ‖g t‖ * ‖g t‖)) := by
    funext t
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
    ring
  rw [he]
  exact (((hsum.mul hsum).sub (hfn.mul hfn)).sub (hgn.mul hgn)).const_mul (1 / 2)

variable [CompleteSpace E]

/-- Exact integration by parts for the genuine L² terminal primitives. -/
theorem primitive_inner_identity (T : ℝ) (hT : 0 ≤ T) (f v : TimeLp T E) :
    ⟪primitiveTimeLp T hT f, v⟫_ℝ + ⟪f, primitiveTimeLp T hT v⟫_ℝ =
      -⟪initialTrace T hT f, initialTrace T hT v⟫_ℝ := by
  let φ : ℝ → ℝ := fun t => ⟪realPrimitive T f t, realPrimitive T v t⟫_ℝ
  have hφ : AbsolutelyContinuousOnInterval φ 0 T :=
    absolutelyContinuous_inner (realPrimitive_absolutelyContinuous T f)
      (realPrimitive_absolutelyContinuous T v)
  have hftc : (∫ t, deriv φ t ∂timeMeasure T) = φ T - φ 0 := by
    change (∫ t in Icc (0 : ℝ) T, deriv φ t) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    exact hφ.integral_deriv_eq_sub
  calc
    ⟪primitiveTimeLp T hT f, v⟫_ℝ + ⟪f, primitiveTimeLp T hT v⟫_ℝ =
        ∫ t, ⟪(primitiveTimeLp T hT f : ℝ → E) t, v t⟫_ℝ +
          ⟪f t, (primitiveTimeLp T hT v : ℝ → E) t⟫_ℝ ∂timeMeasure T := by
      rw [L2.inner_def, L2.inner_def]
      exact (integral_add (L2.integrable_inner (primitiveTimeLp T hT f) v)
        (L2.integrable_inner f (primitiveTimeLp T hT v))).symm
    _ = ∫ t, deriv φ t ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [primitiveTimeLp_ae T hT f, primitiveTimeLp_ae T hT v,
        realPrimitive_hasDerivAt_ae T f, realPrimitive_hasDerivAt_ae T v]
        with t hf hv hdf hdv
      rw [hf, hv]
      exact (hdf.inner ℝ hdv).deriv.symm
    _ = -⟪initialTrace T hT f, initialTrace T hT v⟫_ℝ := by
      rw [hftc]
      change ⟪realPrimitive T f T, realPrimitive T v T⟫_ℝ -
          ⟪realPrimitive T f 0, realPrimitive T v 0⟫_ℝ = _
      rw [realPrimitive_terminal, realPrimitive_terminal, inner_zero_left, zero_sub]
      rfl

/-- Zero-endpoint tests remove the boundary term in primitive integration by parts. -/
theorem primitive_inner_zero_trace (T : ℝ) (hT : 0 ≤ T) (f v : TimeLp T E)
    (hv : initialTrace T hT v = 0) :
    ⟪primitiveTimeLp T hT f, v⟫_ℝ = -⟪f, primitiveTimeLp T hT v⟫_ℝ := by
  have h := primitive_inner_identity T hT f v
  rw [hv, inner_zero_right, neg_zero] at h
  linarith

/-- An actual constant time field, embedded in Bochner L². -/
def constantField (T : ℝ) (hT : 0 ≤ T) (c : E) : TimeLp T E :=
  pathLp T hT (ContinuousMap.const (Icc (0 : ℝ) T) c)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The Bochner constant has its literal pointwise representative almost everywhere. -/
theorem constantField_ae (T : ℝ) (hT : 0 ≤ T) (c : E) :
    (constantField T hT c : ℝ → E) =ᵐ[timeMeasure T] fun _ => c :=
  pathLp_ae T hT (ContinuousMap.const (Icc (0 : ℝ) T) c)

omit [CompleteSpace E] in
/-- The trace of the primitive is minus the Bochner integral of the derivative. -/
theorem initialTrace_eq_neg_integral (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    initialTrace T hT u = -(∫ t, u t ∂timeMeasure T) := by
  rw [initialTrace_eq_integral, intervalIntegral.integral_of_le hT]
  congr 1
  exact (integral_Icc_eq_integral_Ioc (f := fun t => u t)).symm

/-- Constant fields pair only with the initial trace of a terminal primitive. -/
theorem constantField_inner (T : ℝ) (hT : 0 ≤ T) (c : E) (v : TimeLp T E) :
    ⟪constantField T hT c, v⟫_ℝ = -⟪c, initialTrace T hT v⟫_ℝ := by
  calc
    ⟪constantField T hT c, v⟫_ℝ = ∫ t, ⟪c, v t⟫_ℝ ∂timeMeasure T := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [constantField_ae T hT c] with t ht
      rw [ht]
    _ = ⟪c, ∫ t, v t ∂timeMeasure T⟫_ℝ :=
      (innerSL ℝ c).integral_comp_comm ((Lp.memLp v).integrable (by norm_num))
    _ = -⟪c, initialTrace T hT v⟫_ℝ := by
      rw [initialTrace_eq_neg_integral, inner_neg_right, neg_neg]

/-- The initial trace of a constant derivative is its value times minus the length. -/
theorem initialTrace_constantField (T : ℝ) (hT : 0 ≤ T) (c : E) :
    initialTrace T hT (constantField T hT c) = (-T) • c := by
  rw [initialTrace_eq_neg_integral]
  rw [integral_congr_ae (constantField_ae T hT c), integral_const]
  simp only [Measure.real_def, timeMeasure, Measure.restrict_apply_univ, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal hT, neg_smul]

/-- Orthogonality to all zero-trace derivatives forces an actual constant L² field. -/
theorem exists_constant_of_zero_trace_orthogonal (T : ℝ) (hT : 0 < T) (r : TimeLp T E)
    (hr : ∀ v : TimeLp T E, initialTrace T hT.le v = 0 → ⟪r, v⟫_ℝ = 0) :
    ∃ c : E, r = constantField T hT.le c := by
  let c : E := (-T)⁻¹ • initialTrace T hT.le r
  let v := r - constantField T hT.le c
  have hc : initialTrace T hT.le (constantField T hT.le c) = initialTrace T hT.le r := by
    rw [initialTrace_constantField]
    dsimp only [c]
    rw [smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hT.ne'), one_smul]
  have hv : initialTrace T hT.le v = 0 := by
    simp only [v, map_sub, hc, sub_self]
  have hcv : ⟪constantField T hT.le c, v⟫_ℝ = 0 := by
    rw [constantField_inner, hv, inner_zero_right, neg_zero]
  have hzero : v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪r - constantField T hT.le c, v⟫_ℝ = 0
    rw [inner_sub_left, hr v hv, hcv, sub_zero]
  exact ⟨c, sub_eq_zero.mp hzero⟩

/-- The zero-endpoint weak derivative identity constructs an actual momentum
representative: a terminal primitive plus a constant. -/
theorem weak_derivative_eq_primitive_add_constant (T : ℝ) (hT : 0 < T)
    (p h : TimeLp T E)
    (hweak : ∀ v : TimeLp T E, initialTrace T hT.le v = 0 →
      ⟪p, v⟫_ℝ = -⟪h, primitiveTimeLp T hT.le v⟫_ℝ) :
    ∃ c : E, p = primitiveTimeLp T hT.le h + constantField T hT.le c := by
  obtain ⟨c, hc⟩ := exists_constant_of_zero_trace_orthogonal T hT
    (p - primitiveTimeLp T hT.le h) (by
      intro v hv
      rw [inner_sub_left, hweak v hv, primitive_inner_zero_trace T hT.le h v hv, sub_self])
  refine ⟨c, ?_⟩
  rw [← hc]
  abel

/-- The weak identity supplies a genuine absolutely continuous representative
whose almost-everywhere derivative is the prescribed momentum forcing. -/
theorem exists_ac_representative_of_weak (T : ℝ) (hT : 0 < T)
    (p h : TimeLp T E)
    (hweak : ∀ v : TimeLp T E, initialTrace T hT.le v = 0 →
      ⟪p, v⟫_ℝ = -⟪h, primitiveTimeLp T hT.le v⟫_ℝ) :
    ∃ η : ℝ → E,
      AbsolutelyContinuousOnInterval η 0 T ∧
      (p : ℝ → E) =ᵐ[timeMeasure T] η ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt η (h t) t := by
  obtain ⟨c, hc⟩ := weak_derivative_eq_primitive_add_constant T hT p h hweak
  refine ⟨fun t => realPrimitive T h t + c, ?_, ?_, ?_⟩
  · exact (realPrimitive_absolutelyContinuous T h).add
      ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval)
  · rw [hc]
    filter_upwards [Lp.coeFn_add (primitiveTimeLp T hT.le h) (constantField T hT.le c),
      primitiveTimeLp_ae T hT.le h, constantField_ae T hT.le c] with t ha hp hconst
    simpa only [Pi.add_apply, hp, hconst] using ha
  · filter_upwards [realPrimitive_hasDerivAt_ae T h] with t ht
    exact ht.add_const c

end EulerTimeWeakDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual momentum regularity of the transverse variational inverse

The admissible tests are constructed by differentiating `Q(t) Jv(t)` with the
proved time-H¹ product rule. The weak equation then forces `Q* η_t` to have an
absolutely continuous representative. No momentum equation or second derivative
of the solved displacement is included in the assumptions.
-/

noncomputable section

namespace EulerTransverseMomentumRegularity

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerVolterraConvolution
  EulerTransverseVariationalInverse EulerTransverseGramInverse
  EulerTimeWeakDerivative EulerTimeH1OperatorProduct

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))

/-- The literal transverse momentum as an actual L² field. -/
def momentum (u : TimeLp T E) : TimeLp T U := (timeMultiplier T hT Q).adjoint u

/-- The forcing for the momentum derivative, before using the frame ODE. -/
def momentumForcing (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (u f : TimeLp T E) : TimeLp T U :=
  (timeMultiplier T hT Q₁).adjoint u -
    (timeMultiplier T hT Q).adjoint
      (timeMultiplier T hT H (primitiveTimeLp T hT u)) +
    (timeMultiplier T hT Q).adjoint f

/-- The momentum field is pointwise `Q(t)* u(t)` almost everywhere. -/
theorem momentum_ae (u : TimeLp T E) :
    (momentum T hT Q u : ℝ → U) =ᵐ[timeMeasure T]
      fun t => (extendPath T hT Q t).adjoint (u t) := by
  unfold momentum
  rw [timeMultiplier_adjoint]
  exact timeMultiplier_ae T hT (adjointPath T Q) u

/-- The momentum forcing has its literal pointwise expression. -/
theorem momentumForcing_ae (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (u f : TimeLp T E) :
    (momentumForcing T hT Q Q₁ H u f : ℝ → U) =ᵐ[timeMeasure T]
      fun t => (extendPath T hT Q₁ t).adjoint (u t) -
        (extendPath T hT Q t).adjoint
          (extendPath T hT H t (realPrimitive T u t)) +
        (extendPath T hT Q t).adjoint (f t) := by
  change (momentum T hT Q₁ u -
      momentum T hT Q (timeMultiplier T hT H (primitiveTimeLp T hT u)) +
      momentum T hT Q f : TimeLp T U) =ᵐ[timeMeasure T] _
  filter_upwards [Lp.coeFn_add
      (momentum T hT Q₁ u -
        momentum T hT Q (timeMultiplier T hT H (primitiveTimeLp T hT u)))
      (momentum T hT Q f),
    Lp.coeFn_sub (momentum T hT Q₁ u)
      (momentum T hT Q (timeMultiplier T hT H (primitiveTimeLp T hT u))),
    momentum_ae T hT Q₁ u,
    momentum_ae T hT Q (timeMultiplier T hT H (primitiveTimeLp T hT u)),
    momentum_ae T hT Q f,
    timeMultiplier_ae T hT H (primitiveTimeLp T hT u),
    primitiveTimeLp_ae T hT u] with t hadd hsub hq₁ hq hqf hHu hJu
  simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, hq₁, hq, hqf, hHu, hJu]

/-- Every zero-endpoint coordinate test gives a genuine admissible physical test. -/
theorem productDerivative_mem_transverse
    (hQ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (m : Icc (0 : ℝ) T → E)
    (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
    (v : TimeLp T U) (hv : initialTrace T hT v = 0) :
    productDerivative T hT Q Q₁ v ∈ transverseDerivatives T hT m := by
  constructor
  · rw [initialTrace_productDerivative T hT Q Q₁ hQ, hv, map_zero]
  · intro t
    rw [terminalPrimitive_productDerivative T hT Q Q₁ hQ]
    exact hm t _

/-- Generic momentum extraction from the actual product-test identity. This also
applies to closed spatial Hilbert constraints, such as the solenoidal mean space. -/
theorem momentum_weak_of_product_tests
    (hQ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (u f : TimeLp T E)
    (v : TimeLp T U)
    (htest : ⟪u, productDerivative T hT Q Q₁ v⟫_ℝ -
      ⟪timeMultiplier T hT H (primitiveTimeLp T hT u),
        primitiveTimeLp T hT (productDerivative T hT Q Q₁ v)⟫_ℝ =
      -⟪f, primitiveTimeLp T hT (productDerivative T hT Q Q₁ v)⟫_ℝ) :
    ⟪momentum T hT Q u, v⟫_ℝ =
      -⟪momentumForcing T hT Q Q₁ H u f, primitiveTimeLp T hT v⟫_ℝ := by
  rw [primitiveTimeLp_productDerivative T hT Q Q₁ hQ] at htest
  simp only [productDerivative, add_apply, comp_apply, inner_add_right] at htest
  simp only [momentum, momentumForcing, inner_add_left, inner_sub_left,
    adjoint_inner_left]
  linarith only [htest]

/-- The variational equation determines the weak derivative of actual momentum. -/
theorem momentum_weak
    (hQ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (m : Icc (0 : ℝ) T → E)
    (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (u : transverseDerivatives T hT m) (f : TimeLp T E)
    (hu : ∀ v : transverseDerivatives T hT m,
      ⟪(u : TimeLp T E), (v : TimeLp T E)⟫_ℝ -
        ⟪timeMultiplier T hT H (transversePrimitive T hT m u),
          transversePrimitive T hT m v⟫_ℝ =
        -⟪f, transversePrimitive T hT m v⟫_ℝ)
    (v : TimeLp T U) (hv : initialTrace T hT v = 0) :
    ⟪momentum T hT Q (u : TimeLp T E), v⟫_ℝ =
      -⟪momentumForcing T hT Q Q₁ H (u : TimeLp T E) f,
        primitiveTimeLp T hT v⟫_ℝ := by
  have htest := hu ⟨productDerivative T hT Q Q₁ v,
    productDerivative_mem_transverse T hT Q Q₁ hQ m hm v hv⟩
  change ⟪(u : TimeLp T E), productDerivative T hT Q Q₁ v⟫_ℝ -
    ⟪timeMultiplier T hT H (primitiveTimeLp T hT (u : TimeLp T E)),
      primitiveTimeLp T hT (productDerivative T hT Q Q₁ v)⟫_ℝ =
    -⟪f, primitiveTimeLp T hT (productDerivative T hT Q Q₁ v)⟫_ℝ at htest
  exact momentum_weak_of_product_tests T hT Q Q₁ hQ H
    (u : TimeLp T E) f v htest

/-- The actual solved transverse momentum has an AC representative and the
prescribed genuine a.e. derivative. This is a regularity conclusion of the solve. -/
theorem transverseSolver_momentum_ac (hTpos : 0 < T)
    (hQ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (m : Icc (0 : ℝ) T → E)
    (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (K : ℝ) (hK : 0 ≤ K)
    (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
    (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2) (f : TimeLp T E) :
    let u : TimeLp T E := transverseSolver T hT m H K hK hH hsmall f
    ∃ p : ℝ → U, AbsolutelyContinuousOnInterval p 0 T ∧
      (momentum T hT Q u : ℝ → U) =ᵐ[timeMeasure T] p ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt p (momentumForcing T hT Q Q₁ H u f t) t := by
  apply exists_ac_representative_of_weak T hTpos
  intro v hv
  exact momentum_weak T hT Q Q₁ hQ m hm H
    (transverseSolver T hT m H K hK hH hsmall f) f
    (transverseSolver_weak T hT m H K hK hH hsmall f) v hv

end EulerTransverseMomentumRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine time-H¹ transverse coordinates

The coordinates are obtained by applying the constructed frame left inverse to
the physical displacement. Their time derivative is an actual Bochner L² field,
and differentiating the reconstructed displacement gives the exact kinetic
coordinate identity used in the strong transverse equation.
-/

noncomputable section

namespace EulerTransverseCoordinateRegularity

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerVolterraConvolution
  EulerTimeH1OperatorProduct EulerTransverseVariationalInverse
  EulerTransverseGramInverse EulerTransverseGramPath

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c)
  (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)

/-- Canonical coordinates obtained from the actual inverse Gram coefficient. -/
def coordinatePrimitive (u : TimeLp T E) : ℝ → U :=
  productPrimitive T hT (frameLeftInversePath T Q c hc hQ) u

/-- The actual L² derivative of the canonical coordinates. -/
def coordinateDerivative (u : TimeLp T E) : TimeLp T U :=
  productDerivative T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ) u

variable (hd : ∀ t : Icc (0 : ℝ) T,
  HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)

include hd in
/-- The canonical coordinates are genuinely absolutely continuous. -/
theorem coordinatePrimitive_absolutelyContinuous (u : TimeLp T E) :
    AbsolutelyContinuousOnInterval (coordinatePrimitive T hT Q c hc hQ u) 0 T :=
  productPrimitive_absolutelyContinuous T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
    (frameLeftInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd) u

include hd in
/-- The explicitly constructed L² field is the actual a.e. coordinate derivative. -/
theorem coordinatePrimitive_hasDerivAt_ae (u : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (coordinatePrimitive T hT Q c hc hQ u)
        (coordinateDerivative T hT Q Q₁ c hc hQ u t) t :=
  productPrimitive_hasDerivAt_ae T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
    (frameLeftInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd) u

include hd in
/-- Integrating the coordinate derivative recovers the canonical coordinates. -/
theorem terminalPrimitive_coordinateDerivative (u : TimeLp T E) (t : Icc (0 : ℝ) T) :
    terminalPrimitive T hT (coordinateDerivative T hT Q Q₁ c hc hQ u) t =
      coordinatePrimitive T hT Q c hc hQ u t := by
  exact (productPrimitive_eq_realPrimitive T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
    (frameLeftInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd) u t t.property).symm

/-- The initial coordinate trace vanishes for every admissible displacement. -/
theorem coordinatePrimitive_initial (m : Icc (0 : ℝ) T → E)
    (u : transverseDerivatives T hT m) :
    coordinatePrimitive T hT Q c hc hQ (u : TimeLp T E) 0 = 0 := by
  have hu : realPrimitive T (u : TimeLp T E) 0 = 0 := u.property.1
  simp only [coordinatePrimitive, productPrimitive, hu, map_zero]

/-- The terminal coordinate trace vanishes identically. -/
theorem coordinatePrimitive_terminal (u : TimeLp T E) :
    coordinatePrimitive T hT Q c hc hQ u T = 0 :=
  productPrimitive_terminal T hT (frameLeftInversePath T Q c hc hQ) u

/-- Reconstruction only requires the prescribed physical displacement to lie
in the actual range of the frame. This general statement also applies to
infinite-dimensional spatial constraint spaces. -/
theorem coordinatePrimitive_reconstruct_of_range (u : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t)
    (t : Icc (0 : ℝ) T) :
    Q t (coordinatePrimitive T hT Q c hc hQ u t) = realPrimitive T u t := by
  obtain ⟨x, hx⟩ := huRange t
  simp only [coordinatePrimitive, productPrimitive, extendPath, projIcc_of_mem hT t.property]
  rw [← hx]
  change Q t (frameLeftInverse (Q t) c hc (hQ t) (Q t x)) = Q t x
  rw [frameLeftInverse_apply]

include hd in
/-- The kinetic identity follows from injectivity of the genuine time primitive. -/
theorem coordinateDerivative_reconstruct_of_range (u : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t) :
    productDerivative T hT Q Q₁ (coordinateDerivative T hT Q Q₁ c hc hQ u) = u := by
  apply terminalPrimitive_injective T hT
  apply ContinuousMap.ext
  intro t
  rw [terminalPrimitive_productDerivative T hT Q Q₁ hd,
    terminalPrimitive_coordinateDerivative T hT Q Q₁ c hc hQ hd]
  exact coordinatePrimitive_reconstruct_of_range T hT Q c hc hQ u huRange t

include hd in
/-- The L² primitive of the coordinate derivative has the actual coordinate
path as its representative. -/
theorem coordinatePrimitive_ae (u : TimeLp T E) :
    (primitiveTimeLp T hT (coordinateDerivative T hT Q Q₁ c hc hQ u) : ℝ → U) =ᵐ[timeMeasure T]
      coordinatePrimitive T hT Q c hc hQ u := by
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hmem,
    primitiveTimeLp_ae T hT (coordinateDerivative T hT Q Q₁ c hc hQ u)] with t ht hp
  exact hp.trans (terminalPrimitive_coordinateDerivative T hT Q Q₁ c hc hQ hd u ⟨t, ht⟩)

include hd in
/-- The physical derivative has the literal expression `Q_t ξ + Q ξ_t` a.e. -/
theorem coordinateDerivative_reconstruct_ae_of_range (u : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t) :
    ∀ᵐ t ∂timeMeasure T,
      u t = extendPath T hT Q₁ t (coordinatePrimitive T hT Q c hc hQ u t) +
        extendPath T hT Q t (coordinateDerivative T hT Q Q₁ c hc hQ u t) := by
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  have hid := coordinateDerivative_reconstruct_of_range T hT Q Q₁ c hc hQ hd u huRange
  have hprod := productDerivative_ae T hT Q Q₁ (coordinateDerivative T hT Q Q₁ c hc hQ u)
  rw [hid] at hprod
  filter_upwards [hmem, hprod] with t ht hprod
  rw [hprod]
  congr 2
  exact terminalPrimitive_coordinateDerivative T hT Q Q₁ c hc hQ hd u ⟨t, ht⟩

omit [CompleteSpace U] [CompleteSpace E] in
/-- A transverse constraint puts the physical displacement in the frame's range. -/
theorem transverse_range (m : Icc (0 : ℝ) T → E)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (u : transverseDerivatives T hT m) (t : Icc (0 : ℝ) T) :
    ∃ x : U, Q t x = realPrimitive T (u : TimeLp T E) t :=
  hRange t _ (u.property.2 t)

/-- Canonical coordinates reconstruct every admissible transverse displacement. -/
theorem coordinatePrimitive_reconstruct (m : Icc (0 : ℝ) T → E)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (u : transverseDerivatives T hT m) (t : Icc (0 : ℝ) T) :
    Q t (coordinatePrimitive T hT Q c hc hQ (u : TimeLp T E) t) =
      realPrimitive T (u : TimeLp T E) t :=
  coordinatePrimitive_reconstruct_of_range T hT Q c hc hQ (u : TimeLp T E)
    (transverse_range T hT Q m hRange u) t

include hd in
/-- The transverse derivative is the derivative of its reconstructed coordinates. -/
theorem coordinateDerivative_reconstruct (m : Icc (0 : ℝ) T → E)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (u : transverseDerivatives T hT m) :
    productDerivative T hT Q Q₁
      (coordinateDerivative T hT Q Q₁ c hc hQ (u : TimeLp T E)) =
      (u : TimeLp T E) :=
  coordinateDerivative_reconstruct_of_range T hT Q Q₁ c hc hQ hd (u : TimeLp T E)
    (transverse_range T hT Q m hRange u)

include hd in
/-- The transverse physical derivative has its actual coordinate expression a.e. -/
theorem coordinateDerivative_reconstruct_ae (m : Icc (0 : ℝ) T → E)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (u : transverseDerivatives T hT m) :
    ∀ᵐ t ∂timeMeasure T,
      (u : TimeLp T E) t =
        extendPath T hT Q₁ t (coordinatePrimitive T hT Q c hc hQ (u : TimeLp T E) t) +
        extendPath T hT Q t (coordinateDerivative T hT Q Q₁ c hc hQ (u : TimeLp T E) t) :=
  coordinateDerivative_reconstruct_ae_of_range T hT Q Q₁ c hc hQ hd (u : TimeLp T E)
    (transverse_range T hT Q m hRange u)

end EulerTransverseCoordinateRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Coefficient identities in the strong transverse equation

The only cancellation used here is the source frame equation `Q_tt = -H Q`.
The time derivatives of the Gram and mixed coefficients are genuine derivatives
of the prescribed coefficient paths.
-/

noncomputable section

namespace EulerTransverseStrongAlgebra

open Set ContinuousLinearMap EulerVolterraConvolution
  EulerTransverseGramInverse EulerTransverseGramPath

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (Q Q₁ Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E))

/-- The mixed coefficient `Q* Q_t` in the transverse momentum. -/
def mixedPath : C(Icc (0 : ℝ) T, U →L[ℝ] U) :=
  ⟨fun t => (Q t).adjoint.comp (Q₁ t),
    ((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous).clm_comp Q₁.continuous⟩

/-- The actual product-rule derivative `Q_t* Q_t + Q* Q_tt`. -/
def mixedDerivativePath : C(Icc (0 : ℝ) T, U →L[ℝ] U) :=
  ⟨fun t => (Q₁ t).adjoint.comp (Q₁ t) + (Q t).adjoint.comp (Q₂ t),
    (((realAdjoint (U := U) (E := E)).continuous.comp Q₁.continuous).clm_comp
      Q₁.continuous).add
      (((realAdjoint (U := U) (E := E)).continuous.comp Q.continuous).clm_comp
        Q₂.continuous)⟩

variable (hT : 0 ≤ T)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)

include hd in
/-- The actual Gram derivative on the time interval. -/
theorem gramPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (gramPath T Q))
      (gramDerivativePath T Q Q₁ t) (Icc (0 : ℝ) T) t := by
  have h := hasDerivWithinAt_gram (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t (hd t)
  convert h using 1
  · rfl
  · simp only [extendPath, projIcc_of_mem hT t.property]
    rfl

include hd hd₁ in
/-- The actual mixed-coefficient derivative on the time interval. -/
theorem mixedPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (mixedPath T Q Q₁))
      (mixedDerivativePath T Q Q₁ Q₂ t) (Icc (0 : ℝ) T) t := by
  have h := (hasDerivWithinAt_adjoint (extendPath T hT Q) (Q₁ t)
    (Icc (0 : ℝ) T) t (hd t)).clm_comp (hd₁ t)
  convert h using 1
  · rfl
  · simp only [extendPath, projIcc_of_mem hT t.property]
    rfl

/-- The genuine Gram inverse recovers the coordinate velocity from momentum. -/
theorem inverse_momentum_identity (Q Q₁ : U →L[ℝ] E)
    (c : ℝ) (hc : 0 < c) (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2)
    (ξ v : U) (u : E) (hu : u = Q₁ ξ + Q v) :
    gramInverse Q c hc hQ (Q.adjoint u - Q.adjoint (Q₁ ξ)) = v := by
  rw [hu, map_add, add_sub_cancel_left]
  exact inverse_gram_apply Q c hc hQ v

/-- The frame equation cancels the potential term and gives exactly the
projected coordinate equation (10). -/
theorem projected_equation_of_momentum_balance
    (Q Q₁ Q₂ : U →L[ℝ] E) (H : E →L[ℝ] E)
    (ξ v a : U) (u f : E)
    (hu : u = Q₁ ξ + Q v)
    (hframe : Q₂ = -(H.comp Q))
    (hbalance : Q₁.adjoint u - Q.adjoint (H (Q ξ)) + Q.adjoint f =
      (Q₁.adjoint.comp Q + Q.adjoint.comp Q₁) v + gram Q a +
      (Q₁.adjoint.comp Q₁ + Q.adjoint.comp Q₂) ξ + Q.adjoint (Q₁ v)) :
    gram Q a = Q.adjoint (f - (2 : ℝ) • Q₁ v) := by
  simp only [hu, hframe, comp_apply, add_apply, neg_apply, map_add, map_neg] at hbalance
  simp only [map_sub, map_smul]
  linear_combination (norm := module) -hbalance

end EulerTransverseStrongAlgebra
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Operator products of genuine H¹ fields with arbitrary terminal trace

Unlike a terminal primitive, a momentum field need not vanish at the final time.
This file constructs the derivative of a C¹ coefficient times any actual AC
representative with Bochner L² value and derivative classes.
-/

noncomputable section

namespace EulerTimeH1FieldProduct

open MeasureTheory Set Filter EulerTimeLp EulerTerminalTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (T : ℝ) (hT : 0 ≤ T)
  (A A' : C(Icc (0 : ℝ) T, E →L[ℝ] F))

/-- The product derivative is constructed in the actual L² space. -/
def fieldProductDerivative (p q : TimeLp T E) : TimeLp T F :=
  timeMultiplier T hT A' p + timeMultiplier T hT A q

/-- The constructed derivative is the pointwise Leibniz expression a.e. -/
theorem fieldProductDerivative_ae (p q : TimeLp T E) :
    (fieldProductDerivative T hT A A' p q : ℝ → F) =ᵐ[timeMeasure T]
      fun t => extendPath T hT A' t (p t) + extendPath T hT A t (q t) := by
  filter_upwards [Lp.coeFn_add (timeMultiplier T hT A' p) (timeMultiplier T hT A q),
    timeMultiplier_ae T hT A' p, timeMultiplier_ae T hT A q] with t hadd hp hq
  simp only [Pi.add_apply] at hadd
  change (timeMultiplier T hT A' p + timeMultiplier T hT A q) t = _
  rw [hadd, hp, hq]

/-- The actual Bochner product has the given continuous product representative. -/
theorem fieldProduct_ae (p : TimeLp T E) (η : ℝ → E)
    (hp : (p : ℝ → E) =ᵐ[timeMeasure T] η) :
    (timeMultiplier T hT A p : ℝ → F) =ᵐ[timeMeasure T]
      fun t => extendPath T hT A t (η t) := by
  filter_upwards [timeMultiplier_ae T hT A p, hp] with t hmul hp'
  exact hmul.trans (congrArg (fun z : E => extendPath T hT A t z) hp')

variable (hA : ∀ t : Icc (0 : ℝ) T,
  HasDerivWithinAt (extendPath T hT A) (A' t) (Icc (0 : ℝ) T) t)

include hA in
/-- Within-interval coefficient derivatives give genuine derivatives almost
everywhere; endpoints have zero time measure. -/
theorem operatorPath_hasDerivAt_ae :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (extendPath T hT A) (extendPath T hT A' t) t := by
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem] with t ht
  have hAt := (hA ⟨t, ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  simpa only [extendPath, projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩] using hAt

include hA in
/-- C¹ operator application preserves actual absolute continuity. -/
theorem fieldProduct_absolutelyContinuous (η : ℝ → E)
    (hη : AbsolutelyContinuousOnInterval η 0 T) :
    AbsolutelyContinuousOnInterval (fun t => extendPath T hT A t (η t)) 0 T :=
  clm_apply_absolutelyContinuous (operatorPath_absolutelyContinuous T hT A A' hA) hη

include hA in
/-- The L² product derivative is the derivative of the actual product representative.
No vanishing terminal trace is assumed. -/
theorem fieldProduct_hasDerivAt_ae (p q : TimeLp T E) (η : ℝ → E)
    (hp : (p : ℝ → E) =ᵐ[timeMeasure T] η)
    (hηder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (q t) t) :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (fun r => extendPath T hT A r (η r))
        (fieldProductDerivative T hT A A' p q t) t := by
  filter_upwards [operatorPath_hasDerivAt_ae T hT A A' hA, hp, hηder,
    fieldProductDerivative_ae T hT A A' p q] with t hAt hp' hη' hprod
  rw [hprod, hp']
  exact hAt.clm_apply hη'

include hA in
/-- A complete H¹ product conclusion, with actual value and derivative classes. -/
theorem fieldProduct_h1 (p q : TimeLp T E) (η : ℝ → E)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hp : (p : ℝ → E) =ᵐ[timeMeasure T] η)
    (hηder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (q t) t) :
    AbsolutelyContinuousOnInterval (fun t => extendPath T hT A t (η t)) 0 T ∧
      (timeMultiplier T hT A p : ℝ → F) =ᵐ[timeMeasure T]
        (fun t => extendPath T hT A t (η t)) ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt (fun r => extendPath T hT A r (η r))
          (fieldProductDerivative T hT A A' p q t) t :=
  ⟨fieldProduct_absolutelyContinuous T hT A A' hA η hη,
    fieldProduct_ae T hT A p η hp,
    fieldProduct_hasDerivAt_ae T hT A A' hA p q η hp hηder⟩

/-- The constructed derivative has the expected operator-norm bound. -/
theorem fieldProductDerivative_norm_le (p q : TimeLp T E) :
    ‖fieldProductDerivative T hT A A' p q‖ ≤ ‖A'‖*‖p‖+‖A‖*‖q‖ :=
  (norm_add_le _ _).trans (add_le_add (timeApply_bound T hT A' p) (timeApply_bound T hT A q))

end EulerTimeH1FieldProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Strong transverse evolution from the actual variational solve

The weak momentum identity supplies an actual absolutely continuous momentum.
The constructed Gram inverse then upgrades the coordinate derivative to H¹.
Differentiating the momentum identity and using `Q_tt = -H Q` gives the literal
projected equation (10), with no assumed acceleration or differential inverse.
-/

noncomputable section

namespace EulerTransverseStrongEquation

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerVolterraConvolution
  EulerTimeH1OperatorProduct EulerTimeH1FieldProduct EulerTimeWeakDerivative
  EulerTransverseVariationalInverse EulerTransverseGramInverse EulerTransverseGramPath
  EulerTransverseCoordinateRegularity EulerTransverseMomentumRegularity
  EulerTransverseStrongAlgebra

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c)
  (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)

/-- The actual candidate second derivative, constructed from L² fields and
bounded coefficient multipliers. Its derivative property is proved below. -/
def coordinateSecondDerivative (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (u f : TimeLp T E) : TimeLp T U :=
  let v := coordinateDerivative T hT Q Q₁ c hc hQ u
  let ξ := primitiveTimeLp T hT v
  fieldProductDerivative T hT (gramInversePath T Q c hc hQ)
    (gramInverseDerivativePath T Q Q₁ c hc hQ)
    (momentum T hT Q u - timeMultiplier T hT (mixedPath T Q Q₁) ξ)
    (momentumForcing T hT Q Q₁ H u f -
      fieldProductDerivative T hT (mixedPath T Q Q₁) (mixedDerivativePath T Q Q₁ Q₂) ξ v)

/-- The coordinate velocity recovered from an actual momentum representative. -/
def velocityRepresentative (u : TimeLp T E) (p : ℝ → U) : ℝ → U :=
  fun t => extendPath T hT (gramInversePath T Q c hc hQ) t
    (p t - extendPath T hT (mixedPath T Q Q₁) t
      (coordinatePrimitive T hT Q c hc hQ u t))

variable (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)

include hd in
/-- The inverse momentum formula recovers the existing coordinate derivative
as an equality of genuine Bochner fields. -/
theorem coordinateDerivative_eq_inverse_momentum (u : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t) :
    coordinateDerivative T hT Q Q₁ c hc hQ u =
      timeMultiplier T hT (gramInversePath T Q c hc hQ)
        (momentum T hT Q u - timeMultiplier T hT (mixedPath T Q Q₁)
          (primitiveTimeLp T hT (coordinateDerivative T hT Q Q₁ c hc hQ u))) := by
  let v := coordinateDerivative T hT Q Q₁ c hc hQ u
  let ξ := primitiveTimeLp T hT v
  let r := momentum T hT Q u - timeMultiplier T hT (mixedPath T Q Q₁) ξ
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT (gramInversePath T Q c hc hQ) r,
    Lp.coeFn_sub (momentum T hT Q u) (timeMultiplier T hT (mixedPath T Q Q₁) ξ),
    momentum_ae T hT Q u,
    timeMultiplier_ae T hT (mixedPath T Q Q₁) ξ,
    coordinatePrimitive_ae T hT Q Q₁ c hc hQ hd u,
    coordinateDerivative_reconstruct_ae_of_range T hT Q Q₁ c hc hQ hd u huRange]
    with t hB hr hp hC hξ hu
  change v t = (timeMultiplier T hT (gramInversePath T Q c hc hQ) r) t
  change r t = (momentum T hT Q u) t - (timeMultiplier T hT (mixedPath T Q Q₁) ξ) t at hr
  change ξ t = coordinatePrimitive T hT Q c hc hQ u t at hξ
  rw [hB, hr, hp, hC, hξ]
  exact (inverse_momentum_identity (Q (projIcc 0 T hT t)) (Q₁ (projIcc 0 T hT t))
    c hc (hQ (projIcc 0 T hT t)) (coordinatePrimitive T hT Q c hc hQ u t) (v t) (u t) hu).symm

/-- The momentum reconstruction is a pointwise identity at every real time;
clamping preserves the actual Gram inverse identities. -/
theorem velocityRepresentative_momentum (u : TimeLp T E) (p : ℝ → U) (t : ℝ) :
    extendPath T hT (gramPath T Q) t (velocityRepresentative T hT Q Q₁ c hc hQ u p t) +
      extendPath T hT (mixedPath T Q Q₁) t (coordinatePrimitive T hT Q c hc hQ u t) = p t := by
  change gram (Q (projIcc 0 T hT t))
    (gramInverse (Q (projIcc 0 T hT t)) c hc (hQ (projIcc 0 T hT t))
      (p t - extendPath T hT (mixedPath T Q Q₁) t
        (coordinatePrimitive T hT Q c hc hQ u t))) + _ = _
  rw [gram_inverse_apply, sub_add_cancel]

include hd hd₁ in
/-- Actual H¹ regularity of the coordinate velocity follows from actual H¹
momentum and the coefficient bounds. -/
theorem velocityRepresentative_h1
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (u f : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t)
    (p : ℝ → U) (hpAC : AbsolutelyContinuousOnInterval p 0 T)
    (hp : (momentum T hT Q u : ℝ → U) =ᵐ[timeMeasure T] p)
    (hpder : ∀ᵐ t ∂timeMeasure T, HasDerivAt p (momentumForcing T hT Q Q₁ H u f t) t) :
    AbsolutelyContinuousOnInterval (velocityRepresentative T hT Q Q₁ c hc hQ u p) 0 T ∧
      (coordinateDerivative T hT Q Q₁ c hc hQ u : ℝ → U) =ᵐ[timeMeasure T]
        velocityRepresentative T hT Q Q₁ c hc hQ u p ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt (velocityRepresentative T hT Q Q₁ c hc hQ u p)
          (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) t := by
  let v := coordinateDerivative T hT Q Q₁ c hc hQ u
  let ξ := primitiveTimeLp T hT v
  let C := mixedPath T Q Q₁
  let C₁ := mixedDerivativePath T Q Q₁ Q₂
  let B := gramInversePath T Q c hc hQ
  let B₁ := gramInverseDerivativePath T Q Q₁ c hc hQ
  have hC := fieldProduct_h1 T hT C C₁
    (mixedPath_hasDerivWithinAt T Q Q₁ Q₂ hT hd hd₁) ξ v
    (coordinatePrimitive T hT Q c hc hQ u)
    (coordinatePrimitive_absolutelyContinuous T hT Q Q₁ c hc hQ hd u)
    (coordinatePrimitive_ae T hT Q Q₁ c hc hQ hd u)
    (coordinatePrimitive_hasDerivAt_ae T hT Q Q₁ c hc hQ hd u)
  let r := momentum T hT Q u - timeMultiplier T hT C ξ
  let r₁ := momentumForcing T hT Q Q₁ H u f - fieldProductDerivative T hT C C₁ ξ v
  let rPath := fun t => p t - extendPath T hT C t (coordinatePrimitive T hT Q c hc hQ u t)
  have hr : (r : ℝ → U) =ᵐ[timeMeasure T] rPath := by
    filter_upwards [Lp.coeFn_sub (momentum T hT Q u) (timeMultiplier T hT C ξ), hp, hC.2.1]
      with t hsub hpt hCt
    exact hsub.trans (congrArg₂ (fun a b : U => a - b) hpt hCt)
  have hrder : ∀ᵐ t ∂timeMeasure T, HasDerivAt rPath (r₁ t) t := by
    filter_upwards [hpder, hC.2.2,
      Lp.coeFn_sub (momentumForcing T hT Q Q₁ H u f) (fieldProductDerivative T hT C C₁ ξ v)]
      with t hpt hCt hsub
    rw [hsub]
    exact hpt.sub hCt
  have hB := fieldProduct_h1 T hT B B₁
    (gramInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd) r r₁ rPath
    (hpAC.sub hC.1) hr hrder
  refine ⟨hB.1, ?_, hB.2.2⟩
  have heq := coordinateDerivative_eq_inverse_momentum T hT Q Q₁ c hc hQ hd u huRange
  rw [heq]
  exact hB.2.1

include hd hd₁ in
/-- Differentiating the actual momentum identity gives exactly the projected
strong equation; the sole potential cancellation is the prescribed frame ODE. -/
theorem velocityRepresentative_projected_equation
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (u f : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))
    (p : ℝ → U) (hpAC : AbsolutelyContinuousOnInterval p 0 T)
    (hp : (momentum T hT Q u : ℝ → U) =ᵐ[timeMeasure T] p)
    (hpder : ∀ᵐ t ∂timeMeasure T, HasDerivAt p (momentumForcing T hT Q Q₁ H u f t) t) :
    ∀ᵐ t ∂timeMeasure T,
      gram (extendPath T hT Q t) (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) =
        (extendPath T hT Q t).adjoint
          (f t - (2 : ℝ) • extendPath T hT Q₁ t
            (coordinateDerivative T hT Q Q₁ c hc hQ u t)) := by
  have hV := velocityRepresentative_h1 T hT Q Q₁ Q₂ c hc hQ hd hd₁ H u f huRange p hpAC hp hpder
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  have hG := operatorPath_hasDerivAt_ae T hT (gramPath T Q) (gramDerivativePath T Q Q₁)
    (gramPath_hasDerivWithinAt T Q Q₁ hT hd)
  have hC := operatorPath_hasDerivAt_ae T hT (mixedPath T Q Q₁) (mixedDerivativePath T Q Q₁ Q₂)
    (mixedPath_hasDerivWithinAt T Q Q₁ Q₂ hT hd hd₁)
  filter_upwards [hmem, hG, hC, hV.2.1, hV.2.2,
    coordinatePrimitive_hasDerivAt_ae T hT Q Q₁ c hc hQ hd u,
    hpder, momentumForcing_ae T hT Q Q₁ H u f,
    coordinateDerivative_reconstruct_ae_of_range T hT Q Q₁ c hc hQ hd u huRange]
    with t ht hGt hCt hvt hvdt hξt hpt hft hut
  have hbalanceDer := (hGt.clm_apply hvdt).add (hCt.clm_apply hξt)
  have hbalance := hpt.unique (hbalanceDer.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s =>
      (velocityRepresentative_momentum T hT Q Q₁ c hc hQ u p s).symm))
  rw [hft, ← hvt] at hbalance
  have hη := coordinatePrimitive_reconstruct_of_range T hT Q c hc hQ u huRange ⟨t, ht⟩
  rw [← hη] at hbalance
  simp only [extendPath, projIcc_of_mem hT ht] at hbalance hut ⊢
  exact projected_equation_of_momentum_balance (Q ⟨t, ht⟩) (Q₁ ⟨t, ht⟩) (Q₂ ⟨t, ht⟩)
    (H ⟨t, ht⟩) (coordinatePrimitive T hT Q c hc hQ u t)
    (coordinateDerivative T hT Q Q₁ c hc hQ u t)
    (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) (u t) (f t)
    hut (hframe ⟨t, ht⟩) (by
      change _ =
        ((Q₁ ⟨t, ht⟩).adjoint.comp (Q ⟨t, ht⟩) +
          (Q ⟨t, ht⟩).adjoint.comp (Q₁ ⟨t, ht⟩))
          (coordinateDerivative T hT Q Q₁ c hc hQ u t) +
        gram (Q ⟨t, ht⟩) (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) +
        (((Q₁ ⟨t, ht⟩).adjoint.comp (Q₁ ⟨t, ht⟩) +
          (Q ⟨t, ht⟩).adjoint.comp (Q₂ ⟨t, ht⟩))
          (coordinatePrimitive T hT Q c hc hQ u t) +
        (Q ⟨t, ht⟩).adjoint ((Q₁ ⟨t, ht⟩)
          (coordinateDerivative T hT Q Q₁ c hc hQ u t))) at hbalance
      simpa only [add_assoc] using hbalance)

include hd hd₁ in
/-- A general moving-frame weak solution has genuine H² coordinates and the
literal strong projected evolution. The hypotheses concern only the original
weak equation and the prescribed coefficient frame. -/
theorem exists_strong_of_weak_momentum (hTpos : 0 < T)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (u f : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))
    (hweak : ∀ v : TimeLp T U, initialTrace T hT v = 0 →
      ⟪momentum T hT Q u, v⟫_ℝ =
        -⟪momentumForcing T hT Q Q₁ H u f, primitiveTimeLp T hT v⟫_ℝ) :
    ∃ v : ℝ → U,
      AbsolutelyContinuousOnInterval (coordinatePrimitive T hT Q c hc hQ u) 0 T ∧
      AbsolutelyContinuousOnInterval v 0 T ∧
      (coordinateDerivative T hT Q Q₁ c hc hQ u : ℝ → U) =ᵐ[timeMeasure T] v ∧
      (∀ᵐ t ∂timeMeasure T, HasDerivAt (coordinatePrimitive T hT Q c hc hQ u) (v t) t) ∧
      (∀ᵐ t ∂timeMeasure T,
        HasDerivAt v (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) t) ∧
      ∀ᵐ t ∂timeMeasure T,
        gram (extendPath T hT Q t) (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) =
          (extendPath T hT Q t).adjoint (f t - (2 : ℝ) • extendPath T hT Q₁ t (v t)) := by
  obtain ⟨p, hpAC, hp, hpder⟩ := exists_ac_representative_of_weak T hTpos
    (momentum T hT Q u) (momentumForcing T hT Q Q₁ H u f) hweak
  have hV := velocityRepresentative_h1 T hT Q Q₁ Q₂ c hc hQ hd hd₁ H u f huRange p hpAC hp hpder
  refine ⟨velocityRepresentative T hT Q Q₁ c hc hQ u p,
    coordinatePrimitive_absolutelyContinuous T hT Q Q₁ c hc hQ hd u,
    hV.1, hV.2.1, ?_, hV.2.2, ?_⟩
  · filter_upwards [coordinatePrimitive_hasDerivAt_ae T hT Q Q₁ c hc hQ hd u,
      hV.2.1] with t hdt hvt
    rw [← hvt]
    exact hdt
  · filter_upwards [velocityRepresentative_projected_equation T hT Q Q₁ Q₂ c hc hQ hd hd₁
      H u f huRange hframe p hpAC hp hpder, hV.2.1] with t he ht
    rw [← ht]
    exact he

include hd hd₁ in
/-- The actual coercively constructed transverse solver satisfies the strong
projected equation (10), with genuine first and second time derivatives. -/
theorem transverseSolver_strong (hTpos : 0 < T)
    (m : Icc (0 : ℝ) T → E)
    (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (K : ℝ) (hK : 0 ≤ K)
    (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
    (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t))) (f : TimeLp T E) :
    let u : TimeLp T E := transverseSolver T hT m H K hK hH hsmall f
    ∃ v : ℝ → U,
      AbsolutelyContinuousOnInterval (coordinatePrimitive T hT Q c hc hQ u) 0 T ∧
      AbsolutelyContinuousOnInterval v 0 T ∧
      (coordinateDerivative T hT Q Q₁ c hc hQ u : ℝ → U) =ᵐ[timeMeasure T] v ∧
      (∀ᵐ t ∂timeMeasure T, HasDerivAt (coordinatePrimitive T hT Q c hc hQ u) (v t) t) ∧
      (∀ᵐ t ∂timeMeasure T,
        HasDerivAt v (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) t) ∧
      ∀ᵐ t ∂timeMeasure T,
        gram (extendPath T hT Q t) (coordinateSecondDerivative T hT Q Q₁ Q₂ c hc hQ H u f t) =
          (extendPath T hT Q t).adjoint (f t - (2 : ℝ) • extendPath T hT Q₁ t (v t)) := by
  apply exists_strong_of_weak_momentum T hT Q Q₁ Q₂ c hc hQ hd hd₁ hTpos H
  · exact transverse_range T hT Q m hRange (transverseSolver T hT m H K hK hH hsmall f)
  · exact hframe
  · intro v hv
    exact momentum_weak T hT Q Q₁ hd m hm H (transverseSolver T hT m H K hK hH hsmall f) f
      (transverseSolver_weak T hT m H K hK hH hsmall f) v hv

end EulerTransverseStrongEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The source frame `Q = F R⊥`

These coefficient lemmas discharge the moving-plane range and lower-frame
hypotheses using the prescribed invertible deformation and orthonormal reference
plane. No inverse solution or acceleration is supplied as input.
-/

noncomputable section

namespace EulerTransverseSourceFrame

open Set InnerProductSpace ContinuousLinearMap MeasureTheory
  EulerTimeLp EulerTerminalTimePrimitive EulerVolterraConvolution
  EulerTransverseFrameCoordinates EulerTransverseVariationalInverse
  EulerTransverseCoordinateRegularity EulerTransverseStrongEquation
  EulerTransverseGramInverse

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (m₀ : E) (R : U ≃ₗᵢ[ℝ] referencePlane m₀)

/-- The fixed orthonormal reference-plane embedding. -/
def referenceEmbedding : U →L[ℝ] E :=
  (referencePlane m₀).subtypeL.comp R.toContinuousLinearEquiv.toContinuousLinearMap

/-- Applying the source deformation to the fixed orthonormal reference plane. -/
def framePath (T : ℝ) (F : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    C(Icc (0 : ℝ) T, U →L[ℝ] E) :=
  ⟨fun t => (F t).comp (referenceEmbedding m₀ R), F.continuous.clm_comp continuous_const⟩

omit [CompleteSpace U] [CompleteSpace E] in
/-- The frame is literally the source expression `F R⊥`. -/
theorem framePath_apply (T : ℝ) (F : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (t : Icc (0 : ℝ) T) (x : U) :
    framePath m₀ R T F t x = F t (R x : E) := rfl

omit [CompleteSpace U] in
/-- The source frame maps into the moving tangent plane. -/
theorem framePath_tangent (T : ℝ) (F : Icc (0 : ℝ) T → E ≃L[ℝ] E)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hA : ∀ t, A t = (F t).toContinuousLinearMap)
    (t : Icc (0 : ℝ) T) (x : U) :
    ⟪movingNormal (F t) m₀, framePath m₀ R T A t x⟫_ℝ = 0 := by
  apply (tangent_iff (F t) m₀ _).2
  rw [framePath_apply, hA]
  change (F t).symm (F t (R x : E)) ∈ referencePlane m₀
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (R x).property

omit [CompleteSpace U] in
/-- Every moving tangent vector is in the range of the actual source frame. -/
theorem framePath_range (T : ℝ) (F : Icc (0 : ℝ) T → E ≃L[ℝ] E)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hA : ∀ t, A t = (F t).toContinuousLinearMap)
    (t : Icc (0 : ℝ) T) (η : E) (hη : ⟪movingNormal (F t) m₀, η⟫_ℝ = 0) :
    ∃ x : U, framePath m₀ R T A t x = η := by
  refine ⟨frameCoordinates (F t) m₀ R η, ?_⟩
  rw [framePath_apply, hA]
  exact frame_reconstruct (F t) m₀ η R hη

omit [CompleteSpace U] [CompleteSpace E] in
/-- A bound on `F⁻¹` gives a quantitative lower frame bound, because `R⊥` is isometric. -/
theorem framePath_lower_bound (T : ℝ) (F : Icc (0 : ℝ) T → E ≃L[ℝ] E)
    (A : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hA : ∀ t, A t = (F t).toContinuousLinearMap)
    (B : ℝ) (hB : 0 < B) (hinv : ∀ t, ‖(F t).symm.toContinuousLinearMap‖ ≤ B)
    (t : Icc (0 : ℝ) T) (x : U) :
    (B⁻¹)^2 * ‖x‖^2 ≤ ‖framePath m₀ R T A t x‖^2 := by
  have hn : ‖x‖ ≤ B * ‖framePath m₀ R T A t x‖ := by
    calc
      ‖x‖ = ‖(F t).symm (framePath m₀ R T A t x)‖ := by
        rw [framePath_apply, hA]
        change ‖x‖ = ‖(F t).symm (F t (R x : E))‖
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact (R.norm_map x).symm
      _ ≤ ‖(F t).symm.toContinuousLinearMap‖ * ‖framePath m₀ R T A t x‖ :=
        (F t).symm.toContinuousLinearMap.le_opNorm _
      _ ≤ B * ‖framePath m₀ R T A t x‖ :=
        mul_le_mul_of_nonneg_right (hinv t) (norm_nonneg _)
  have hdiv : ‖x‖ / B ≤ ‖framePath m₀ R T A t x‖ :=
    (div_le_iff₀ hB).2 (by simpa only [mul_comm] using hn)
  have hs := (sq_le_sq₀ (div_nonneg (norm_nonneg x) hB.le) (norm_nonneg _)).2 hdiv
  simpa only [div_eq_mul_inv, mul_pow, mul_comm] using hs

omit [CompleteSpace U] [CompleteSpace E] in
/-- The actual within-interval derivative commutes with a fixed reference frame. -/
theorem framePath_hasDerivWithinAt (T : ℝ) (hT : 0 ≤ T)
    (A A₁ : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A₁ t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (framePath m₀ R T A))
      (framePath m₀ R T A₁ t) (Icc (0 : ℝ) T) t := by
  have h := (hd t).clm_comp (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) (referenceEmbedding m₀ R))
  convert h using 1
  · rfl
  · simp only [comp_zero, add_zero]
    rfl

omit [CompleteSpace U] [CompleteSpace E] in
/-- The source equation `F_tt = -H F` gives the precise frame equation used in (10). -/
theorem framePath_second_equation (T : ℝ)
    (A A₂ H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hframe : ∀ t, A₂ t = -((H t).comp (A t))) (t : Icc (0 : ℝ) T) :
    framePath m₀ R T A₂ t = -((H t).comp (framePath m₀ R T A t)) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [framePath_apply, hframe, neg_apply, comp_apply]

/-- For the literal source frame `F R⊥`, the actual transverse inverse has
zero-endpoint H² coordinates satisfying equation (10). All range and inverse
bounds used by the strong theorem are discharged from `F` and `R⊥` here. -/
theorem sourceFrame_strong (T : ℝ) (hT : 0 < T)
    (F : Icc (0 : ℝ) T → E ≃L[ℝ] E)
    (A A₁ A₂ H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hA : ∀ t, A t = (F t).toContinuousLinearMap)
    (B : ℝ) (hB : 0 < B) (hinv : ∀ t, ‖(F t).symm.toContinuousLinearMap‖ ≤ B)
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT.le A) (A₁ t) (Icc (0 : ℝ) T) t)
    (hd₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT.le A₁) (A₂ t) (Icc (0 : ℝ) T) t)
    (hframe : ∀ t, A₂ t = -((H t).comp (A t)))
    (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖^2)
    (hsmall : K * (T^2/2) ≤ 1/2) (f : TimeLp T E) :
    let m := fun t => movingNormal (F t) m₀
    let u : TimeLp T E := transverseSolver T hT.le m H K hK hH hsmall f
    ∃ (ξ v : ℝ → U) (a : TimeLp T U),
      AbsolutelyContinuousOnInterval ξ 0 T ∧ AbsolutelyContinuousOnInterval v 0 T ∧
      ξ 0 = 0 ∧ ξ T = 0 ∧
      (∀ t : Icc (0 : ℝ) T, F t (R (ξ t) : E) = realPrimitive T u t) ∧
      (∀ᵐ t ∂timeMeasure T, HasDerivAt ξ (v t) t) ∧
      (∀ᵐ t ∂timeMeasure T, HasDerivAt v (a t) t) ∧
      ∀ᵐ t ∂timeMeasure T,
        gram (extendPath T hT.le (framePath m₀ R T A) t) (a t) =
          (extendPath T hT.le (framePath m₀ R T A) t).adjoint
            (f t - (2 : ℝ) • extendPath T hT.le (framePath m₀ R T A₁) t (v t)) := by
  let Q := framePath m₀ R T A
  let Q₁ := framePath m₀ R T A₁
  let Q₂ := framePath m₀ R T A₂
  let m := fun t => movingNormal (F t) m₀
  let c := (B⁻¹)^2
  have hc : 0 < c := pow_pos (inv_pos.mpr hB) 2
  have hQ : ∀ t x, c * ‖x‖^2 ≤ ‖Q t x‖^2 := framePath_lower_bound m₀ R T F A hA B hB hinv
  have hQd := framePath_hasDerivWithinAt m₀ R T hT.le A A₁ hd
  have hQ₁d := framePath_hasDerivWithinAt m₀ R T hT.le A₁ A₂ hd₁
  let u := transverseSolver T hT.le m H K hK hH hsmall f
  obtain ⟨v, hξAC, hvAC, _, hξder, hvder, heq⟩ :=
    transverseSolver_strong T hT.le Q Q₁ Q₂ c hc hQ hQd hQ₁d hT m
      (framePath_tangent m₀ R T F A hA) (framePath_range m₀ R T F A hA)
      H K hK hH hsmall (framePath_second_equation m₀ R T A A₂ H hframe) f
  refine ⟨coordinatePrimitive T hT.le Q c hc hQ (u : TimeLp T E), v,
    coordinateSecondDerivative T hT.le Q Q₁ Q₂ c hc hQ H (u : TimeLp T E) f,
    hξAC, hvAC, coordinatePrimitive_initial T hT.le Q c hc hQ m u,
    coordinatePrimitive_terminal T hT.le Q c hc hQ (u : TimeLp T E), ?_, hξder, hvder, heq⟩
  intro t
  have hrec := coordinatePrimitive_reconstruct T hT.le Q c hc hQ m
    (framePath_range m₀ R T F A hA) u t
  change A t (R (coordinatePrimitive T hT.le Q c hc hQ (u : TimeLp T E) t) : E) = _ at hrec
  rw [hA t] at hrec
  exact hrec

end EulerTransverseSourceFrame
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual source coefficient paths for the transverse inverse

Evaluation of the uniformly smooth spatial coefficient path gives a genuine
smooth map from position to time paths. Restriction to the fixed orthonormal
reference plane is a linear contraction. The pointwise source derivative
bounds therefore imply exactly the time-path coefficient bounds required by
the constructed transverse inverse.
-/

noncomputable section

open scoped ContDiff BoundedContinuousFunction


namespace EulerTransverseSourceCoefficientPath

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerTransverseFrameCoordinates EulerTransverseSourceFrame
  EulerOperatorGevreyCalculus EulerGevrey

section Evaluation

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (Space →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ V) := inferInstance

/-- Actual spatial evaluation, performed uniformly along the time path. -/
def pathEvaluation (x : Space) : C(K,Space →ᵇ V) →L[ℝ] C(K,V) :=
  (BoundedContinuousFunction.evalCLM ℝ x).compLeftContinuous ℝ K

/-- Evaluation is a contraction in the genuine uniform path norm. -/
theorem pathEvaluation_norm (x : Space) : ‖pathEvaluation (K := K) (V := V) x‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  exact ((A t).norm_coe_le_norm x).trans (A.norm_coe_le_norm t)

/-- The source coefficient viewed as a time path at a spatial position. -/
def pointPath (A : SmoothCoefficientPath K V) (x : Space) : C(K,V) :=
  pathEvaluation 0 (translateCoefficientPath A.field x)

/-- The coefficient path has the literal prescribed pointwise values. -/
theorem pointPath_apply (A : SmoothCoefficientPath K V) (x : Space) (t : K) :
    pointPath A x t = A.field t x := by
  change A.field t (0+x) = A.field t x
  rw [zero_add]

/-- Genuine smooth position dependence, in the uniform time-path norm. -/
theorem pointPath_contDiff (A : SmoothCoefficientPath K V) : ContDiff ℝ ∞ (pointPath A) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K,Space →ᵇ V)) (F := C(K,V)) (pathEvaluation 0)).comp A.translation_contDiff

/-- Source pointwise derivative bounds give actual operator-norm derivatives of the time path. -/
theorem pointPath_derivative_bound (A : SmoothCoefficientPath K V)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (A.field t : Space → V) x‖ ≤ C) (x : Space) :
    ‖iteratedFDeriv ℝ n (pointPath A) x‖ ≤ C := by
  have h := (pathEvaluation (K := K) (V := V) 0).norm_iteratedFDeriv_comp_left
    (A.translation_contDiff.contDiffAt (x := x)) (n := n) ENat.LEInfty.out
  exact h.trans ((mul_le_mul_of_nonneg_right (pathEvaluation_norm (K := K) (V := V) 0)
    (norm_nonneg _)).trans (by simpa only [one_mul] using A.norm_iteratedFDeriv_translation_le n C hC hb x))

/-- Every prescribed factorial coefficient bound survives the time-path construction. -/
theorem pointPath_gevrey (A : SmoothCoefficientPath K V)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n t x, ‖iteratedFDeriv ℝ n (A.field t : Space → V) x‖ ≤ C*majorant Rc d n)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (pointPath A) x‖ ≤ C*majorant Rc d n :=
  pointPath_derivative_bound A n _ (mul_nonneg hC (majorant_nonneg Rc hRc d n)) (hb n) x

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Independent angle variables can be added by a fixed spatial projection. -/
theorem pointPath_pullback_contDiff (L : P →L[ℝ] Space) (A : SmoothCoefficientPath K V) :
    ContDiff ℝ ∞ (fun x => pointPath A (L x)) :=
  (pointPath_contDiff A).comp L.contDiff

/-- A spatial projection of norm at most one preserves the literal source derivative bounds. -/
theorem pointPath_pullback_derivative_bound (L : P →L[ℝ] Space) (hL : ‖L‖ ≤ 1)
    (A : SmoothCoefficientPath K V) (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (A.field t : Space → V) x‖ ≤ C) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => pointPath A (L y)) x‖ ≤ C := by
  change ‖iteratedFDeriv ℝ n ((pointPath A) ∘ L) x‖ ≤ C
  rw [L.iteratedFDeriv_comp_right (pointPath_contDiff A) x ENat.LEInfty.out]
  have h := (iteratedFDeriv ℝ n (pointPath A) (L x)).norm_compContinuousLinearMap_le (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans ((mul_le_mul (pointPath_derivative_bound A n C hC hb (L x))
    (pow_le_one₀ (norm_nonneg L) hL) (pow_nonneg (norm_nonneg L) n) hC).trans_eq (mul_one C))

/-- Joint spatial/angle coefficient bounds follow from the source spatial bounds. -/
theorem pointPath_pullback_gevrey (L : P →L[ℝ] Space) (hL : ‖L‖ ≤ 1)
    (A : SmoothCoefficientPath K V)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n t x, ‖iteratedFDeriv ℝ n (A.field t : Space → V) x‖ ≤ C*majorant Rc d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => pointPath A (L y)) x‖ ≤ C*majorant Rc d n :=
  pointPath_pullback_derivative_bound L hL A n _
    (mul_nonneg hC (majorant_nonneg Rc hRc d n)) (hb n) x

end Evaluation

section Frame

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

private local instance : NormedAddCommGroup (U →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] Space) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,U →L[ℝ] Space) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,U →L[ℝ] Space) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,Space →L[ℝ] Space) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,Space →L[ℝ] Space) := inferInstance

variable (m₀ : Space) (Rperp : U ≃ₗᵢ[ℝ] referencePlane m₀)

/-- The fixed orthonormal reference embedding is a contraction, including a trivial plane. -/
theorem referenceEmbedding_norm : ‖referenceEmbedding m₀ Rperp‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  change ‖Rperp v‖ ≤ 1*‖v‖
  rw [one_mul, Rperp.norm_map]

/-- Restrict an actual coefficient operator to the reference plane. -/
def referenceRestriction : (Space →L[ℝ] Space) →L[ℝ] (U →L[ℝ] Space) :=
  (compL ℝ U Space Space).flip (referenceEmbedding m₀ Rperp)

/-- The time-path reference restriction is a genuine bounded linear map. -/
def framePathMap (T : ℝ) : C(Icc (0 : ℝ) T,Space →L[ℝ] Space) →L[ℝ]
    C(Icc (0 : ℝ) T,U →L[ℝ] Space) :=
  (referenceRestriction m₀ Rperp).compLeftContinuous ℝ (Icc (0 : ℝ) T)

/-- This restriction is exactly the source frame path `F Rperp`. -/
theorem framePathMap_apply (T : ℝ) (A : C(Icc (0 : ℝ) T,Space →L[ℝ] Space)) :
    framePathMap m₀ Rperp T A = framePath m₀ Rperp T A := rfl

/-- Orthogonal reference restriction does not enlarge the coefficient path norm. -/
theorem framePathMap_norm (T : ℝ) : ‖framePathMap m₀ Rperp T‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  calc
    ‖framePathMap m₀ Rperp T A t‖ ≤ ‖A t‖ * ‖referenceEmbedding m₀ Rperp‖ := opNorm_comp_le _ _
    _ ≤ ‖A t‖ * 1 := mul_le_mul_of_nonneg_left (referenceEmbedding_norm m₀ Rperp) (norm_nonneg _)
    _ ≤ ‖A‖ := by simpa only [mul_one] using A.norm_coe_le_norm t

/-- The actual source frame depends smoothly on position in time-path operator norm. -/
theorem sourceFrame_contDiff (T : ℝ)
    (A : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)) :
    ContDiff ℝ ∞ (fun x => framePath m₀ Rperp T (pointPath A x)) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) T,Space →L[ℝ] Space))
    (F := C(Icc (0 : ℝ) T,U →L[ℝ] Space)) (framePathMap m₀ Rperp T)).comp (pointPath_contDiff A)

/-- Source spatial factorial bounds give the exact frame-path bounds used by the inverse. -/
theorem sourceFrame_gevrey (T : ℝ)
    (A : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n t x, ‖iteratedFDeriv ℝ n (A.field t : Space → Space →L[ℝ] Space) x‖ ≤
      C*majorant Rc d n) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y => framePath m₀ Rperp T (pointPath A y)) x‖ ≤ C*majorant Rc d n := by
  exact contraction_bound (framePathMap m₀ Rperp T) (framePathMap_norm m₀ Rperp T)
    (pointPath A) (pointPath_contDiff A) Rc C hRc hC d (pointPath_gevrey A Rc C hRc hC d hb) n x

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The literal frame remains smooth after adjoining independent angle coordinates. -/
theorem sourceFrame_pullback_contDiff (T : ℝ) (L : P →L[ℝ] Space)
    (A : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space)) :
    ContDiff ℝ ∞ (fun x => framePath m₀ Rperp T (pointPath A (L x))) :=
  (sourceFrame_contDiff m₀ Rperp T A).comp L.contDiff

/-- The actual source `F Rperp` coefficients satisfy the full joint parameter factorial bounds. -/
theorem sourceFrame_pullback_gevrey (T : ℝ) (L : P →L[ℝ] Space) (hL : ‖L‖ ≤ 1)
    (A : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n t x, ‖iteratedFDeriv ℝ n (A.field t : Space → Space →L[ℝ] Space) x‖ ≤
      C*majorant Rc d n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => framePath m₀ Rperp T (pointPath A (L y))) x‖ ≤
      C*majorant Rc d n := by
  exact contraction_bound (framePathMap m₀ Rperp T) (framePathMap_norm m₀ Rperp T)
    (fun y => pointPath A (L y)) (pointPath_pullback_contDiff L A) Rc C hRc hC d
    (pointPath_pullback_gevrey L hL A Rc C hRc hC d hb) n x

end Frame

end EulerTransverseSourceCoefficientPath
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The literal source frame as a uniformly smooth bounded coefficient path

The reference-plane restriction is a fixed linear contraction. The actual
source fields F and F_t therefore construct the full bounded frame fields,
with their genuine jets and time derivative. A pointwise bound on F⁻¹ proves
the uniform frame coercivity used by the constructed Gram inverse.
-/

noncomputable section

namespace EulerTransverseBoundedFrame

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerTransverseFrameCoordinates EulerTransverseSourceFrame EulerTransverseSourceCoefficientPath
  EulerVolterraConvolution
open scoped BoundedContinuousFunction ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m₀ : Space) (R : U ≃ₗᵢ[ℝ] referencePlane m₀)

/-- Restricting a matrix to the orthonormal reference plane is a contraction. -/
theorem restriction_norm : ‖referenceRestriction m₀ R‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  change ‖A.comp (referenceEmbedding m₀ R)‖ ≤ 1*‖A‖
  exact (opNorm_comp_le A (referenceEmbedding m₀ R)).trans
    (by simpa only [mul_one,one_mul] using
      mul_le_mul_of_nonneg_left (referenceEmbedding_norm m₀ R) (norm_nonneg A))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The actual source F R⊥, including all its uniformly continuous spatial jets. -/
def coefficient (F : SmoothCoefficientPath K (Space →L[ℝ] Space)) :
    SmoothCoefficientPath K (U →L[ℝ] Space) :=
  SmoothCoefficientPath.map (referenceRestriction m₀ R) F

@[simp] theorem coefficient_apply (F : SmoothCoefficientPath K (Space →L[ℝ] Space))
    (t : K) (x : Space) (v : U) : (coefficient m₀ R F).field t x v = F.field t x (R v : Space) := rfl

/-- The original pointwise source coefficient derivative bound survives without loss. -/
theorem coefficient_derivative_bound (F : SmoothCoefficientPath K (Space →L[ℝ] Space))
    (n : ℕ) (C : ℝ)
    (hF : ∀ t x, ‖iteratedFDeriv ℝ n (F.field t : Space → Space →L[ℝ] Space) x‖ ≤ C)
    (t : K) (x : Space) :
    ‖iteratedFDeriv ℝ n ((coefficient m₀ R F).field t : Space → U →L[ℝ] Space) x‖ ≤ C :=
  SmoothCoefficientPath.map_derivative_bound (referenceRestriction m₀ R) (restriction_norm m₀ R) F n C hF t x

/-- The uniform inverse-frame bound gives the precise squared lower frame bound. -/
theorem coefficient_lower (F : SmoothCoefficientPath K (Space →L[ℝ] Space))
    (FInv : K → Space → Space →L[ℝ] Space) (B : ℝ) (hB : 0 < B)
    (hInv : ∀ t x v, FInv t x (F.field t x v) = v)
    (hNorm : ∀ t x, ‖FInv t x‖ ≤ B) (t : K) (x : Space) (v : U) :
    (B⁻¹)^2*‖v‖^2 ≤ ‖(coefficient m₀ R F).field t x v‖^2 := by
  have hn : ‖v‖ ≤ B*‖(coefficient m₀ R F).field t x v‖ := by
    calc
      ‖v‖ = ‖(R v : Space)‖ := (R.norm_map v).symm
      _ = ‖FInv t x (F.field t x (R v : Space))‖ := congrArg norm (hInv t x (R v : Space)).symm
      _ ≤ ‖FInv t x‖*‖F.field t x (R v : Space)‖ := (FInv t x).le_opNorm _
      _ ≤ B*‖(coefficient m₀ R F).field t x v‖ :=
        mul_le_mul_of_nonneg_right (hNorm t x) (norm_nonneg _)
  have hdiv : ‖v‖/B ≤ ‖(coefficient m₀ R F).field t x v‖ :=
    (div_le_iff₀ hB).2 (by simpa only [mul_comm] using hn)
  have hs := (sq_le_sq₀ (div_nonneg (norm_nonneg v) hB.le) (norm_nonneg _)).2 hdiv
  simpa only [div_eq_mul_inv,mul_pow,mul_comm] using hs

section Time

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))

/-- The actual source time derivative also commutes with the reference restriction. -/
theorem coefficient_hasDerivWithinAt
    (hF : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
      HasDerivWithinAt (fun s => extendPath T hT F.field s x)
        (extendPath T hT F₁.field t x) (Icc (0 : ℝ) T) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : Space) :
    HasDerivWithinAt (fun s => extendPath T hT (coefficient m₀ R F).field s x)
      (extendPath T hT (coefficient m₀ R F₁).field t x) (Icc (0 : ℝ) T) t := by
  have hd := (referenceRestriction m₀ R).hasFDerivAt.comp_hasDerivWithinAt t (hF t ht x)
  exact hd

end Time

end EulerTransverseBoundedFrame
end
end EulerChunkUnit


