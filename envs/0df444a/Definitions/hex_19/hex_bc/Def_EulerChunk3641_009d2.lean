-- Prove2me | Definitions.hex_19.hex_bc.Def_EulerChunk3641_009d2
-- name    : EulerChunk3641_009d2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T07:55:22.993067+00:00
-- url     : https://prove2.me/theorems/19bcb504-efb6-51bf-adb7-99193c5b37c5
-- title:
--   Euler blowup chunk 009d2 (#3641)
-- statement:
--   Chunk 009d2 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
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


