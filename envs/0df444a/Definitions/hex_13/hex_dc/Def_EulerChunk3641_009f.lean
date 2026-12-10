-- Prove2me | Definitions.hex_13.hex_dc.Def_EulerChunk3641_009f
-- name    : EulerChunk3641_009f
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T10:37:38.690489+00:00
-- url     : https://prove2.me/theorems/13dcee9d-7424-596a-b826-a417582a8a2b
-- title:
--   Euler blowup chunk 009f (#3641)
-- statement:
--   Chunk 009f of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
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
import Definitions.hex_19.hex_bc.Def_EulerChunk3641_009d2
import Definitions.hex_2a.hex_af.Def_EulerChunk3641_009dx
import Definitions.hex_a6.hex_d1.Def_EulerChunk3641_009e
import Definitions.hex_61.hex_6f.Def_EulerChunk3641_009b
section EulerChunkUnit

/-! The actual supported Duhamel solution preserves zero angular mean. -/

noncomputable section

namespace EulerCylinderAngleAverage

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerLpCylinderCoefficients EulerLinearDuhamel
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

section Coefficients

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (S : Set Space) (hS : MeasurableSet S)

theorem supportedAverage_operator (A : Space →ᵇ E →L[ℝ] F) (u : Supported P E S hS) :
    supportedAverage P S hS (supportedOperatorMap P S hS A u) =
      supportedOperatorMap P S hS A (supportedAverage P S hS u) := by
  apply Subtype.ext
  exact average_fullOperator P A (u : CylinderL2 P E)

end Coefficients

section Paths

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (S : Set Space) (hS : MeasurableSet S)

private local instance : NormedAddCommGroup (Supported P V S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported P V S hS) := inferInstance
private local instance : NormedAddCommGroup C(K,Supported P V S hS) := inferInstance
private local instance : NormedSpace ℝ C(K,Supported P V S hS) := inferInstance
private local instance : NormedAddCommGroup (C(K,Supported P V S hS) →L[ℝ] C(K,Supported P V S hS)) := inferInstance
private local instance : NormedSpace ℝ (C(K,Supported P V S hS) →L[ℝ] C(K,Supported P V S hS)) := inferInstance

def supportedPathAverage : C(K,Supported P V S hS) →L[ℝ] C(K,Supported P V S hS) :=
  (supportedAverage P S hS).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem supportedPathAverage_apply (p : C(K,Supported P V S hS)) (t : K) :
    supportedPathAverage P S hS p t = supportedAverage P S hS (p t) := rfl

omit [CompactSpace K] in
theorem include_supportedPathAverage (p : C(K,Supported P V S hS)) :
    includePath P S hS (supportedPathAverage P S hS p) = pathAverage P (includePath P S hS p) := rfl

theorem supportedPathAverage_norm : ‖supportedPathAverage (K := K) (V := V) P S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg p)).mpr
  intro t
  exact (averageIntegral_norm P (p t : CylinderL2 P V)).trans (p.norm_coe_le_norm t)

end Paths

section Evolution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (B : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V))
  (U : Evolution T hT (liftedOperatorPath P S hS T B))

/-- Averaging the genuine forced solution equals solving with averaged data. -/
theorem solution_average (f : C(Icc (0 : ℝ) T,Supported P V S hS)) (a₀ : Supported P V S hS) :
    supportedPathAverage P S hS (U.solution f a₀) =
      U.solution (supportedPathAverage P S hS f) (supportedAverage P S hS a₀) := by
  apply (U.solution_map U (supportedAverage P S hS) _ f a₀).symm
  intro t u
  change liftedOperator P S hS (B t) (supportedAverage P S hS u) =
    supportedAverage P S hS (liftedOperator P S hS (B t) u)
  rw [← supportedOperator_eq_square]
  exact (supportedAverage_operator P S hS (B t) u).symm

/-- Zero mean of the data propagates by the proved uniqueness of the actual ODE. -/
theorem solution_average_zero (f : C(Icc (0 : ℝ) T,Supported P V S hS))
    (a₀ : Supported P V S hS)
    (hf : ∀ t, supportedAverage P S hS (f t) = 0)
    (ha₀ : supportedAverage P S hS a₀ = 0) (t : Icc (0 : ℝ) T) :
    supportedAverage P S hS (U.solution f a₀ t) = 0 := by
  have hfp : supportedPathAverage P S hS f = 0 := by
    apply ContinuousMap.ext
    exact hf
  have he := solution_average P S hS T hT B U f a₀
  have hz : U.solution 0 0 = 0 := by
    rw [U.solution_eq_operators, map_zero, map_zero, add_zero]
  rw [hfp, ha₀, hz] at he
  exact congrArg (fun p : C(Icc (0 : ℝ) T,Supported P V S hS) => p t) he

/-- The same theorem in the ordinary cylinder L² space used by the classical representatives. -/
theorem solution_full_average_zero (f : C(Icc (0 : ℝ) T,Supported P V S hS))
    (a₀ : Supported P V S hS)
    (hf : ∀ t, average P (f t : CylinderL2 P V) = 0)
    (ha₀ : average P (a₀ : CylinderL2 P V) = 0) (t : Icc (0 : ℝ) T) :
    average P (U.solution f a₀ t : CylinderL2 P V) = 0 := by
  have hs := solution_average_zero P S hS T hT B U f a₀
    (fun s => Subtype.ext (hf s)) (Subtype.ext ha₀) t
  exact congrArg (fun u : Supported P V S hS => (u : CylinderL2 P V)) hs

end Evolution
end EulerCylinderAngleAverage
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The constructed inverse Gram field in the uniform space-time norm

Uniform lower bounds for the pointwise frame construct a bounded continuous
inverse field. It forms an actual unit of the bounded-field Banach algebra.
The resulting time path and its parameter regularity are therefore proved in
the uniform spatial norm, not merely at each fixed spatial label.
-/

noncomputable section

namespace EulerBoundedFieldGramInverse

open ContinuousLinearMap EulerBoundedFieldCalculus EulerTransverseGramInverse
  EulerCoerciveProjection EulerInverseRegularity
open scoped BoundedContinuousFunction ContDiff

variable {α U E : Type*} [TopologicalSpace α]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E →L[ℝ] U) := inferInstance

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedAlgebra ℝ (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAlgebra ℝ (α →ᵇ U →L[ℝ] U) := inferInstance

/-- The literal positive Gram coefficient field. -/
def gramField (Q : α →ᵇ U →L[ℝ] E) : α →ᵇ U →L[ℝ] U :=
  compositionMap (adjointMap Q) Q

@[simp] theorem gramField_apply (Q : α →ᵇ U →L[ℝ] E) (x : α) : gramField Q x = gram (Q x) := rfl

variable (Q : α →ᵇ U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
  (hQ : ∀ x v, c*‖v‖^2 ≤ ‖Q x v‖^2)

/-- Continuity of the actual pointwise coercive inverse. -/
theorem inverseField_continuous : Continuous (fun x => gramInverse (Q x) c hc (hQ x)) := by
  have heq : (fun x => gramInverse (Q x) c hc (hQ x)) = fun x => Ring.inverse (gram (Q x)) := by
    funext x
    exact coerciveInverse_eq_ringInverse (gram (Q x)) c hc (gram_coercive (Q x) c (hQ x))
  rw [heq,continuous_iff_continuousAt]
  intro x
  let e := coerciveEquiv (gram (Q x)) c hc (gram_coercive (Q x) c (hQ x))
  have he : (e.toUnit : U →L[ℝ] U) = gram (Q x) := by
    ext v
    exact coerciveEquiv_apply (gram (Q x)) c hc (gram_coercive (Q x) c (hQ x)) v
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) e.toUnit).continuousAt
  rw [he] at hi
  exact hi.comp (x := x) (gramField Q).continuous.continuousAt

/-- The genuine bounded continuous inverse field, with coercive norm c⁻¹. -/
def inverseField : α →ᵇ U →L[ℝ] U :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => gramInverse (Q x) c hc (hQ x))
    (inverseField_continuous Q c hc hQ) c⁻¹ (fun x => gramInverse_norm (Q x) c hc (hQ x))

@[simp] theorem inverseField_apply (x : α) : inverseField Q c hc hQ x = gramInverse (Q x) c hc (hQ x) := rfl

theorem inverseField_norm : ‖inverseField Q c hc hQ‖ ≤ c⁻¹ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (inv_nonneg.mpr hc.le) _

/-- This actual inverse forms a unit in the bounded-field algebra. -/
def gramFieldUnit : (α →ᵇ U →L[ℝ] U)ˣ where
  val := gramField Q
  inv := inverseField Q c hc hQ
  val_inv := by
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    exact gram_inverse_apply (Q x) c hc (hQ x) v
  inv_val := by
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    exact inverse_gram_apply (Q x) c hc (hQ x) v

/-- Actual pointwise inversion equals the Banach-algebra inverse. -/
theorem inverseField_eq_ringInverse : inverseField Q c hc hQ = Ring.inverse (gramField Q) :=
  (Ring.inverse_unit (M₀ := α →ᵇ U →L[ℝ] U) (gramFieldUnit Q c hc hQ)).symm

section Paths

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] U)) := inferInstance

/-- The Gram field as an actual uniform time path. -/
def gramPath (Qp : C(K,α →ᵇ U →L[ℝ] E)) : C(K,α →ᵇ U →L[ℝ] U) :=
  pathCompositionMap (pathAdjointMap Qp) Qp

@[simp] theorem gramPath_apply (Qp : C(K,α →ᵇ U →L[ℝ] E)) (t : K) : gramPath Qp t = gramField (Qp t) := rfl

/-- The constructed inverse is continuous in the spatial uniform norm as time varies. -/
def inversePath (Qp : C(K,α →ᵇ U →L[ℝ] E))
    (hLower : ∀ t x v, c*‖v‖^2 ≤ ‖Qp t x v‖^2) : C(K,α →ᵇ U →L[ℝ] U) where
  toFun t := inverseField (Qp t) c hc (hLower t)
  continuous_toFun := by
    have heq : (fun t => inverseField (Qp t) c hc (hLower t)) = fun t => Ring.inverse (gramField (Qp t)) :=
      funext (fun t => inverseField_eq_ringInverse (Qp t) c hc (hLower t))
    rw [heq,continuous_iff_continuousAt]
    intro t
    exact ((hasFDerivAt_ringInverse (𝕜 := ℝ) (gramFieldUnit (Qp t) c hc (hLower t))).continuousAt).comp
      (x := t) (gramPath Qp).continuous.continuousAt

@[simp] theorem inversePath_apply (Qp : C(K,α →ᵇ U →L[ℝ] E))
    (hLower : ∀ t x v, c*‖v‖^2 ≤ ‖Qp t x v‖^2) (t : K) (x : α) :
    inversePath c hc Qp hLower t x = gramInverse (Qp t x) c hc (hLower t x) := rfl

/-- The uniform time-space inverse bound is the same coercive bound. -/
theorem inversePath_norm (Qp : C(K,α →ᵇ U →L[ℝ] E))
    (hLower : ∀ t x v, c*‖v‖^2 ≤ ‖Qp t x v‖^2) : ‖inversePath c hc Qp hLower‖ ≤ c⁻¹ := by
  apply (ContinuousMap.norm_le _ (inv_nonneg.mpr hc.le)).2
  intro t
  exact inverseField_norm (Qp t) c hc (hLower t)

/-- The pathwise Gram field is an actual unit of the full time-space Banach algebra. -/
def gramPathUnit (Qp : C(K,α →ᵇ U →L[ℝ] E))
    (hLower : ∀ t x v, c*‖v‖^2 ≤ ‖Qp t x v‖^2) : C(K,α →ᵇ U →L[ℝ] U)ˣ where
  val := gramPath Qp
  inv := inversePath c hc Qp hLower
  val_inv := by
    apply ContinuousMap.ext
    intro t
    exact (gramFieldUnit (Qp t) c hc (hLower t)).val_inv
  inv_val := by
    apply ContinuousMap.ext
    intro t
    exact (gramFieldUnit (Qp t) c hc (hLower t)).inv_val

/-- The actual inverse path is the algebra inverse in the uniform time-space norm. -/
theorem inversePath_eq_ringInverse (Qp : C(K,α →ᵇ U →L[ℝ] E))
    (hLower : ∀ t x v, c*‖v‖^2 ≤ ‖Qp t x v‖^2) :
    inversePath c hc Qp hLower = Ring.inverse (gramPath Qp) :=
  (Ring.inverse_unit (M₀ := C(K,α →ᵇ U →L[ℝ] U)) (gramPathUnit c hc Qp hLower)).symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smoothness of the actual uniform Gram coefficient path. -/
theorem gramPath_contDiff (A : P → C(K,α →ᵇ U →L[ℝ] E)) {n : ℕ∞ω} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun a => gramPath (A a)) :=
  pathComposition_contDiff (fun a => pathAdjointMap (A a)) A ((pathAdjointMap (α := α) (K := K) (U := U) (E := E)).contDiff.comp hA) hA

/-- Smoothness of the constructed inverse in the uniform time-space norm. -/
theorem inversePath_contDiff (A : P → C(K,α →ᵇ U →L[ℝ] E))
    (hLower : ∀ a t x v, c*‖v‖^2 ≤ ‖A a t x v‖^2) {n : ℕ∞ω} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun a => inversePath c hc (A a) (hLower a)) := by
  have heq : (fun a => inversePath c hc (A a) (hLower a)) = Ring.inverse ∘ (fun a => gramPath (A a)) :=
    funext (fun a => inversePath_eq_ringInverse c hc (A a) (hLower a))
  rw [heq,contDiff_iff_contDiffAt]
  intro a
  exact (contDiffAt_ringInverse ℝ (R := C(K,α →ᵇ U →L[ℝ] U))
    (gramPathUnit c hc (A a) (hLower a))).comp a (gramPath_contDiff A hA).contDiffAt

end Paths

end EulerBoundedFieldGramInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine derivative estimates for bounded inverses on normed spaces

The triangular derivative estimate only needs an actual bounded left inverse
of the frozen operator. This form applies to continuous path spaces as well
as Hilbert spaces, without assigning a Hilbert structure to a uniform norm.
-/

noncomputable section

namespace EulerBoundedInverseGevrey

open ContinuousLinearMap Finset EulerGevrey EulerHilbertCoerciveGevrey
open scoped ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual smooth solutions of an invertible operator family satisfy the same
factorial estimate, using the genuine frozen inverse bound. -/
theorem solution_gevrey
    (A : P → E →L[ℝ] E) (u f : P → E)
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (heq : ∀ x, A x (u x) = f x)
    (inverse : P → E →L[ℝ] E) (hleft : ∀ x v, inverse x (A x v) = v)
    (I C D M Rc R : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hM : 1 ≤ M) (hMC : I*C ≤ M) (hMD : I*D ≤ M)
    (hRc : 0 ≤ Rc) (hR : 2*M*(Rc+1) ≤ R)
    (hinverse : ∀ x, ‖inverse x‖ ≤ I)
    (hcoeff : ∀ j x, ‖iteratedFDeriv ℝ (j+1) A x‖ ≤
      C*(Rc^(j+1)*((j+1).factorial : ℝ)^2))
    (d : ℕ) (hforce : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n u x‖ ≤ majorant R (d+1) n := by
  have hR0 : 0 ≤ R := by nlinarith
  apply triangular_inverse_majorant M Rc R hM hRc hR d
    (fun k => majorant R d k) (fun k => ‖iteratedFDeriv ℝ k u x‖) (fun _ => le_rfl) _ n
  intro k
  let S : ℝ := ∑ j ∈ range k, (k.choose (j+1) : ℝ)*Rc^(j+1)*
    ((j+1).factorial : ℝ)^2*‖iteratedFDeriv ℝ (k-(j+1)) u x‖
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hsum : (∑ j ∈ range k,
      (k.choose (j+1) : ℝ)*‖iteratedFDeriv ℝ (j+1) A x‖*
        ‖iteratedFDeriv ℝ (k-(j+1)) u x‖) ≤ C*S := by
    dsimp [S]
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcoeff j x) (by positivity : (0 : ℝ) ≤ k.choose (j+1)))
      (norm_nonneg (iteratedFDeriv ℝ (k-(j+1)) u x))
    convert h using 1
    ring
  have hrec := derivative_recurrence A u f hA hu hf heq x (inverse x) (hleft x) k
  have hb : ‖iteratedFDeriv ℝ k u x‖ ≤ I*(D*majorant R d k+C*S) := by
    apply hrec.trans
    exact (mul_le_mul_of_nonneg_left (add_le_add (hforce k x) hsum) (norm_nonneg (inverse x))).trans
      (mul_le_mul_of_nonneg_right (hinverse x)
        (add_nonneg (mul_nonneg hD (majorant_nonneg R hR0 d k)) (mul_nonneg hC hS)))
  have ha := mul_le_mul_of_nonneg_right hMC hS
  have hf' := mul_le_mul_of_nonneg_right hMD (majorant_nonneg R hR0 d k)
  change ‖iteratedFDeriv ℝ k u x‖ ≤ M*(majorant R d k+S)
  nlinarith

end EulerBoundedInverseGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Dependence of the actual Bochner multiplier on its coefficient

The coefficient-to-operator map is constructed as a bounded linear map. Thus
parameter derivatives of time-dependent coefficients give actual operator-norm
derivatives, rather than an assumed regular family of solution operators.
-/

noncomputable section

open scoped ContDiff


namespace EulerTimeLpCoefficientMap

open Set MeasureTheory ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (T : ℝ) (hT : 0 ≤ T)

/-- The genuine multiplier is additive in the coefficient. -/
theorem timeMultiplier_add (A B : C(Icc (0 : ℝ) T, E →L[ℝ] F)) :
    timeMultiplier T hT (A+B) = timeMultiplier T hT A + timeMultiplier T hT B := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT (A+B) u,
    timeMultiplier_ae T hT A u, timeMultiplier_ae T hT B u,
    Lp.coeFn_add (timeMultiplier T hT A u) (timeMultiplier T hT B u)] with t hAB hA hB hs
  change (timeMultiplier T hT (A+B) u) t = (timeMultiplier T hT A u + timeMultiplier T hT B u) t
  rw [hAB, hs]
  simp only [Pi.add_apply, hA, hB]
  rfl

/-- The genuine multiplier is homogeneous in the coefficient. -/
theorem timeMultiplier_smul (r : ℝ) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F)) :
    timeMultiplier T hT (r • A) = r • timeMultiplier T hT A := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT (r • A) u,
    timeMultiplier_ae T hT A u, Lp.coeFn_smul r (timeMultiplier T hT A u)] with t hr hA hs
  change (timeMultiplier T hT (r • A) u) t = (r • timeMultiplier T hT A u) t
  rw [hr, hs]
  simp only [Pi.smul_apply, hA]
  rfl

/-- The operator norm is bounded by the actual uniform coefficient norm. -/
theorem timeMultiplier_norm (A : C(Icc (0 : ℝ) T, E →L[ℝ] F)) :
    ‖timeMultiplier T hT A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (timeApply_bound T hT A)

/-- The actual bounded linear coefficient-to-Bochner-multiplier map. -/
def coefficientLinear : C(Icc (0 : ℝ) T, E →L[ℝ] F) →ₗ[ℝ] (TimeLp T E →L[ℝ] TimeLp T F) where
  toFun := timeMultiplier T hT
  map_add' := timeMultiplier_add T hT
  map_smul' := timeMultiplier_smul T hT

/-- The coefficient map is bounded for the actual uniform and operator norms. -/
def coefficientMap : C(Icc (0 : ℝ) T, E →L[ℝ] F) →L[ℝ] (TimeLp T E →L[ℝ] TimeLp T F) where
  toLinearMap := coefficientLinear T hT
  cont := AddMonoidHomClass.continuous_of_bound (coefficientLinear T hT) 1 (fun A => by
    change ‖timeMultiplier T hT A‖ ≤ (1 : ℝ) * ‖A‖
    simpa only [one_mul] using timeMultiplier_norm (E := E) (F := F) T hT A)

/-- Coefficient derivatives give genuine operator-norm derivatives of the time multiplier. -/
theorem hasDerivAt_timeMultiplier
    (A : ℝ → C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (A₁ : C(Icc (0 : ℝ) T, E →L[ℝ] F)) (x : ℝ)
    (hA : HasDerivAt A A₁ x) :
    HasDerivAt (fun r => timeMultiplier T hT (A r)) (timeMultiplier T hT A₁) x := by
  change HasDerivAt ((coefficientMap T hT) ∘ A) (coefficientMap T hT A₁) x
  exact HasFDerivAt.comp_hasDerivAt
    (F := C(Icc (0 : ℝ) T, E →L[ℝ] F)) (E := TimeLp T E →L[ℝ] TimeLp T F) x
    (coefficientMap (E := E) (F := F) T hT).hasFDerivAt hA

/-- Every order of actual coefficient regularity passes to operator norm regularity. -/
theorem contDiff_timeMultiplier {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : P → C(Icc (0 : ℝ) T, E →L[ℝ] F)) {n : ℕ∞ω} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x => timeMultiplier T hT (A x)) := by
  change ContDiff ℝ n ((coefficientMap T hT) ∘ A)
  exact ContDiff.comp
    (g := coefficientMap (E := E) (F := F) T hT) (f := A)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(Icc (0 : ℝ) T, E →L[ℝ] F)) (F := TimeLp T E →L[ℝ] TimeLp T F)
      (coefficientMap (E := E) (F := F) T hT)) hA

/-- Differentiating the actual frame H¹ transport with respect to an external parameter. -/
theorem hasDerivAt_productDerivative
    (A B : ℝ → C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (A₁ B₁ : C(Icc (0 : ℝ) T, E →L[ℝ] F)) (x : ℝ)
    (hA : HasDerivAt A A₁ x) (hB : HasDerivAt B B₁ x) :
    HasDerivAt (fun r => productDerivative T hT (A r) (B r))
      ((timeMultiplier T hT B₁).comp (primitiveTimeLp T hT) + timeMultiplier T hT A₁) x := by
  have h := ((hasDerivAt_timeMultiplier T hT B B₁ x hB).clm_comp
    (hasDerivAt_const x (primitiveTimeLp (E := E) T hT))).add
      (hasDerivAt_timeMultiplier T hT A A₁ x hA)
  convert h using 1 <;> first | rfl | simp only [comp_zero, add_zero]

/-- Arbitrary-order parameter regularity of the genuine H¹ frame transport. -/
theorem contDiff_productDerivative {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A B : P → C(Icc (0 : ℝ) T, E →L[ℝ] F)) {n : ℕ∞ω}
    (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (fun x => productDerivative T hT (A x) (B x)) := by
  exact ((contDiff_timeMultiplier T hT B hB).clm_comp contDiff_const).add
    (contDiff_timeMultiplier T hT A hA)

end EulerTimeLpCoefficientMap
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Quantitative parameter derivatives of time multipliers

The Bochner multiplier is a linear contraction of the uniform coefficient
path. These are bounds on genuine parameter derivatives of that operator,
including the H¹ moving-frame transport used in the variational inverse.
-/

noncomputable section

open scoped ContDiff


namespace EulerTimeLpCoefficientGevrey

open Set ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct EulerTimeLpCoefficientMap
  EulerOperatorGevreyCalculus EulerGevrey

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (T : ℝ) (hT : 0 ≤ T)

local instance coefficientPathGroup : NormedAddCommGroup C(Icc (0 : ℝ) T, E →L[ℝ] F) :=
  inferInstance

local instance coefficientPathSpace : NormedSpace ℝ C(Icc (0 : ℝ) T, E →L[ℝ] F) :=
  inferInstance

local instance timeOperatorGroup : NormedAddCommGroup (TimeLp T E →L[ℝ] TimeLp T F) :=
  inferInstance

local instance timeOperatorSpace : NormedSpace ℝ (TimeLp T E →L[ℝ] TimeLp T F) :=
  inferInstance

/-- The actual coefficient-to-multiplier map is a linear contraction. -/
theorem coefficientMap_norm : ‖coefficientMap (E := E) (F := F) T hT‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  change ‖timeMultiplier T hT A‖ ≤ 1 * ‖A‖
  simpa only [one_mul] using timeMultiplier_norm T hT A

/-- A convenient polynomial bound for the genuine terminal primitive. -/
theorem primitive_norm_le_time : ‖primitiveTimeLp (E := E) T hT‖ ≤ T := by
  apply (sq_le_sq₀ (norm_nonneg _) hT).1
  have h := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg (T^2/2))).2
    (primitiveTimeLp_norm_le (E := E) T hT)
  rw [Real.sq_sqrt (by positivity)] at h
  nlinarith [sq_nonneg T]

/-- Actual multiplier derivatives retain the coefficient factorial bounds. -/
theorem timeMultiplier_bound
    (A : P → C(Icc (0 : ℝ) T, E →L[ℝ] F)) (hA : ContDiff ℝ ∞ A)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => timeMultiplier T hT (A y)) x‖ ≤ C * majorant R d n := by
  exact contraction_bound (P := P)
    (E := C(Icc (0 : ℝ) T, E →L[ℝ] F)) (F := TimeLp T E →L[ℝ] TimeLp T F)
    (coefficientMap (E := E) (F := F) T hT) (coefficientMap_norm T hT)
    A hA R C hR hC d hb n x

/-- The genuine H¹ transport costs only the polynomial factor from terminal integration. -/
theorem productDerivative_bound
    (A B : P → C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (d : ℕ)
    (ha : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R d n)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n B x‖ ≤ D * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => productDerivative T hT (A y) (B y)) x‖ ≤
      (T*D+C) * majorant R d n := by
  have hMB := contDiff_timeMultiplier T hT B hB
  have hright := clm_comp_const_right_bound
    (fun y => timeMultiplier T hT (B y)) (primitiveTimeLp (E := E) T hT)
    hMB R D hR hD d (timeMultiplier_bound T hT B hB R D hR hD d hb)
  have hsum := add_bound
    (fun y => (timeMultiplier T hT (B y)).comp (primitiveTimeLp T hT))
    (fun y => timeMultiplier T hT (A y))
    (hMB.clm_comp contDiff_const) (contDiff_timeMultiplier T hT A hA)
    R (‖primitiveTimeLp (E := E) T hT‖*D) C d hright
    (timeMultiplier_bound T hT A hA R C hR hC d ha) n x
  exact hsum.trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right (primitive_norm_le_time (E := E) T hT) hD) (le_refl C))
    (majorant_nonneg R hR d n))

end EulerTimeLpCoefficientGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual Gram inverse on Bochner L²

The multiplier Gram operator inherits the pointwise lower frame bound.
Its coercive inverse equals multiplication by the previously constructed
matrix/Hilbert Gram inverse. This identifies the strong-equation inverse
with the same operator to which the genuine parameter estimates apply.
-/

noncomputable section

open scoped ContDiff

namespace EulerTimeLpGramInverse

open Set MeasureTheory InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerVolterraConvolution EulerTransverseGramInverse
  EulerTransverseGramPath EulerCoerciveProjection EulerTimeLpCoefficientMap
  EulerTimeLpCoefficientGevrey EulerOperatorGevreyCalculus EulerGevrey

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The genuine Bochner Gram operator, formed from the actual frame multiplier. -/
def gramOperator (T : ℝ) (hT : 0 ≤ T) (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    TimeLp T U →L[ℝ] TimeLp T U :=
  (timeMultiplier T hT Q).adjoint.comp (timeMultiplier T hT Q)

/-- The pointwise lower frame bound gives coercivity on the actual time-L² space. -/
theorem gramOperator_coercive (T : ℝ) (hT : 0 ≤ T)
    (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E)) (c : ℝ)
    (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2) (u : TimeLp T U) :
    c*‖u‖^2 ≤ ⟪gramOperator T hT Q u, u⟫_ℝ := by
  calc
    c*‖u‖^2 = c*⟪u,u⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
    _ ≤ ⟪timeMultiplier T hT Q u, timeMultiplier T hT Q u⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
      apply integral_mono_ae ((L2.integrable_inner u u).const_mul c)
        (L2.integrable_inner (timeMultiplier T hT Q u) (timeMultiplier T hT Q u))
      filter_upwards [timeMultiplier_ae T hT Q u] with t ht
      rw [ht, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      exact hQ (projIcc 0 T hT t) (u t)
    _ = ⟪gramOperator T hT Q u,u⟫_ℝ := by
      simp only [gramOperator, comp_apply, adjoint_inner_left]

/-- The actual coercive inverse of the time Gram operator. -/
def gramSolver (T : ℝ) (hT : 0 ≤ T)
    (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E)) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2) : TimeLp T U →L[ℝ] TimeLp T U :=
  coerciveInverse (gramOperator T hT Q) c hc (gramOperator_coercive T hT Q c hQ)

/-- The Gram operator is pointwise `Q*Q`, with genuine Bochner representatives. -/
theorem gramOperator_ae (T : ℝ) (hT : 0 ≤ T)
    (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E)) (u : TimeLp T U) :
    ∀ᵐ t ∂timeMeasure T, gramOperator T hT Q u t =
      (Q (projIcc 0 T hT t)).adjoint (Q (projIcc 0 T hT t) (u t)) := by
  simp only [gramOperator, comp_apply, timeMultiplier_adjoint]
  filter_upwards [timeMultiplier_ae T hT (adjointPath T Q) (timeMultiplier T hT Q u),
    timeMultiplier_ae T hT Q u] with t hA hQ
  rw [hA, hQ]
  rfl

/-- The actual coercive inverse equals the pointwise inverse used in the strong equation. -/
theorem gramSolver_eq_multiplier (T : ℝ) (hT : 0 ≤ T)
    (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E)) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2) :
    gramSolver T hT Q c hc hQ = timeMultiplier T hT (gramInversePath T Q c hc hQ) := by
  apply ContinuousLinearMap.ext
  intro f
  have he : gramOperator T hT Q (timeMultiplier T hT (gramInversePath T Q c hc hQ) f) = f := by
    apply Lp.ext
    filter_upwards [gramOperator_ae T hT Q (timeMultiplier T hT (gramInversePath T Q c hc hQ) f),
      timeMultiplier_ae T hT (gramInversePath T Q c hc hQ) f] with t hg hb
    rw [hg, hb]
    exact gram_inverse_apply (Q (projIcc 0 T hT t)) c hc (hQ _) (f t)
  have hi := inverse_operator_apply (gramOperator T hT Q) c hc
    (gramOperator_coercive T hT Q c hQ) (timeMultiplier T hT (gramInversePath T Q c hc hQ) f)
  rw [he] at hi
  exact hi

/-- The lower frame bound controls the true operator inverse. -/
theorem gramSolver_norm (T : ℝ) (hT : 0 ≤ T)
    (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E)) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2) :
    ‖gramSolver T hT Q c hc hQ‖ ≤ c⁻¹ :=
  coerciveInverse_norm_le (gramOperator T hT Q) c hc (gramOperator_coercive T hT Q c hQ)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Actual smoothness of the time Gram operator follows from the coefficient path. -/
theorem gramOperator_contDiff (T : ℝ) (hT : 0 ≤ T)
    (Q : P → C(Icc (0 : ℝ) T, U →L[ℝ] E)) {n : ℕ∞ω} (hQ : ContDiff ℝ n Q) :
    ContDiff ℝ n (fun x => gramOperator T hT (Q x)) := by
  have hM := contDiff_timeMultiplier T hT Q hQ
  exact ((realAdjoint (U := TimeLp T U) (E := TimeLp T E)).contDiff.comp hM).clm_comp hM

/-- The actual Gram coefficient jets have a polynomial factorial multiplier constant. -/
theorem gramOperator_bound (T : ℝ) (hT : 0 ≤ T)
    (Q : P → C(Icc (0 : ℝ) T, U →L[ℝ] E)) (hQ : ContDiff ℝ ∞ Q)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C*majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => gramOperator T hT (Q y)) x‖ ≤
      (3*C^2)*majorant R 0 n := by
  let M := fun y => timeMultiplier T hT (Q y)
  have hM : ContDiff ℝ ∞ M := contDiff_timeMultiplier T hT Q hQ
  have hb := timeMultiplier_bound T hT Q hQ R C hR hC 0 hbQ
  have h := clm_comp_bound (fun y => (M y).adjoint) M
    ((realAdjoint (U := TimeLp T U) (E := TimeLp T E)).contDiff.comp hM) hM
    R C C hR hC hC 0 0 (adjoint_bound M hM R C hR hC 0 hb) hb n x
  have he : 3*C*C = 3*C^2 := by ring
  simp only [Nat.add_zero, he] at h
  convert h using 1
  rfl

end EulerTimeLpGramInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Uniform factorial estimates for the actual time Gram inverse

The lower frame bound and actual coefficient derivatives give the estimates
for the inverse appearing in the strong acceleration equation. No derivative
bounds on a pre-existing inverse are assumed.
-/

noncomputable section

open scoped ContDiff

namespace EulerTimeLpGramGevrey

open Set InnerProductSpace ContinuousLinearMap EulerTimeLp EulerVolterraConvolution
  EulerTimeLpGramInverse EulerHilbertCoerciveGevrey EulerHilbertCoerciveParameter
  EulerTransverseGramPath EulerGevrey

/-- A polynomial top constant for coefficient amplitude `3 C²` and forcing amplitude `D`. -/
def gramCost (c C D : ℝ) : ℝ := 1 + c⁻¹ * (3*C^2+D+1)

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Gram solve is the actual smoothly parameterized coercive solution. -/
theorem gramSolution_contDiff (T : ℝ) (hT : 0 ≤ T)
    (Q : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
    (f : P → TimeLp T U) {n : ℕ∞ω} (hQ : ContDiff ℝ n Q) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => gramSolver T hT (Q x) c hc (hLower x) (f x)) :=
  contDiff_coerciveSolution_variable (fun x => gramOperator T hT (Q x)) (fun _ => c)
    (fun _ => hc) (fun x => gramOperator_coercive T hT (Q x) c (hLower x)) f
    (gramOperator_contDiff T hT Q hQ) hf

/-- One factorial shift for the genuine Gram inverse, with an explicit polynomial radius condition. -/
theorem gramSolution_gevrey (T : ℝ) (hT : 0 ≤ T)
    (Q : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
    (hQ : ContDiff ℝ ∞ Q)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C*majorant Rc 0 n)
    (f : P → TimeLp T U) (hf : ContDiff ℝ ∞ f)
    (D R : ℝ) (hD : 0 ≤ D) (hR : 2*gramCost c C D*(Rc+1) ≤ R)
    (d : ℕ) (hbf : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => gramSolver T hT (Q y) c hc (hLower y) (f y)) x‖ ≤
      majorant R (d+1) n := by
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hM : 1 ≤ gramCost c C D := by
    unfold gramCost
    have : 0 ≤ c⁻¹*(3*C^2+D+1) := by positivity
    linarith
  have hMC : c⁻¹*(3*C^2) ≤ gramCost c C D := by
    unfold gramCost
    nlinarith
  have hMD : c⁻¹*D ≤ gramCost c C D := by
    unfold gramCost
    nlinarith [sq_nonneg C]
  have hb (j : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ (j+1) (fun z => gramOperator T hT (Q z)) y‖ ≤
        (3*C^2)*(Rc^(j+1)*((j+1).factorial : ℝ)^2) := by
    simpa only [majorant, Nat.add_zero] using gramOperator_bound T hT Q hQ Rc C hRc hC hbQ (j+1) y
  exact coerciveSolution_gevrey_amplitudes (fun y => gramOperator T hT (Q y)) (fun _ => c)
    (fun _ => hc) (fun y => gramOperator_coercive T hT (Q y) c (hLower y)) f
    (gramOperator_contDiff T hT Q hQ) hf c⁻¹ (3*C^2) D (gramCost c C D) Rc R
    (by positivity) hD hM hMC hMD hRc hR (fun _ => le_rfl) hb d hbf n x

/-- The same estimate applies to the explicit inverse-Gram multiplier in the strong equation. -/
theorem inverseGramMultiplier_gevrey (T : ℝ) (hT : 0 ≤ T)
    (Q : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
    (hQ : ContDiff ℝ ∞ Q)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C*majorant Rc 0 n)
    (f : P → TimeLp T U) (hf : ContDiff ℝ ∞ f)
    (D R : ℝ) (hD : 0 ≤ D) (hR : 2*gramCost c C D*(Rc+1) ≤ R)
    (d : ℕ) (hbf : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n
      (fun y => timeMultiplier T hT (gramInversePath T (Q y) c hc (hLower y)) (f y)) x‖ ≤
      majorant R (d+1) n := by
  have heq : (fun y => timeMultiplier T hT (gramInversePath T (Q y) c hc (hLower y)) (f y)) =
      fun y => gramSolver T hT (Q y) c hc (hLower y) (f y) := by
    funext y
    rw [gramSolver_eq_multiplier]
  rw [heq]
  exact gramSolution_gevrey T hT Q c hc hLower hQ Rc C hRc hC hbQ f hf D R hD hR d hbf n x

end EulerTimeLpGramGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Absorbing a fixed factorial shift into a coefficient radius

The factor `(n+1)²` costs only `4^n`. Thus the one-shift estimate for an actual
bounded inverse becomes a shift-zero coefficient estimate at a larger fixed
radius. The enlargement is independent of the derivative order.
-/

namespace EulerGevrey

/-- The elementary exponential bound needed for one fixed derivative shift. -/
theorem succ_le_two_pow_real (n : ℕ) : (n : ℝ)+1 ≤ (2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      nlinarith [show (0 : ℝ) ≤ n by positivity]

/-- One fixed factorial shift is a fixed radius enlargement for coefficients. -/
theorem majorant_one_le_radius_four (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    majorant R 1 n ≤ R*majorant (4*R) 0 n := by
  have hs : ((n : ℝ)+1)^2 ≤ (4 : ℝ)^n := by
    have h := (sq_le_sq₀ (by positivity) (by positivity)).2 (succ_le_two_pow_real n)
    calc
      ((n : ℝ)+1)^2 ≤ ((2 : ℝ)^n)^2 := h
      _ = (4 : ℝ)^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  calc
    majorant R 1 n = (R*(R^n*(n.factorial : ℝ)^2))*((n : ℝ)+1)^2 := by
      simp only [majorant, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    _ ≤ (R*(R^n*(n.factorial : ℝ)^2))*(4 : ℝ)^n :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = R*majorant (4*R) 0 n := by
      simp only [majorant, Nat.add_zero, mul_pow]
      ring

end EulerGevrey
end EulerChunkUnit

section EulerChunkUnit

/-! Actual factorial estimates for the uniformly bounded space-time Gram inverse. -/

noncomputable section

namespace EulerBoundedFieldGramInverse

open ContinuousLinearMap EulerBoundedFieldCalculus EulerTransverseGramInverse
  EulerOperatorGevreyCalculus EulerGevrey EulerTimeLpGramGevrey
open scoped BoundedContinuousFunction ContDiff

variable {α K P U E : Type*} [TopologicalSpace α] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] U)) := inferInstance

/-- The actual Gram field has the sharp fixed factorial product bound. -/
theorem gramPath_bound (Q : P → C(K,α →ᵇ U →L[ℝ] E)) (hQ : ContDiff ℝ ∞ Q)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C*majorant R 0 n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => gramPath (Q y)) x‖ ≤ (3*C^2)*majorant R 0 n := by
  have hAdj := (pathAdjointMap (α := α) (K := K) (U := U) (E := E)).contDiff.comp hQ
  have hAdjBound := contraction_bound (pathAdjointMap (α := α) (K := K) (U := U) (E := E))
    pathAdjointMap_norm Q hQ R C hR hC 0 hbQ
  have h := pathComposition_bound (fun y => pathAdjointMap (Q y)) Q hAdj hQ
    R C C hR hC hC 0 0 hAdjBound hbQ n x
  have he : 3*C*C = 3*C^2 := by ring
  have hfun : (fun y => gramPath (Q y)) = (fun y => pathCompositionMap (pathAdjointMap (Q y)) (Q y)) := rfl
  exact (congrArg (fun g : P → C(K,α →ᵇ U →L[ℝ] U) => ‖iteratedFDeriv ℝ n g x‖) hfun).trans_le
    (by simpa only [Nat.add_zero,he] using h)

private theorem cost_bounds (c C : ℝ) (hc : 0 < c) :
    1 ≤ gramCost c C 1 ∧ c⁻¹*(3*C^2) ≤ gramCost c C 1 ∧ c⁻¹ ≤ gramCost c C 1 := by
  have hi : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  unfold gramCost
  constructor
  · have h : 0 ≤ c⁻¹*(3*C^2+1+1) := by positivity
    linarith
  constructor <;> nlinarith [sq_nonneg C]

private local instance : NormedAddCommGroup C(K,α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ C(K,α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] U) →L[ℝ] C(K,α →ᵇ U →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] U) →L[ℝ] C(K,α →ᵇ U →L[ℝ] U)) := inferInstance

/-- The genuinely constructed inverse has one factorial shift in the uniform time-space norm. -/
theorem inversePath_gevrey (Q : P → C(K,α →ᵇ U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ y t x v, c*‖v‖^2 ≤ ‖Q y t x v‖^2)
    (hQ : ContDiff ℝ ∞ Q) (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C*majorant Rc 0 n)
    (R : ℝ) (hR : 2*gramCost c C 1*(Rc+1) ≤ R) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => inversePath c hc (Q y) (hLower y)) x‖ ≤ majorant R 1 n := by
  let B := fun y => gramPath (Q y)
  let V := fun y => inversePath c hc (Q y) (hLower y)
  let M := pathCompositionMap (α := α) (K := K) (U := U) (E := U) (F := U)
  let A := fun y => M (B y)
  let I := fun y => M (V y)
  let onePath : C(K,α →ᵇ U →L[ℝ] U) :=
    ⟨fun _ => BoundedContinuousFunction.const α (ContinuousLinearMap.id ℝ U),continuous_const⟩
  have hB : ContDiff ℝ ∞ B := gramPath_contDiff Q hQ
  have hV : ContDiff ℝ ∞ V := inversePath_contDiff c hc Q hLower hQ
  have hA : ContDiff ℝ ∞ A := M.contDiff.comp hB
  have hsolve (y : P) : A y (V y) = onePath := by
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro z
    apply ContinuousLinearMap.ext
    intro v
    exact gram_inverse_apply (Q y t z) c hc (hLower y t z) v
  have hleft (y : P) (p : C(K,α →ᵇ U →L[ℝ] U)) : I y (A y p) = p := by
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro z
    apply ContinuousLinearMap.ext
    intro v
    exact inverse_gram_apply (Q y t z) c hc (hLower y t z) (p t z v)
  have hI (y : P) : ‖I y‖ ≤ c⁻¹ := by
    have h := (M.le_opNorm (V y)).trans
      (mul_le_mul_of_nonneg_right pathCompositionMap_norm (norm_nonneg (V y)))
    exact (h.trans_eq (one_mul _)).trans (inversePath_norm c hc (Q y) (hLower y))
  have hAall := contraction_bound M pathCompositionMap_norm B hB Rc (3*C^2) hRc
    (by positivity) 0 (gramPath_bound Q hQ Rc C hRc hC hbQ)
  have hApos (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ (j+1) A y‖ ≤
      (3*C^2)*(Rc^(j+1)*((j+1).factorial : ℝ)^2) := by
    simpa only [majorant,Nat.add_zero] using hAall (j+1) y
  obtain ⟨hM,hMC,hMD⟩ := cost_bounds c C hc
  have hR0 : 0 ≤ R := by nlinarith
  have hone : ‖onePath‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ zero_le_one).2
    intro t
    apply (BoundedContinuousFunction.norm_le zero_le_one).2
    intro z
    exact norm_id_le
  exact EulerBoundedInverseGevrey.solution_gevrey A V (fun _ : P => onePath) hA hV contDiff_const
    hsolve I hleft c⁻¹ (3*C^2) 1 (gramCost c C 1) Rc R (by positivity) zero_le_one hM hMC
    (by simpa only [mul_one] using hMD) hRc hR hI hApos 0
    (const_bound onePath R 1 hR0 hone) n x

/-- A fixed coefficient radius absorbs the one inverse shift once, before recursive solves. -/
theorem inversePath_coefficient_bound (Q : P → C(K,α →ᵇ U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ y t x v, c*‖v‖^2 ≤ ‖Q y t x v‖^2)
    (hQ : ContDiff ℝ ∞ Q) (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C*majorant Rc 0 n)
    (R : ℝ) (hR0 : 0 ≤ R) (hR : 2*gramCost c C 1*(Rc+1) ≤ R) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => inversePath c hc (Q y) (hLower y)) x‖ ≤ R*majorant (4*R) 0 n :=
  (inversePath_gevrey Q c hc hLower hQ Rc C hRc hC hbQ R hR n x).trans
    (majorant_one_le_radius_four R hR0 n)

end EulerBoundedFieldGramInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Recovering the transverse normal residual

A residual annihilated by the adjoint of a frame spanning `m⊥` is exactly its
normal component. Applying this elementary Hilbert-space fact to the proved
projected coordinate equation gives the pressure coefficient in equation (11).
-/

noncomputable section

namespace EulerTransverseNormalResidual

open InnerProductSpace ContinuousLinearMap EulerTransverseGramInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The literal scalar normal component, with the source denominator `D_m`. -/
def normalCoefficient (m r : E) : ℝ := ⟪m, r⟫_ℝ / ‖m‖^2

/-- Orthogonality to the tangent hyperplane determines the normal component. -/
theorem eq_normal_of_tangent_orthogonal (m r : E) (hm : m ≠ 0)
    (hr : ∀ x : E, ⟪m, x⟫_ℝ = 0 → ⟪r, x⟫_ℝ = 0) :
    r = normalCoefficient m r • m := by
  let w := r - normalCoefficient m r • m
  have hn : ‖m‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  have hw : ⟪m, w⟫_ℝ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, normalCoefficient]
    field_simp
    ring
  have hz : w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪r - normalCoefficient m r • m, w⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, hr w hw, hw, mul_zero, sub_self]
  exact sub_eq_zero.mp hz

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [CompleteSpace U] [CompleteSpace E]

/-- A frame spanning the tangent hyperplane detects exactly the normal residual. -/
theorem eq_normal_of_adjoint_zero (Q : U →L[ℝ] E) (m r : E) (hm : m ≠ 0)
    (hRange : ∀ η, ⟪m, η⟫_ℝ = 0 → ∃ x : U, Q x = η)
    (hr : Q.adjoint r = 0) : r = normalCoefficient m r • m := by
  apply eq_normal_of_tangent_orthogonal m r hm
  intro η hη
  obtain ⟨x, rfl⟩ := hRange η hη
  rw [← adjoint_inner_left, hr, inner_zero_left]

/-- Equation (10), together with `Q_t = M Q`, gives the exact source pressure
coefficient and velocity equation (11). No pressure residual is assumed. -/
theorem physical_velocity_balance (Q Q₁ : U →L[ℝ] E) (M : E →L[ℝ] E)
    (m : E) (hm : m ≠ 0)
    (hTangent : ∀ x, ⟪m, Q x⟫_ℝ = 0)
    (hRange : ∀ η, ⟪m, η⟫_ℝ = 0 → ∃ x : U, Q x = η)
    (hflow : Q₁ = M.comp Q) (v a : U) (f : E)
    (heq : gram Q a = Q.adjoint (f - (2 : ℝ) • Q₁ v)) :
    (Q₁ v + Q a) + M (Q v) +
      ((⟪m, f⟫_ℝ - 2 * ⟪m, M (Q v)⟫_ℝ) / ‖m‖^2) • m = f := by
  let r := f - (Q₁ v + Q a) - M (Q v)
  have hQr : Q.adjoint r = 0 := by
    dsimp only [r]
    rw [hflow] at heq ⊢
    simp only [gram, comp_apply, map_sub, map_add, map_smul] at heq ⊢
    linear_combination (norm := module) -heq
  have hr := eq_normal_of_adjoint_zero Q m r hm hRange hQr
  have hco : normalCoefficient m r = (⟪m, f⟫_ℝ - 2 * ⟪m, M (Q v)⟫_ℝ) / ‖m‖^2 := by
    simp only [normalCoefficient, r, inner_sub_right, inner_add_right, hTangent,
      add_zero, hflow, comp_apply]
    ring
  rw [hco] at hr
  calc
    (Q₁ v + Q a) + M (Q v) +
        ((⟪m, f⟫_ℝ - 2 * ⟪m, M (Q v)⟫_ℝ) / ‖m‖^2) • m =
        (Q₁ v + Q a) + M (Q v) + r := by rw [hr]
    _ = f := by dsimp only [r]; abel

end EulerTransverseNormalResidual
end
end EulerChunkUnit


