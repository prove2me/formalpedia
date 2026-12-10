-- Prove2me | Definitions.hex_2a.hex_af.Def_EulerChunk3641_009dx
-- name    : EulerChunk3641_009dx
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T07:58:29.845284+00:00
-- url     : https://prove2.me/theorems/2aaf2b7c-e286-555f-a25c-f1a7eb555543
-- title:
--   Euler blowup chunk 009dx (#3641)
-- statement:
--   Chunk 009dx of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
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
import Definitions.hex_19.hex_bc.Def_EulerChunk3641_009d2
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


