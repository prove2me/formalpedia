-- Prove2me | Definitions.hex_76.hex_a3.Def_EulerChunk3641_014a2t2
-- name    : EulerChunk3641_014a2t2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:57:33.505034+00:00
-- url     : https://prove2.me/theorems/76a3088e-5158-5aeb-84ac-437a1f43768d
-- title:
--   EulerChunk3641_014a2t2
-- statement:
--   EulerChunk3641_014a2t2 is the next chunk in the Euler development, following the published EulerChunk3641_014a2t1 chunk. It continues the argument, importing only the published predecessor chunk.

import Definitions.hex_4f.hex_36.Def_EulerChunk3641_014a2t1

section EulerChunkUnit

/-!
# The actual affine-terminal inverse on the cylinder

The terminal coordinate below is an element of the genuine cylinder L²
space. The affine lift and its zero-endpoint correction are constructed by
the same coercive form as the forced history inverse. In particular, no
spatially constant nonzero vector is silently treated as L² data.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerTimeLp
  EulerVolterraConvolution EulerTimeH1FrameTransport EulerTerminalTimePrimitive
  EulerInitialTimePrimitive EulerTimeH1OperatorProduct EulerTransverseFixedEndpoint
  EulerTransverseEndpointParameter EulerTransverseEndpointCoordinates
  EulerTransverseGramInverse EulerTransverseForwardInverse
  EulerTransverseInitialCoordinates EulerTransverseInitialInverse

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (P : ℝ) [Fact (0 < P)] {T : ℝ} (D : Coefficients T U E)

/-- The genuine zero-trace correction to the affine terminal lift. -/
def endpointCorrection : CylinderL2 P U →L[ℝ]
    zeroTraceDerivatives (U := CylinderL2 P U) T D.time_pos.le :=
  fixedEndpointCorrection T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (affineTrial T D.time_pos.le (D.frame P) (D.frameDerivative P))

/-- The actual coordinate derivative in L² time. -/
def endpointSlope : CylinderL2 P U →L[ℝ] TimeLp T (CylinderL2 P U) :=
  coordinateSlope T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small

/-- The actual coordinate displacement with prescribed terminal trace. -/
def endpointDisplacement : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  (initialPrimitive T D.time_pos.le).comp (D.endpointSlope P)

/-- Bounded H¹ reconstruction of the stationary coordinate velocity. -/
def endpointCoordinate : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  continuousCoordinateVelocity T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small

/-- Its acceleration is the actual homogeneous right hand side. -/
def endpointAcceleration : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  (EulerContinuousTimeIntegral.multiplier
    (generator T (D.frame P) (D.frameDerivative P) D.lower D.lower_pos (D.frame_lower P))).comp
      (D.endpointCoordinate P)

/-- The physical history velocity, with a genuine L² terminal datum. -/
def endpointVelocity : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P E) :=
  (EulerContinuousTimeIntegral.multiplier (D.frame P)).comp (D.endpointCoordinate P)

/-- The product-rule expression for the actual physical time derivative. -/
def endpointDerivative : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P E) :=
  (EulerContinuousTimeIntegral.multiplier (D.frameDerivative P)).comp (D.endpointCoordinate P)+
    (EulerContinuousTimeIntegral.multiplier (D.frame P)).comp (D.endpointAcceleration P)

theorem endpointDisplacement_initial (Y : CylinderL2 P U) :
    D.endpointDisplacement P Y ⟨0,le_rfl,D.time_pos.le⟩ = 0 :=
  initialPrimitive_initial T D.time_pos.le _

theorem endpointDisplacement_terminal (Y : CylinderL2 P U) :
    D.endpointDisplacement P Y ⟨T,D.time_pos.le,le_rfl⟩ = Y := by
  have hr : initialTrace T D.time_pos.le
      (D.endpointCorrection P Y : TimeLp T (CylinderL2 P U)) = 0 :=
    (D.endpointCorrection P Y).property
  change initialPrimitive T D.time_pos.le
    (constantFieldOperator T D.time_pos.le (T⁻¹ • Y)-
      (D.endpointCorrection P Y : TimeLp T (CylinderL2 P U))) _ = Y
  rw [map_sub,ContinuousMap.sub_apply,initialPrimitive_constantFieldOperator,
    initialPrimitive_eq_terminal_sub,terminalPrimitive_terminal]
  change T • (T⁻¹ • Y)-(0-initialTrace T D.time_pos.le
    (D.endpointCorrection P Y : TimeLp T (CylinderL2 P U))) = Y
  rw [hr,sub_self,sub_zero,smul_smul,mul_inv_cancel₀ D.time_pos.ne',one_smul]

theorem endpointCoordinate_eq (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    D.endpointCoordinate P Y t =
      EulerTransverseEndpointVelocity.coordinateVelocityPath T D.time_pos.le
        (D.frame P) (D.frameDerivative P) D.lower D.lower_pos (D.frame_lower P) (D.hessian P)
        (fixedEndpointDerivative T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
          D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
          D.potential D.potential_nonneg (D.hessian_upper P) D.small
          (affineTrial T D.time_pos.le (D.frame P) (D.frameDerivative P)) Y) t :=
  EulerFixedEndpointStrong.continuousCoordinateVelocity_eq T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (D.frameSecond P) D.time_pos (D.frame_second_derivative P) (D.frame_equation P) Y t

/-- This reconstruction has the original L² coordinate derivative as its
almost-everywhere representative. -/
theorem endpointCoordinate_ae (Y : CylinderL2 P U) :
    (D.endpointSlope P Y : ℝ → CylinderL2 P U) =ᵐ[timeMeasure T]
      extendPath T D.time_pos.le (D.endpointCoordinate P Y) := by
  have ha := EulerFixedEndpointStrong.coordinateSlope_ae T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small D.time_pos Y
  filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with t ht hmem
  change D.endpointSlope P Y t = _ at ht
  rw [ht]
  change _ = D.endpointCoordinate P Y (projIcc 0 T D.time_pos.le t)
  rw [projIcc_of_mem D.time_pos.le hmem]
  exact (D.endpointCoordinate_eq P Y ⟨t,hmem⟩).symm

theorem endpointDisplacement_hasDerivWithinAt (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.endpointDisplacement P Y))
      (D.endpointCoordinate P Y t) (Icc (0 : ℝ) T) t := by
  have hd := EulerTimeH1ContinuousDerivative.hasDerivWithinAt_of_continuous_representative
    T D.time_pos.le (D.endpointSlope P Y) (D.endpointCoordinate P Y)
    (D.endpointCoordinate_ae P Y) (initialRealPrimitive T (D.endpointSlope P Y))
    (initialRealPrimitive_absolutelyContinuous T _)
    (initialRealPrimitive_hasDerivAt_ae T _) t
  apply hd.congr_of_mem _ t.property
  intro s hs
  change initialRealPrimitive T (D.endpointSlope P Y) (projIcc 0 T D.time_pos.le s) = _
  rw [projIcc_of_mem D.time_pos.le hs]

/-- Equation (10) holds throughout the closed time interval for the actual
affine-terminal solution. -/
theorem endpointCoordinate_hasDerivWithinAt (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.endpointCoordinate P Y))
      (D.endpointAcceleration P Y t) (Icc (0 : ℝ) T) t :=
  EulerFixedEndpointStrong.continuousCoordinateVelocity_hasDerivWithinAt_generator
    T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (D.frameSecond P) D.time_pos (D.frame_second_derivative P) (D.frame_equation P) Y t

theorem endpointVelocity_hasDerivWithinAt (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.endpointVelocity P Y))
      (D.endpointDerivative P Y t) (Icc (0 : ℝ) T) t := by
  have hd := (D.frame_derivative P t).clm_apply (D.endpointCoordinate_hasDerivWithinAt P Y t)
  change HasDerivWithinAt
    (fun s => extendPath (Y := CylinderL2 P U →L[ℝ] CylinderL2 P E) T D.time_pos.le (D.frame P) s
      (extendPath T D.time_pos.le (D.endpointCoordinate P Y) s))
    (D.frameDerivative P t (D.endpointCoordinate P Y t)+
      D.frame P t (D.endpointAcceleration P Y t)) (Icc (0 : ℝ) T) t
  simpa only [extendPath,projIcc_of_mem D.time_pos.le t.property] using hd

/-- The literal homogeneous projected equation, with no prescribed solution
or strong derivative among the data. -/
theorem endpoint_projected_equation (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    gram (D.frame P t) (D.endpointAcceleration P Y t) =
      (D.frame P t).adjoint (-(2 : ℝ) • D.frameDerivative P t (D.endpointCoordinate P Y t)) := by
  change gram (D.frame P t) ((-2 : ℝ) • gramInverse (D.frame P t) D.lower D.lower_pos
    (D.frame_lower P t) ((D.frame P t).adjoint
      (D.frameDerivative P t (D.endpointCoordinate P Y t)))) = _
  rw [map_smul,gram_inverse_apply,map_smul]

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The literal homogeneous physical equation for the constructed nonzero-
terminal cylinder history. Pointwise tangency and the normal residual are
deduced from the actual frame range; there is no single L² normal vector.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTransverseGramInverse EulerTransverseNormalResidual EulerBoundedFieldCalculus
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E) (Y : CylinderL2 P U)

theorem endpoint_coordinate_equation_ae (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂liftMeasure P,
      gram (D.Q t x.1) (D.endpointAcceleration P Y t x) =
        (D.Q t x.1).adjoint ((-2 : ℝ) • D.Q₁ t x.1 (D.endpointCoordinate P Y t x)) := by
  let v := D.endpointCoordinate P Y t
  let a := D.endpointAcceleration P Y t
  let r := (-2 : ℝ) • fullOperatorMap P (D.Q₁ t) v
  have he : (fullOperatorMap P (D.Q t)).adjoint (fullOperatorMap P (D.Q t) a) =
      (fullOperatorMap P (D.Q t)).adjoint r := D.endpoint_projected_equation P Y t
  rw [fullOperatorMap_adjoint] at he
  filter_upwards [
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (adjointMap (D.Q t)))
      (fullOperatorMap P (D.Q t) a),
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.Q t)) a,
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (adjointMap (D.Q t))) r,
    Lp.coeFn_smul (-2 : ℝ) (fullOperatorMap P (D.Q₁ t) v),
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.Q₁ t)) v]
    with x hl hq hr hs hq₁
  have hp := congrArg (fun w : CylinderL2 P U => w x) he
  change fullOperatorMap P (adjointMap (D.Q t)) (fullOperatorMap P (D.Q t) a) x =
    fullOperatorMap P (adjointMap (D.Q t)) r x at hp
  change fullOperatorMap P (adjointMap (D.Q t)) (fullOperatorMap P (D.Q t) a) x =
    (D.Q t x.1).adjoint (fullOperatorMap P (D.Q t) a x) at hl
  change fullOperatorMap P (D.Q t) a x = D.Q t x.1 (a x) at hq
  change fullOperatorMap P (adjointMap (D.Q t)) r x = (D.Q t x.1).adjoint (r x) at hr
  change r x = (-2 : ℝ) • (fullOperatorMap P (D.Q₁ t) v x) at hs
  change fullOperatorMap P (D.Q₁ t) v x = D.Q₁ t x.1 (v x) at hq₁
  rw [hl,hq,hr,hs,hq₁] at hp
  exact hp

theorem endpointVelocity_ae (t : Icc (0 : ℝ) T) :
    D.endpointVelocity P Y t =ᵐ[liftMeasure P] fun x =>
      D.Q t x.1 (D.endpointCoordinate P Y t x) :=
  EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.Q t)) _

theorem endpointDerivative_ae (t : Icc (0 : ℝ) T) :
    D.endpointDerivative P Y t =ᵐ[liftMeasure P] fun x =>
      D.Q₁ t x.1 (D.endpointCoordinate P Y t x)+D.Q t x.1 (D.endpointAcceleration P Y t x) := by
  let v := D.endpointCoordinate P Y t
  let a := D.endpointAcceleration P Y t
  filter_upwards [
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.Q₁ t)) v,
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.Q t)) a,
    Lp.coeFn_add (fullOperatorMap P (D.Q₁ t) v) (fullOperatorMap P (D.Q t) a)] with x h₁ h₂ hs
  exact hs.trans (congrArg₂ (·+·) h₁ h₂)

theorem endpoint_physical_balance_ae
    (M : Icc (0 : ℝ) T → Space → E →L[ℝ] E) (m : Icc (0 : ℝ) T → Space → E)
    (hm : ∀ t x, m t x ≠ 0)
    (hTangent : ∀ t x v, ⟪m t x,D.Q t x v⟫_ℝ = 0)
    (hRange : ∀ t x η, ⟪m t x,η⟫_ℝ = 0 → ∃ v, D.Q t x v = η)
    (hFlow : ∀ t x, D.Q₁ t x = (M t x).comp (D.Q t x))
    (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂liftMeasure P,
      D.endpointDerivative P Y t x+M t x.1 (D.endpointVelocity P Y t x)+
        (-(2*⟪m t x.1,M t x.1 (D.endpointVelocity P Y t x)⟫_ℝ)/‖m t x.1‖^2) • m t x.1 = 0 := by
  filter_upwards [D.endpoint_coordinate_equation_ae P Y t,D.endpointVelocity_ae P Y t,
    D.endpointDerivative_ae P Y t] with x he hv hd
  rw [hv,hd]
  have h := physical_velocity_balance (D.Q t x.1) (D.Q₁ t x.1) (M t x.1) (m t x.1)
    (hm t x.1) (hTangent t x.1) (hRange t x.1) (hFlow t x.1)
    (D.endpointCoordinate P Y t x) (D.endpointAcceleration P Y t x) (0 : E)
    (by simpa only [zero_sub,neg_smul] using he)
  simpa only [inner_zero_right,zero_sub] using h

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Integration by parts for an actual H¹ representative against zero-endpoint
tests. The identity follows from the proved primitive representation and
does not posit a weak derivative as an additional assumption.
-/

noncomputable section

namespace EulerTimeH1WeakPairing

open Set MeasureTheory InnerProductSpace EulerTimeLp EulerTerminalTimePrimitive
  EulerVolterraConvolution EulerTimeWeakDerivative EulerTimeH1PointwiseBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem inner_zero_trace (T : ℝ) (hT : 0 ≤ T) (p q : TimeLp T E)
    (η : ℝ → E) (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hp : (p : ℝ → E) =ᵐ[timeMeasure T] η)
    (hder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (q t) t)
    (v : TimeLp T E) (hv : initialTrace T hT v = 0) :
    ⟪p,v⟫_ℝ = -⟪q,primitiveTimeLp T hT v⟫_ℝ := by
  have he : p = primitiveTimeLp T hT q+constantField T hT (η T) := by
    apply Lp.ext
    filter_upwards [hp,primitiveTimeLp_ae T hT q,constantField_ae T hT (η T),
      Lp.coeFn_add (primitiveTimeLp T hT q) (constantField T hT (η T)),
      ae_restrict_mem measurableSet_Icc] with t hpt hqt hct hat hmem
    rw [hpt,hat,Pi.add_apply,hqt,hct]
    exact eq_primitive_add_terminal T hT q η hη hder t hmem
  rw [he,inner_add_left,primitive_inner_zero_trace T hT q v hv,
    constantField_inner,hv,inner_zero_right,neg_zero,add_zero]

/-- A continuous derivative on the closed interval gives the exact weak
pairing of the corresponding genuine time L² elements. -/
theorem pathLp_inner_zero_trace (T : ℝ) (hT : 0 ≤ T)
    (p q : C(Icc (0 : ℝ) T,E))
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)
    (v : TimeLp T E) (hv : initialTrace T hT v = 0) :
    ⟪pathLp T hT p,v⟫_ℝ = -⟪pathLp T hT q,primitiveTimeLp T hT v⟫_ℝ := by
  have hac : AbsolutelyContinuousOnInterval (extendPath T hT p) 0 T := by
    have hl : LipschitzOnWith ‖q‖₊ (extendPath T hT p) (Icc (0 : ℝ) T) := by
      apply (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := extendPath T hT q)
      · intro t ht
        simpa only [extendPath,projIcc_of_mem hT ht] using hd ⟨t,ht⟩
      · intro t ht
        exact q.norm_coe_le_norm (projIcc 0 T hT t)
    exact (show LipschitzOnWith ‖q‖₊ (extendPath T hT p) (uIcc (0 : ℝ) T) by
      simpa only [uIcc_of_le hT] using hl).absolutelyContinuousOnInterval
  apply inner_zero_trace T hT (pathLp T hT p) (pathLp T hT q)
    (extendPath T hT p) hac (pathLp_ae T hT p) _ v hv
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem,pathLp_ae T hT q] with t ht hq
  have hti : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le,ht.2.le⟩
  rw [hq]
  simpa only [extendPath,projIcc_of_mem hT hti] using
    (hd ⟨t,hti⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end EulerTimeH1WeakPairing
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The affine endpoint correction as an actual forced Dirichlet solve

For the affine coordinate lift `t Y / T`, the Jacobi identity cancels the
potential term. Its variational correction is exactly the already
constructed zero-endpoint inverse applied to `2 Q₁(t) (Y/T)`.
-/

noncomputable section

namespace EulerFixedEndpointForcing

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
  EulerTimeLp EulerTerminalTimePrimitive EulerInitialTimePrimitive
  EulerVolterraConvolution EulerTimeH1OperatorProduct EulerTimeH1FrameTransport
  EulerTransverseEndpointEnergy EulerTransverseFixedEndpoint
  EulerTransverseFixedSpaceInverse EulerTransverseEndpointParameter
  EulerTransverseEndpointCoordinates EulerContinuousTimeIntegral
  EulerTimeH1WeakPairing

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ Q₂ : C(Icc (0 : ℝ) T,U →L[ℝ] E))
  (H : C(Icc (0 : ℝ) T,E →L[ℝ] E))

omit [CompleteSpace U] [CompleteSpace E] in
def affineVelocity (Y : U) : C(Icc (0 : ℝ) T,E) :=
  ⟨fun t => Q₁ t ((t : ℝ) • (T⁻¹ • Y))+Q t (T⁻¹ • Y),
    (Q₁.continuous.clm_apply (continuous_subtype_val.smul continuous_const)).add
      (Q.continuous.clm_apply continuous_const)⟩

omit [CompleteSpace U] [CompleteSpace E] in
def affineAcceleration (Y : U) : C(Icc (0 : ℝ) T,E) :=
  ⟨fun t => Q₂ t ((t : ℝ) • (T⁻¹ • Y))+(2 : ℝ) • Q₁ t (T⁻¹ • Y),
    (Q₂.continuous.clm_apply (continuous_subtype_val.smul continuous_const)).add
      ((Q₁.continuous.clm_apply continuous_const).const_smul (2 : ℝ))⟩

omit [CompleteSpace U] [CompleteSpace E] in
/-- The genuine affine forcing, as a bounded linear function of terminal data. -/
def affineForcing : U →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  (2 : ℝ) • (multiplier Q₁).comp
    ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)).comp (T⁻¹ • ContinuousLinearMap.id ℝ U))

omit [CompleteSpace E] in
theorem affineTrial_eq_pathLp (Y : U) :
    affineTrial T hT Q Q₁ Y = pathLp T hT (affineVelocity T Q Q₁ Y) := by
  apply Lp.ext
  filter_upwards [initialProductDerivative_ae T hT Q Q₁
      (constantFieldOperator T hT (T⁻¹ • Y)),constantFieldOperator_ae T hT (T⁻¹ • Y),
    pathLp_ae T hT (affineVelocity T Q Q₁ Y),ae_restrict_mem measurableSet_Icc]
      with t hd hc hp hm
  have hi := initialPrimitive_constantFieldOperator T hT (T⁻¹ • Y) ⟨t,hm⟩
  change initialRealPrimitive T (constantFieldOperator T hT (T⁻¹ • Y)) t = t • (T⁻¹ • Y) at hi
  change initialProductDerivative T hT Q Q₁ (constantFieldOperator T hT (T⁻¹ • Y)) t = _
  rw [hd,hp,hc,hi]
  simp only [extendPath,projIcc_of_mem hT hm]
  rfl

variable (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))

include hd hd₁ in
omit [CompleteSpace U] [CompleteSpace E] in
theorem affineVelocity_hasDerivWithinAt (Y : U) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (affineVelocity T Q Q₁ Y))
      (affineAcceleration T Q₁ Q₂ Y t) (Icc (0 : ℝ) T) t := by
  have hlin : HasDerivWithinAt (fun s : ℝ => s • (T⁻¹ • Y)) (T⁻¹ • Y)
      (Icc (0 : ℝ) T) t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (t : ℝ)).smul_const (T⁻¹ • Y)).hasDerivWithinAt
  have h := ((hd₁ t).clm_apply hlin).add
    ((hd t).clm_apply (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) (T⁻¹ • Y)))
  have he : Q₂ t ((t : ℝ) • (T⁻¹ • Y))+extendPath T hT Q₁ t (T⁻¹ • Y)+
      (Q₁ t (T⁻¹ • Y)+extendPath T hT Q t 0) = affineAcceleration T Q₁ Q₂ Y t := by
    simp only [extendPath,projIcc_of_mem hT t.property,map_zero,add_zero]
    change Q₂ t ((t : ℝ) • (T⁻¹ • Y))+Q₁ t (T⁻¹ • Y)+Q₁ t (T⁻¹ • Y) =
      Q₂ t ((t : ℝ) • (T⁻¹ • Y))+(2 : ℝ) • Q₁ t (T⁻¹ • Y)
    module
  apply (h.congr_deriv he).congr_of_mem _ t.property
  intro s hs
  simp only [Pi.add_apply,extendPath,projIcc_of_mem hT hs]
  rfl

include hd hframe in
theorem affineAcceleration_add_potential (Y : U) :
    pathLp T hT (affineAcceleration T Q₁ Q₂ Y)+
      timeMultiplier T hT H (initialPrimitiveTimeLp T hT (affineTrial T hT Q Q₁ Y)) =
        pathLp T hT (affineForcing T Q₁ Y) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (pathLp T hT (affineAcceleration T Q₁ Q₂ Y))
      (timeMultiplier T hT H (initialPrimitiveTimeLp T hT (affineTrial T hT Q Q₁ Y))),
    pathLp_ae T hT (affineAcceleration T Q₁ Q₂ Y),
    timeMultiplier_ae T hT H (initialPrimitiveTimeLp T hT (affineTrial T hT Q Q₁ Y)),
    initialPrimitiveTimeLp_ae T hT (affineTrial T hT Q Q₁ Y),
    pathLp_ae T hT (affineForcing T Q₁ Y),ae_restrict_mem measurableSet_Icc]
      with t ha hq hH hi hf hm
  have hp := affineTrial_primitive T hT Q Q₁ hd Y ⟨t,hm⟩
  change initialRealPrimitive T (affineTrial T hT Q Q₁ Y) t = Q ⟨t,hm⟩ ((t/T) • Y) at hp
  rw [ha,Pi.add_apply,hq,hH,hi,hf,hp]
  simp only [extendPath,projIcc_of_mem hT hm]
  change Q₂ ⟨t,hm⟩ (t • (T⁻¹ • Y))+(2 : ℝ) • Q₁ ⟨t,hm⟩ (T⁻¹ • Y)+
    H ⟨t,hm⟩ (Q ⟨t,hm⟩ ((t/T) • Y)) = (2 : ℝ) • Q₁ ⟨t,hm⟩ (T⁻¹ • Y)
  rw [hframe]
  simp only [neg_apply,comp_apply,div_eq_mul_inv,smul_smul]
  module

include hd hd₁ hframe in
/-- The exact affine energy pairing, obtained by genuine integration by parts. -/
theorem affine_energy_pairing (Y : U) (v : zeroTraceDerivatives (U := U) T hT) :
    ⟪energyOperator T hT H (affineTrial T hT Q Q₁ Y),fixedFrameDerivative T hT Q Q₁ v⟫_ℝ =
      -⟪pathLp T hT (affineForcing T Q₁ Y),fixedFramePrimitive T hT Q Q₁ v⟫_ℝ := by
  have hv := fixedFrameDerivative_trace_zero T hT Q Q₁ hd v
  have hw : ⟪affineTrial T hT Q Q₁ Y,fixedFrameDerivative T hT Q Q₁ v⟫_ℝ =
      -⟪pathLp T hT (affineAcceleration T Q₁ Q₂ Y),
        primitiveTimeLp T hT (fixedFrameDerivative T hT Q Q₁ v)⟫_ℝ := by
    rw [affineTrial_eq_pathLp]
    exact pathLp_inner_zero_trace T hT _ _
      (affineVelocity_hasDerivWithinAt T hT Q Q₁ Q₂ hd hd₁ Y) _ hv
  have he := congrArg (fun w : TimeLp T E =>
    ⟪w,primitiveTimeLp T hT (fixedFrameDerivative T hT Q Q₁ v)⟫_ℝ)
      (affineAcceleration_add_potential T hT Q Q₁ Q₂ H hd hframe Y)
  rw [inner_add_left] at he
  rw [energyOperator_inner,initialPrimitiveTimeLp_eq_primitive_of_trace_zero T hT _ hv,hw]
  change _ = -⟪pathLp T hT (affineForcing T Q₁ Y),
    primitiveTimeLp T hT (fixedFrameDerivative T hT Q Q₁ v)⟫_ℝ
  linarith only [he]

variable (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t v, ⟪H t v,v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2) ≤ 1/2)

include hd₁ hframe in
/-- The stationary affine correction is exactly the forced inverse applied
to the explicit source `2 Q₁ Y/T`; no new inverse is assumed. -/
theorem correction_eq_forced (Y : U) :
    fixedEndpointCorrection T hT Q Q₁ H c hc hQ hd K hK hH hsmall
      (affineTrial T hT Q Q₁) Y =
    fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall
      (pathLp T hT (affineForcing T Q₁ Y)) := by
  apply fixedFrameSolver_unique T hT Q Q₁ H c hc hQ hd K hK hH hsmall
  intro v
  have he := fixedEndpointCorrection_equation T hT Q Q₁ H c hc hQ hd K hK hH hsmall
    (affineTrial T hT Q Q₁) Y v
  rw [fixedFrame_energy T hT Q Q₁ H hd,fixedFrameOperator_inner] at he
  exact he.trans (affine_energy_pairing T hT Q Q₁ Q₂ H hd hd₁ hframe Y v)

end EulerFixedEndpointForcing
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The actual cylinder endpoint inverse is affine data minus the genuine
zero-endpoint inverse of its explicit forcing. These identities transfer
the already proved support, translation and same-radius estimates to the
nonzero-terminal construction.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerTimeLp
  EulerVolterraConvolution EulerTimeH1FrameTransport EulerTerminalTimePrimitive
  EulerInitialTimePrimitive EulerTransverseFixedEndpoint
  EulerTransverseEndpointParameter EulerTransverseEndpointCoordinates
  EulerFixedEndpointForcing EulerContinuousTimeIntegral

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (P : ℝ) [Fact (0 < P)] {T : ℝ} (D : Coefficients T U E)

/-- The exact forcing of the affine endpoint correction. -/
def endpointForcing : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P E) :=
  affineForcing T (D.frameDerivative P)

omit [CompleteSpace U] [CompleteSpace E] in
theorem endpointForcing_apply (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    D.endpointForcing P Y t = (2 : ℝ) • D.frameDerivative P t (T⁻¹ • Y) := rfl

/-- Equality of the genuinely constructed corrections, not a new solution assumption. -/
theorem endpointCorrection_eq_forced (Y : CylinderL2 P U) :
    D.endpointCorrection P Y = D.coordinateSolver P (pathLp T D.time_pos.le (D.endpointForcing P Y)) :=
  correction_eq_forced T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.frameSecond P)
    (D.hessian P) (D.frame_derivative P) (D.frame_second_derivative P) (D.frame_equation P)
    D.lower D.lower_pos (D.frame_lower P) D.potential D.potential_nonneg
    (D.hessian_upper P) D.small Y

theorem endpointSlope_eq_const_sub (Y : CylinderL2 P U) :
    D.endpointSlope P Y = constantFieldOperator T D.time_pos.le (T⁻¹ • Y)-
      D.velocityLp P (pathLp T D.time_pos.le (D.endpointForcing P Y)) := by
  change constantFieldOperator T D.time_pos.le (T⁻¹ • Y)-
    (D.endpointCorrection P Y : TimeLp T (CylinderL2 P U)) = _
  rw [D.endpointCorrection_eq_forced P Y]
  rfl

theorem endpointDisplacement_eq_affine_sub (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    D.endpointDisplacement P Y t = (t : ℝ) • (T⁻¹ • Y)-
      D.displacementPath P (pathLp T D.time_pos.le (D.endpointForcing P Y)) t := by
  have hz : initialTrace T D.time_pos.le
      (D.velocityLp P (pathLp T D.time_pos.le (D.endpointForcing P Y))) = 0 :=
    (D.coordinateSolver P (pathLp T D.time_pos.le (D.endpointForcing P Y))).property
  change initialPrimitive T D.time_pos.le (D.endpointSlope P Y) t = _
  rw [D.endpointSlope_eq_const_sub P Y,map_sub,ContinuousMap.sub_apply,
    initialPrimitive_constantFieldOperator,initialPrimitive_eq_terminal_sub,
    hz,sub_zero]
  rfl

/-- Equality in continuous time follows from the true displacement
derivative, including the endpoint derivatives. -/
theorem endpointCoordinate_eq_const_sub (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    D.endpointCoordinate P Y t = T⁻¹ • Y-
      D.velocityPath P (pathLp T D.time_pos.le (D.endpointForcing P Y)) t := by
  have hc : HasDerivWithinAt (fun s : ℝ => s • (T⁻¹ • Y)) (T⁻¹ • Y)
      (Icc (0 : ℝ) T) t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (t : ℝ)).smul_const (T⁻¹ • Y)).hasDerivWithinAt
  have hh := hc.sub (D.displacement_hasDerivWithinAt P (D.endpointForcing P Y) t)
  have he : HasDerivWithinAt (extendPath T D.time_pos.le (D.endpointDisplacement P Y))
      (T⁻¹ • Y-D.velocityPath P (pathLp T D.time_pos.le (D.endpointForcing P Y)) t)
      (Icc (0 : ℝ) T) t := by
    apply hh.congr_of_mem _ t.property
    intro s hs
    simpa only [Pi.sub_apply,extendPath,projIcc_of_mem D.time_pos.le hs] using
      D.endpointDisplacement_eq_affine_sub P Y ⟨s,hs⟩
  exact ((D.endpointDisplacement_hasDerivWithinAt P Y t).derivWithin
    ((uniqueDiffOn_Icc D.time_pos) _ t.property)).symm.trans
      (he.derivWithin ((uniqueDiffOn_Icc D.time_pos) _ t.property))

theorem endpointCoordinate_eq_forced (Y : CylinderL2 P U) :
    D.endpointCoordinate P Y = ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y)-
      D.velocityPath P (pathLp T D.time_pos.le (D.endpointForcing P Y)) := by
  apply ContinuousMap.ext
  intro t
  exact D.endpointCoordinate_eq_const_sub P Y t

theorem endpointAcceleration_eq_forced (Y : CylinderL2 P U) :
    D.endpointAcceleration P Y = -D.accelerationPath P (D.endpointForcing P Y) := by
  apply ContinuousMap.ext
  intro t
  have hh := (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) (T⁻¹ • Y)).sub
    (D.velocity_hasDerivWithinAt P (D.endpointForcing P Y) t)
  have he : HasDerivWithinAt (extendPath T D.time_pos.le (D.endpointCoordinate P Y))
      (-D.accelerationPath P (D.endpointForcing P Y) t) (Icc (0 : ℝ) T) t := by
    apply (hh.congr_deriv (zero_sub _)).congr_of_mem _ t.property
    intro s hs
    simpa only [Pi.sub_apply,extendPath,projIcc_of_mem D.time_pos.le hs] using
      D.endpointCoordinate_eq_const_sub P Y ⟨s,hs⟩
  exact ((D.endpointCoordinate_hasDerivWithinAt P Y t).derivWithin
    ((uniqueDiffOn_Icc D.time_pos) _ t.property)).symm.trans
      (he.derivWithin ((uniqueDiffOn_Icc D.time_pos) _ t.property))

theorem endpointVelocity_eq_forced (Y : CylinderL2 P U) :
    D.endpointVelocity P Y =
      multiplier (D.frame P) (ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y))-
        D.physicalVelocity P (D.endpointForcing P Y) := by
  apply ContinuousMap.ext
  intro t
  change D.frame P t (D.endpointCoordinate P Y t) =
    D.frame P t (T⁻¹ • Y)-D.frame P t
      (D.velocityPath P (pathLp T D.time_pos.le (D.endpointForcing P Y)) t)
  rw [D.endpointCoordinate_eq_const_sub P Y t,map_sub]

theorem endpointDerivative_eq_forced (Y : CylinderL2 P U) :
    D.endpointDerivative P Y =
      multiplier (D.frameDerivative P) (ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y))-
        D.physicalDerivative P (D.endpointForcing P Y) := by
  apply ContinuousMap.ext
  intro t
  change D.frameDerivative P t (D.endpointCoordinate P Y t)+D.frame P t (D.endpointAcceleration P Y t) =
    D.frameDerivative P t (T⁻¹ • Y)-(D.frameDerivative P t
      (D.velocityPath P (pathLp T D.time_pos.le (D.endpointForcing P Y)) t)+
        D.frame P t (D.accelerationPath P (D.endpointForcing P Y) t))
  rw [D.endpointCoordinate_eq_const_sub P Y t,D.endpointAcceleration_eq_forced P Y,
    ContinuousMap.neg_apply,map_sub,map_neg]
  abel

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit


