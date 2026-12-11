-- Prove2me | Definitions.hex_67.hex_1a.Def_EulerChunk3641_014fa2u
-- name    : EulerChunk3641_014fa2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:08:56.816309+00:00
-- url     : https://prove2.me/theorems/671aeec0-7088-56f5-9f4f-9a00f0cf6a0b
-- title:
--   EulerChunk3641_014fa2u
-- statement:
--   EulerChunk3641_014fa2u is a chunk in the Euler development, following the published EulerChunk3641_014eb2u chunk. It continues the Euler argument, importing only that published predecessor chunk.

import Definitions.hex_6d.hex_b7.Def_EulerChunk3641_014eb2u

section EulerChunkUnit

/-! Canonical raw fields for the actual terminal-history/forward primary
solution, with genuine time derivative, support, mean and tangent constraints. -/

noncomputable section

namespace EulerTransversePacketPrimary

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerCylinderSmoothOrbit EulerCylinderScalarPrimitive EulerCylinderAngleAverage
  EulerPacketProfileRecursion EulerTransversePacketProvider EulerPacketCylinderField
  EulerMetricTransport EulerCylinderFieldReflection
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

def vector : VectorField := fun z =>
  pointField P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def vectorDerivative : VectorField := fun z =>
  pointField P (derivativePath τ hτ hτT B Y) (derivativePath_orbit τ hτ hτT B Y)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def scalar : ScalarField := fun z =>
  scalarPointField P (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def vectorField : Field P D.T (vector τ hτ hτT B Y) where
  path := velocityPath τ hτ hτT B Y
  orbit := velocityPath_orbit τ hτ hτT B Y
  raw_eq t x θ := by simp only [vector,Data.clamp_coe]

def vectorDerivativeField : Field P D.T (vectorDerivative τ hτ hτT B Y) where
  path := derivativePath τ hτ hτT B Y
  orbit := derivativePath_orbit τ hτ hτT B Y
  raw_eq t x θ := by simp only [vectorDerivative,Data.clamp_coe]

theorem vectorField_time : TimeDerivative D.T_pos.le (vectorField τ hτ hτT B Y)
    (vectorDerivativeField τ hτ hτT B Y) := velocityPath_time τ hτ hτT B Y

theorem vector_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    HasDerivWithinAt (fun s => vector τ hτ hτT B Y (s,(x,θ)))
      (vectorDerivative τ hτ hτT B Y (t,(x,θ))) (Icc (0 : ℝ) D.T) t :=
  (vectorField τ hτ hτT B Y).raw_hasDerivWithinAt D.T_pos.le
    (vectorDerivativeField τ hτ hτT B Y) (vectorField_time τ hτ hτT B Y) t x θ

theorem scalar_eq_pointField (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    scalar τ hτ hτT B Y (t,(x,θ)) =
      scalarPointField P (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y)
        t (x,(θ : AddCircle P)) := by simp only [scalar,Data.clamp_coe]

def scalarGradientField : Field P D.T (pressureGradient (scalar τ hτ hτT B Y)) :=
  EulerPacketCylinderField.scalarGradientField (scalar τ hτ hτT B Y)
    (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y)
    (scalar_eq_pointField τ hτ hτT B Y)

theorem scalar_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Space × ℝ => scalar τ hτ hτT B Y (t,y)) :=
  coverField_contDiff P _ (scalarPointField_smooth P (pressurePath τ hτ hτT B Y)
    (pressurePath_orbit τ hτ hτT B Y) (D.clamp t))

theorem vector_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    vector τ hτ hτT B Y (t,(x,θ)) = 0 := by
  change pointField P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y)
    (D.clamp t) (x,(θ : AddCircle P)) = 0
  rw [pointField_eq_representative]
  exact representative_zero_outside P D.support D.support_measurable D.support_compact.isClosed
    _ _ (velocityPath_supported τ hτ hτT B Y (D.clamp t)) (x,(θ : AddCircle P)) hx

theorem vectorDerivative_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    vectorDerivative τ hτ hτT B Y (t,(x,θ)) = 0 := by
  change pointField P (derivativePath τ hτ hτT B Y) (derivativePath_orbit τ hτ hτT B Y)
    (D.clamp t) (x,(θ : AddCircle P)) = 0
  rw [pointField_eq_representative]
  exact representative_zero_outside P D.support D.support_measurable D.support_compact.isClosed
    _ _ (derivativePath_supported τ hτ hτT B Y (D.clamp t)) (x,(θ : AddCircle P)) hx

theorem vector_mean_zero (t : ℝ) (x : Space) :
    (∫ θ in (0 : ℝ)..P, vector τ hτ hτT B Y (t,(x,θ))) = 0 :=
  (pointField_mean_zero_iff P (velocityPath τ hτ hτT B Y)
    (velocityPath_orbit τ hτ hτT B Y) (D.clamp t)).mp
      (velocityPath_mean_zero τ hτ hτT B Y (D.clamp t)) x

theorem vector_periodic (t : ℝ) (x : Space) :
    Function.Periodic (fun θ => vector τ hτ hτT B Y (t,(x,θ))) P := by
  intro θ
  simp only [vector,AddCircle.coe_add_period]

theorem scalar_periodic (t : ℝ) (x : Space) :
    Function.Periodic (fun θ => scalar τ hτ hτT B Y (t,(x,θ))) P := by
  intro θ
  simp only [scalar,AddCircle.coe_add_period]

theorem vector_tangent (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    ⟪D.normalField (t,(x,θ)),vector τ hτ hτT B Y (t,(x,θ))⟫_ℝ = 0 := by
  have hae : (fun z : LiftDomain P => ⟪D.normal.field t z.1,
      pointField P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t z⟫_ℝ)
      =ᵐ[liftMeasure P] (fun _ => (0 : ℝ)) := by
    filter_upwards [tangent_ae τ hτ hτT B Y t,
      pointField_ae P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t]
      with z hz hv
    rwa [hv] at hz
  have hm : Continuous (fun z : LiftDomain P => D.normal.field t z.1) :=
    (D.normal.field t).continuous.comp continuous_fst
  have hv := smoothField_continuous P _
    (pointField_smooth P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t)
  have he := congrFun (Measure.eq_of_ae_eq hae (hm.inner hv) continuous_const) (x,(θ : AddCircle P))
  simpa only [vector,Data.normalField,Data.clamp_coe] using he

variable (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hY : reflection P (Y.value : CylinderL2 P U) = -(Y.value : CylinderL2 P U))

include hSym hF hM hH hY

theorem vector_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    vector τ hτ hτT B Y (t,(-x,-θ)) = -vector τ hτ hτT B Y (t,(x,θ)) :=
  (vectorField τ hτ hτT B Y).raw_odd_of_reflection_neg t
    (velocityPath_reflection_neg τ hτ hτT B Y hSym hF hM hH hY t) x θ

theorem vectorDerivative_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    vectorDerivative τ hτ hτT B Y (t,(-x,-θ)) = -vectorDerivative τ hτ hτT B Y (t,(x,θ)) :=
  (vectorDerivativeField τ hτ hτT B Y).raw_odd_of_reflection_neg t
    (derivativePath_reflection_neg τ hτ hτT B Y hSym hF hM hH hY t) x θ

end EulerTransversePacketPrimary
end
end EulerChunkUnit

section EulerChunkUnit

/-! The normalized scalar angular primitive converts joint odd parity to even parity. -/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerAngleMeanZeroPrimitive

variable (P : ℝ) [Fact (0 < P)] (f : LiftDomain P → ℝ) (hf : Continuous f)
  (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0)

theorem classicalPrimitive_joint_even
    (hodd : ∀ y θ, f (-y,((-θ : ℝ) : AddCircle P)) = -f (y,(θ : AddCircle P)))
    (y : Space) (θ : ℝ) :
    classicalPrimitive P f hf hmean (-y,((-θ : ℝ) : AddCircle P)) =
      classicalPrimitive P f hf hmean (y,(θ : AddCircle P)) := by
  rw [classicalPrimitive_cover,classicalPrimitive_cover]
  have he : (fun s : ℝ => f (-y,(s : AddCircle P))) = fun s => -f (y,((-s : ℝ) : AddCircle P)) := by
    funext s
    simpa only [neg_neg] using hodd y (-s)
  rw [he,primitive_reflection P (Fact.out : 0 < P).ne'
    (fun s : ℝ => f (y,(s : AddCircle P)))
    (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P)))
    (scalarAngle_periodic P f y) (hmean y)]
  simp only [neg_neg]

end EulerCylinderScalarPrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-! The constructed forward transverse provider in the literal packet jet equation. -/

noncomputable section

namespace EulerPacketPointJets

open EulerSmoothLimit EulerPacketProfileRecursion

theorem pressureJet_angle_derivative (p : ScalarField) (t : ℝ) (x : Space) (θ : ℝ)
    (hp : DifferentiableAt ℝ (fun y : Space × ℝ => p (t,y)) (x,θ)) :
    (pressureJet p (t,(x,θ))).2 angleDirection = deriv (fun s => p (t,(x,s))) θ := by
  rw [pressureJet_angle]
  have hi : HasDerivAt (fun s : ℝ => (x,s)) (0,1) θ :=
    (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
  exact (hp.hasFDerivAt.comp_hasDerivAt θ hi).deriv.symm

theorem fastPressure_pressureJet (m : Space) (p : ScalarField) (t : ℝ) (x : Space) (θ : ℝ)
    (hp : DifferentiableAt ℝ (fun y : Space × ℝ => p (t,y)) (x,θ)) :
    fastPressure m (pressureJet p (t,(x,θ))) = deriv (fun s => p (t,(x,s))) θ • m := by
  change (pressureJet p (t,(x,θ))).2 angleDirection • m = _
  rw [pressureJet_angle_derivative p t x θ hp]

end EulerPacketPointJets

namespace EulerTransversePacketProvider

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

namespace Forcing

variable {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

theorem slicedJet_time (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    (slicedJet (Icc (0 : ℝ) D.T) (G.vector I) (t,(x,θ))).2 timeDirection =
      G.vectorDerivative I (t,(x,θ)) :=
  slicedJet_time_eq _ _ _ _ ((uniqueDiffOn_Icc D.T_pos) _ t.property)
    (G.vector_hasDerivWithinAt I t x θ)

/-- This exact high-frequency equation is the interface used in the grade recursion. -/
theorem jet_equation (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) D.T) (G.vector I) (t,(x,θ)))+
      fastPressure (D.normalField (t,(x,θ))) (pressureJet (G.scalar I) (t,(x,θ))) = raw (t,(x,θ)) := by
  change (slicedJet (Icc (0 : ℝ) D.T) (G.vector I) (t,(x,θ))).2 timeDirection+
    D.strain (t,(x,θ)) (G.vector I (t,(x,θ)))+_ = _
  rw [G.slicedJet_time I,fastPressure_pressureJet _ (G.scalar I) t x θ
    ((G.scalar_spatial_smooth I t).differentiable (by simp) (x,θ))]
  exact G.equation I t x θ

end Forcing

theorem highSolve_jet_equation (D : Data U) (I : InitialData P D) (raw : VectorField)
    (h : Nonempty (Forcing P D raw)) (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ)))
        (slicedJet (Icc (0 : ℝ) D.T) (highSolve P D I raw).1 (t,(x,θ)))+
      fastPressure (D.normalField (t,(x,θ)))
        (pressureJet (highSolve P D I raw).2 (t,(x,θ))) = raw (t,(x,θ)) := by
  rw [highSolve_of_admissible D I raw h]
  exact (Classical.choice h).jet_equation I t x θ

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! The primary pressure is the actual mean-zero angular primitive of the
normal residual.  Its field satisfies the homogeneous packet equation. -/

noncomputable section

namespace EulerTransversePacketPrimary

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerCylinderSmoothOrbit EulerCylinderAngleAverage EulerMetricTransport EulerCylinderLocalSupport
  EulerSourceNormalResidualBounds EulerSourceNormalCoefficient EulerPacketProfileRecursion
  EulerCylinderScalarPrimitive EulerTransversePacketProvider EulerPacketCylinderField
  EulerPacketPointJets EulerCylinderFieldReflection
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

def normalResidual (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) : ℝ :=
  -(2*⟪D.normal.field t x.1,D.M.field t x.1
    (pointField P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t x)⟫_ℝ)/
      ‖D.normal.field t x.1‖^2

def residualPath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ) :=
  sourceResidual P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    0 (velocityPath τ hτ hτT B Y)

theorem residualPath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (residualPath τ hτ hτT B Y)) :=
  sourceResidual_contDiff P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    0 (velocityPath τ hτ hτT B Y) (by simpa only [map_zero] using (contDiff_const :
      ContDiff ℝ ∞ (fun _ : LiftTangent => (0 : C(Icc (0 : ℝ) D.T,LiftL2 P)))))
    (velocityPath_orbit τ hτ hτT B Y)

theorem residualPath_slice_smooth (t : Icc (0 : ℝ) D.T) :
    ContDiff ℝ ∞ (fun a => translate P a (residualPath τ hτ hτT B Y t)) :=
  (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ) →L[ℝ]
    CylinderL2 P ℝ).contDiff.comp (residualPath_orbit τ hτ hτT B Y)

theorem residualPath_average_zero (t : Icc (0 : ℝ) D.T) :
    average P (residualPath τ hτ hτT B Y t) = 0 := by
  change average P (fullOperatorMap P
    (normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t)
    (0-(2 : ℝ) • fullOperatorMap P (D.M.field t) (velocityPath τ hτ hτT B Y t))) = 0
  simp only [average_fullOperator,map_sub,map_smul,map_zero,
    velocityPath_mean_zero τ hτ hτT B Y t,smul_zero,sub_self]

theorem normalResidual_continuous (t : Icc (0 : ℝ) D.T) :
    Continuous (normalResidual τ hτ hτT B Y t) := by
  have hA := smoothField_continuous P _
    (pointField_smooth P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t)
  have hM : Continuous (fun x : LiftDomain P => D.M.field t x.1) :=
    (D.M.field t).continuous.comp continuous_fst
  have hm : Continuous (fun x : LiftDomain P => D.normal.field t x.1) :=
    (D.normal.field t).continuous.comp continuous_fst
  exact (continuous_const.mul (hm.inner (hM.clm_apply hA))).neg.div (hm.norm.pow 2)
    (fun x => ne_of_gt (D.normalLower_pos.trans_le (D.normal_lower t x.1)))

theorem normalResidual_smooth (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (normalResidual τ hτ hτT B Y t) x) := by
  have hp : ContDiff ℝ ∞ (fun h : LiftTangent => x.1+h.1) := contDiff_const.add contDiff_fst
  have hm := (D.normal.smooth t).comp hp
  have hM := (D.M.smooth t).comp hp
  have hA := pointField_smooth P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t x
  have hd : ∀ h : LiftTangent, ⟪D.normal.field t (x.1+h.1),D.normal.field t (x.1+h.1)⟫_ℝ ≠ 0 := by
    intro h
    rw [real_inner_self_eq_norm_sq]
    exact ne_of_gt (D.normalLower_pos.trans_le (D.normal_lower t (x.1+h.1)))
  have h := ((contDiff_const (c := (2 : ℝ))).mul (hm.inner ℝ (hM.clm_apply hA))).neg.div
    (hm.inner ℝ hm) hd
  convert! h using 1
  first
    | rfl
    | (funext z; simp only [localFieldLift,normalResidual,Function.comp_apply,
        real_inner_self_eq_norm_sq,Pi.div_apply])

theorem residualPath_ae (t : Icc (0 : ℝ) D.T) :
    residualPath τ hτ hτT B Y t =ᵐ[liftMeasure P] normalResidual τ hτ hτT B Y t := by
  let v := velocityPath τ hτ hτT B Y t
  let w := fullOperatorMap P (D.M.field t) v
  let N := normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t
  have he : residualPath τ hτ hτT B Y t = (-2 : ℝ) • fullOperatorMap P N w := by
    change fullOperatorMap P N (0-(2 : ℝ) • w) = _
    simp only [zero_sub,map_neg,map_smul,neg_smul]
  rw [he]
  filter_upwards [Lp.coeFn_smul (-2 : ℝ) (fullOperatorMap P N w),
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P N) w,
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.M.field t)) v,
    pointField_ae P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t]
    with x hs hn hm hv
  rw [hs]
  change (fullOperatorMap P N w) x = N x.1 (w x) at hn
  change w x = D.M.field t x.1 (v x) at hm
  change (-2 : ℝ)*((fullOperatorMap P N w) x) = _
  rw [hn]
  change (-2 : ℝ)*(normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower
    t x.1 (w x)) = _
  rw [normalFunctional_apply,hm]
  change (-2 : ℝ)*(⟪D.normal.field t x.1,D.M.field t x.1
    (velocityPath τ hτ hτT B Y t x)⟫_ℝ/‖D.normal.field t x.1‖^2) = _
  rw [hv]
  unfold normalResidual
  ring

theorem normalResidual_mean_zero (t : Icc (0 : ℝ) D.T) (y : Space) :
    (∫ θ in (0 : ℝ)..P, normalResidual τ hτ hτT B Y t (y,(θ : AddCircle P))) = 0 :=
  scalar_mean_zero P (residualPath τ hτ hτT B Y t) (residualPath_slice_smooth τ hτ hτT B Y t)
    (normalResidual τ hτ hτT B Y t) (normalResidual_continuous τ hτ hτT B Y t)
    (residualPath_ae τ hτ hτT B Y t) (residualPath_average_zero τ hτ hτT B Y t) y

def pressureField (t : Icc (0 : ℝ) D.T) : LiftDomain P → ℝ :=
  classicalPrimitive P (normalResidual τ hτ hτT B Y t) (normalResidual_continuous τ hτ hτT B Y t)
    (normalResidual_mean_zero τ hτ hτT B Y t)

theorem pressureField_ae (t : Icc (0 : ℝ) D.T) :
    pressurePath τ hτ hτT B Y t =ᵐ[liftMeasure P] pressureField τ hτ hτT B Y t :=
  primitive_ae_constructed P (residualPath τ hτ hτT B Y t) (residualPath_slice_smooth τ hτ hτT B Y t)
    (normalResidual τ hτ hτT B Y t) (normalResidual_continuous τ hτ hτT B Y t)
    (residualPath_ae τ hτ hτT B Y t) (normalResidual_mean_zero τ hτ hτT B Y t)

theorem pressureField_smooth (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (pressureField τ hτ hτT B Y t) x) :=
  classicalPrimitive_smooth P _ _ _ (normalResidual_smooth τ hτ hτT B Y t) x

theorem pressureField_eq_scalarPointField (t : Icc (0 : ℝ) D.T) :
    pressureField τ hτ hτT B Y t =
      scalarPointField P (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y) t :=
  (scalarPointField_eq P (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y) t
    (pressureField τ hτ hτT B Y t) (smoothField_continuous P _ (pressureField_smooth τ hτ hτT B Y t))
    (pressureField_ae τ hτ hτT B Y t)).symm

theorem scalar_eq_pressureField (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    scalar τ hτ hτT B Y (t,(x,θ)) = pressureField τ hτ hτT B Y t (x,(θ : AddCircle P)) := by
  rw [scalar_eq_pointField,pressureField_eq_scalarPointField]

theorem pressureField_angle (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => pressureField τ hτ hτT B Y t (x,(s : AddCircle P)))
      (normalResidual τ hτ hτT B Y t (x,(θ : AddCircle P))) θ :=
  classicalPrimitive_angle P _ _ _ x θ

theorem scalar_normalized (t : Icc (0 : ℝ) D.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, scalar τ hτ hτT B Y (t,(x,θ))) = 0 := by
  simp_rw [scalar_eq_pressureField]
  exact classicalPrimitive_mean_zero P _ _ _ x

theorem normalResidual_zero_outside (t : Icc (0 : ℝ) D.T) (y : Space) (hy : y ∉ D.support)
    (θ : AddCircle P) : normalResidual τ hτ hτT B Y t (y,θ) = 0 := by
  have hv := pointField_zero_outside P D.support D.support_measurable
    (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) D.support_compact.isClosed
    (velocityPath_supported τ hτ hτT B Y) t (y,θ) hy
  simp only [normalResidual,hv,map_zero,inner_zero_right,mul_zero,neg_zero,zero_div]

theorem scalar_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    scalar τ hτ hτT B Y (t,(x,θ)) = 0 := by
  change scalarPointField P (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y)
    (D.clamp t) (x,(θ : AddCircle P)) = 0
  rw [← pressureField_eq_scalarPointField]
  exact classicalPrimitive_zero P _ _ _ x (normalResidual_zero_outside τ hτ hτT B Y (D.clamp t) x hx) _

theorem scalarGradient_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    pressureGradient (scalar τ hτ hτT B Y) (t,(x,θ)) = 0 :=
  pressureGradient_zero_outside (scalar τ hτ hτT B Y) t D.support D.support_compact.isClosed
    (scalar_zero_outside τ hτ hτT B Y t) x hx θ

theorem field_balance (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    pointField P (derivativePath τ hτ hτT B Y) (derivativePath_orbit τ hτ hτT B Y) t x+
      D.M.field t x.1 (pointField P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t x)+
      normalResidual τ hτ hτT B Y t x • D.normal.field t x.1 = 0 := by
  have hae : (fun y : LiftDomain P =>
      pointField P (derivativePath τ hτ hτT B Y) (derivativePath_orbit τ hτ hτT B Y) t y+
      D.M.field t y.1 (pointField P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t y)+
      normalResidual τ hτ hτT B Y t y • D.normal.field t y.1) =ᵐ[liftMeasure P] (fun _ => 0) := by
    filter_upwards [balance_ae τ hτ hτT B Y t,
      pointField_ae P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t,
      pointField_ae P (derivativePath τ hτ hτT B Y) (derivativePath_orbit τ hτ hτT B Y) t]
      with y he hv hd
    rw [hv,hd] at he
    exact he
  have hA := smoothField_continuous P _
    (pointField_smooth P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t)
  have hD := smoothField_continuous P _
    (pointField_smooth P (derivativePath τ hτ hτT B Y) (derivativePath_orbit τ hτ hτT B Y) t)
  have hM : Continuous (fun y : LiftDomain P => D.M.field t y.1) :=
    (D.M.field t).continuous.comp continuous_fst
  have hm : Continuous (fun y : LiftDomain P => D.normal.field t y.1) :=
    (D.normal.field t).continuous.comp continuous_fst
  exact congrFun (Measure.eq_of_ae_eq hae ((hD.add (hM.clm_apply hA)).add
    ((normalResidual_continuous τ hτ hτT B Y t).smul hm)) continuous_const) x

theorem equation (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    vectorDerivative τ hτ hτT B Y (t,(x,θ))+
      D.strain (t,(x,θ)) (vector τ hτ hτT B Y (t,(x,θ)))+
      deriv (fun s => scalar τ hτ hτT B Y (t,(x,s))) θ • D.normalField (t,(x,θ)) = 0 := by
  have hp : (fun s => scalar τ hτ hτT B Y (t,(x,s))) =
      fun s : ℝ => pressureField τ hτ hτT B Y t (x,(s : AddCircle P)) :=
    funext (scalar_eq_pressureField τ hτ hτT B Y t x)
  rw [hp,(pressureField_angle τ hτ hτT B Y t x θ).deriv]
  simpa only [vectorDerivative,vector,Data.strain,Data.normalField,Data.clamp_coe] using
    field_balance τ hτ hτT B Y t (x,(θ : AddCircle P))

theorem jet_equation (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ)))
        (slicedJet (Icc (0 : ℝ) D.T) (vector τ hτ hτT B Y) (t,(x,θ)))+
      fastPressure (D.normalField (t,(x,θ))) (pressureJet (scalar τ hτ hτT B Y) (t,(x,θ))) = 0 := by
  change (slicedJet (Icc (0 : ℝ) D.T) (vector τ hτ hτT B Y) (t,(x,θ))).2 timeDirection+
    D.strain (t,(x,θ)) (vector τ hτ hτT B Y (t,(x,θ)))+_ = _
  rw [(vectorField τ hτ hτT B Y).slicedJet_temporal D.T_pos (vectorDerivativeField τ hτ hτT B Y)
    (vectorField_time τ hτ hτT B Y),fastPressure_pressureJet _ (scalar τ hτ hτT B Y) t x θ
      ((scalar_smooth τ hτ hτT B Y t).differentiable (by simp) (x,θ))]
  exact equation τ hτ hτT B Y t x θ

variable (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hY : reflection P (Y.value : CylinderL2 P U) = -(Y.value : CylinderL2 P U))

include hSym hF hM hH hY

theorem normalResidual_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    normalResidual τ hτ hτT B Y t (-x,((-θ : ℝ) : AddCircle P)) =
      -normalResidual τ hτ hτT B Y t (x,(θ : AddCircle P)) := by
  have hv := vector_odd τ hτ hτT B Y hSym hF hM hH hY t x θ
  simp only [vector,Data.clamp_coe] at hv
  simp only [normalResidual,D.normal_even hF,hM,hv,map_neg,inner_neg_right]
  ring

theorem scalar_even (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    scalar τ hτ hτT B Y (t,(-x,-θ)) = scalar τ hτ hτT B Y (t,(x,θ)) := by
  rw [scalar_eq_pressureField,scalar_eq_pressureField]
  exact classicalPrimitive_joint_even P _ _ _
    (normalResidual_odd τ hτ hτT B Y hSym hF hM hH hY t) x θ

theorem scalarGradient_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    pressureGradient (scalar τ hτ hτT B Y) (t,(-x,-θ)) =
      -pressureGradient (scalar τ hτ hτT B Y) (t,(x,θ)) :=
  pressureGradient_odd (scalar τ hτ hτT B Y) t (scalar_smooth τ hτ hτT B Y t)
    (scalar_even τ hτ hτT B Y hSym hF hM hH hY t) x θ

end EulerTransversePacketPrimary
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The literal corrector of the terminal-data primary solution

The actual global velocity and its true time derivative construct Q, Q_t,
C and C_t. The returned Field is for the literal raw curlCorrector used by
the recursion, including at the history/forward junction.
-/

noncomputable section

namespace EulerTransversePacketPrimary

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerMeanCoefficients
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderSmoothOrbit EulerSourcePotentialCoefficient
  EulerPacketProfileRecursion EulerVolterraConvolution EulerMetricTransport
  EulerTransversePacketProvider EulerPacketCylinderField
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

def potentialPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderPotential.potentialPath P D.potentialCoefficientPath (velocityPath τ hτ hτT B Y)

def potentialTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderPotential.potentialDerivative P D.T D.potentialCoefficientPath D.potentialDerivative
    (velocityPath τ hτ hτT B Y) (derivativePath τ hτ hτT B Y)

theorem potentialPath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (potentialPath τ hτ hτT B Y)) :=
  EulerCylinderPotential.potentialPath_orbit P D.potentialCoefficientPath D.potentialCoefficientPath_orbit
    (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y)

theorem potentialTimePath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (potentialTimePath τ hτ hτT B Y)) :=
  EulerCylinderPotential.potentialDerivative_orbit P D.T D.potentialCoefficientPath D.potentialDerivative
    D.potentialCoefficientPath_orbit D.potentialDerivative_orbit
    (velocityPath τ hτ hτT B Y) (derivativePath τ hτ hτT B Y)
    (velocityPath_orbit τ hτ hτT B Y) (derivativePath_orbit τ hτ hτT B Y)

theorem potentialPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (potentialPath τ hτ hτT B Y))
      (potentialTimePath τ hτ hτT B Y t) (Icc (0 : ℝ) D.T) t :=
  EulerCylinderPotential.potentialPath_hasDerivWithinAt P D.T D.T_pos.le
    D.potentialCoefficientPath D.potentialDerivative (velocityPath τ hτ hτT B Y) (derivativePath τ hτ hτT B Y)
    D.potentialCoefficientPath_time (velocityPath_time τ hτ hτT B Y) t

def correctorPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderSlowCurl.path P D.FInv.field (potentialPath τ hτ hτT B Y)

def correctorTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderSlowCurl.derivative P D.T D.FInv.field D.inverseDerivative
    (potentialPath τ hτ hτT B Y) (potentialTimePath τ hτ hτT B Y)

theorem correctorPath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (correctorPath τ hτ hτT B Y)) :=
  EulerCylinderSlowCurl.path_orbit P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y)

theorem correctorTimePath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (correctorTimePath τ hτ hτT B Y)) :=
  EulerCylinderSlowCurl.derivative_orbit P D.T D.FInv.field D.inverseDerivative
    D.FInv.translation_contDiff D.inverseDerivative_orbit
    (potentialPath τ hτ hτT B Y) (potentialTimePath τ hτ hτT B Y)
    (potentialPath_orbit τ hτ hτT B Y) (potentialTimePath_orbit τ hτ hτT B Y)

theorem correctorPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (correctorPath τ hτ hτT B Y))
      (correctorTimePath τ hτ hτT B Y t) (Icc (0 : ℝ) D.T) t :=
  EulerCylinderSlowCurl.path_hasDerivWithinAt P D.T D.T_pos.le D.FInv.field D.inverseDerivative
    (potentialPath τ hτ hτT B Y) (potentialTimePath τ hτ hτT B Y)
    (potentialPath_orbit τ hτ hτT B Y) (potentialTimePath_orbit τ hτ hτT B Y)
    D.inverse_hasDerivWithinAt (potentialPath_time τ hτ hτT B Y) t

def corrector : VectorField := fun z =>
  pointField P (correctorPath τ hτ hτT B Y) (correctorPath_orbit τ hτ hτT B Y)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def correctorDerivative : VectorField := fun z =>
  pointField P (correctorTimePath τ hτ hτT B Y) (correctorTimePath_orbit τ hτ hτT B Y)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

theorem velocityPath_raw_mean_zero (t : Icc (0 : ℝ) D.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, pointField P (velocityPath τ hτ hτT B Y)
      (velocityPath_orbit τ hτ hτT B Y) t (x,(θ : AddCircle P))) = 0 := by
  simpa only [vector,Data.clamp_coe] using vector_mean_zero τ hτ hτT B Y t x

theorem rawPotential_eq (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    D.rawPotential P (vector τ hτ hτT B Y) (t,(x,θ)) =
      pointField P (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y) t (x,(θ : AddCircle P)) := by
  have he : (fun s : ℝ => vector τ hτ hτT B Y (t,(x,s))) = fun s : ℝ =>
      pointField P (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) t (x,(s : AddCircle P)) :=
    funext (fun s => (vectorField τ hτ hτT B Y).raw_eq t x s)
  rw [Data.rawPotential,Data.clamp_coe,he]
  exact (EulerCylinderPotential.potentialField_source_formula P D.potentialCoefficientPath
    D.potentialCoefficientPath_orbit (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y)
    (velocityPath_raw_mean_zero τ hτ hτT B Y) (fun t x => D.normal.field t x)
    (potentialCoefficient_apply D.normal D.normalLower D.normalLower_pos D.normal_lower) t x θ).symm

theorem corrector_formula (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    corrector τ hτ hτT B Y (t,(x,θ)) =
      EulerMeanBoundary.curlMatrix
        ((EulerLiftedWeakDerivative.fieldFDeriv P
          (pointField P (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y) t) (x,(θ : AddCircle P))).comp
          ((ContinuousLinearMap.inl ℝ Space ℝ).comp (D.FInv.field t x))) := by
  change EulerCylinderSlowCurl.field P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y) (D.clamp t) (x,(θ : AddCircle P)) = _
  rw [Data.clamp_coe]
  exact EulerCylinderSlowCurl.field_formula P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y) t (x,(θ : AddCircle P))

theorem curlCorrector_eq (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    D.curlCorrector P (vector τ hτ hτT B Y) (t,(x,θ)) = corrector τ hτ hτT B Y (t,(x,θ)) := by
  have he : (fun y : LiftTangent => D.rawPotential P (vector τ hτ hτT B Y) (t,y)) =
      fun y : LiftTangent => pointField P (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y)
        t (y.1,(y.2 : AddCircle P)) := funext (fun y => rawPotential_eq τ hτ hτT B Y t y.1 y.2)
  rw [Data.curlCorrector,Data.clamp_coe,he,coverField_fderiv,corrector_formula τ hτ hτT B Y t x θ]

def correctorField : Field P D.T (D.curlCorrector P (vector τ hτ hτT B Y)) where
  path := correctorPath τ hτ hτT B Y
  orbit := correctorPath_orbit τ hτ hτT B Y
  raw_eq t x θ := (curlCorrector_eq τ hτ hτT B Y t x θ).trans (by simp only [corrector,Data.clamp_coe])

def correctorDerivativeField : Field P D.T (correctorDerivative τ hτ hτT B Y) where
  path := correctorTimePath τ hτ hτT B Y
  orbit := correctorTimePath_orbit τ hτ hτT B Y
  raw_eq t x θ := by simp only [correctorDerivative,Data.clamp_coe]

theorem correctorField_time : TimeDerivative D.T_pos.le
    (correctorField τ hτ hτT B Y) (correctorDerivativeField τ hτ hτT B Y) :=
  correctorPath_time τ hτ hτT B Y

end EulerTransversePacketPrimary

namespace EulerTransversePacketPrimary

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderSmoothOrbit EulerCylinderLocalSupport
  EulerCylinderAngleAverage EulerCylinderCorrectorMeanZero EulerPacketProfileRecursion
  EulerTransversePacketProvider EulerElapsedTimePathGluing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

theorem potentialPath_supported (t : Icc (0 : ℝ) D.T) :
    potentialPath τ hτ hτT B Y t ∈ Supported P Space D.support D.support_measurable :=
  EulerCylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
    (velocityPath τ hτ hτT B Y) D.potentialCoefficientPath (velocityPath_supported τ hτ hτT B Y) t

theorem potentialTimePath_supported (t : Icc (0 : ℝ) D.T) :
    potentialTimePath τ hτ hτT B Y t ∈ Supported P Space D.support D.support_measurable := by
  apply (Supported P Space D.support D.support_measurable).add_mem
  · exact EulerCylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
      (velocityPath τ hτ hτT B Y) D.potentialDerivative (velocityPath_supported τ hτ hτT B Y) t
  · exact EulerCylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
      (derivativePath τ hτ hτT B Y) D.potentialCoefficientPath (derivativePath_supported τ hτ hτT B Y) t

theorem correctorPath_supported (t : Icc (0 : ℝ) D.T) :
    correctorPath τ hτ hτT B Y t ∈ Supported P Space D.support D.support_measurable :=
  slowCurlPath_supported P D.support D.support_measurable (potentialPath τ hτ hτT B Y)
    (potentialPath_orbit τ hτ hτT B Y) D.FInv.field D.support_compact.isClosed
    (potentialPath_supported τ hτ hτT B Y) t

theorem correctorTimePath_supported (t : Icc (0 : ℝ) D.T) :
    correctorTimePath τ hτ hτT B Y t ∈ Supported P Space D.support D.support_measurable := by
  apply (Supported P Space D.support D.support_measurable).add_mem
  · exact slowCurlPath_supported P D.support D.support_measurable (potentialPath τ hτ hτT B Y)
      (potentialPath_orbit τ hτ hτT B Y) D.inverseDerivative D.support_compact.isClosed
      (potentialPath_supported τ hτ hτT B Y) t
  · exact slowCurlPath_supported P D.support D.support_measurable (potentialTimePath τ hτ hτT B Y)
      (potentialTimePath_orbit τ hτ hτT B Y) D.FInv.field D.support_compact.isClosed
      (potentialTimePath_supported τ hτ hτT B Y) t

theorem potentialPath_average_zero : pathAverage P (potentialPath τ hτ hτT B Y) = 0 :=
  potentialPath_mean_zero P (velocityPath τ hτ hτT B Y) D.potentialCoefficientPath
    (ContinuousMap.ext (velocityPath_mean_zero τ hτ hτT B Y))

theorem potentialTimePath_average_zero : pathAverage P (potentialTimePath τ hτ hτT B Y) = 0 := by
  rw [potentialTimePath,EulerCylinderPotential.potentialDerivative,map_add,
    potentialPath_mean_zero P (velocityPath τ hτ hτT B Y) D.potentialDerivative
      (ContinuousMap.ext (velocityPath_mean_zero τ hτ hτT B Y)),
    potentialPath_mean_zero P (derivativePath τ hτ hτT B Y) D.potentialCoefficientPath
      (ContinuousMap.ext (derivativePath_mean_zero τ hτ hτT B Y)),add_zero]

theorem correctorPath_average_zero : pathAverage P (correctorPath τ hτ hτT B Y) = 0 :=
  slowCurl_mean_zero P (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y)
    D.FInv.field (potentialPath_average_zero τ hτ hτT B Y)

theorem correctorTimePath_average_zero : pathAverage P (correctorTimePath τ hτ hτT B Y) = 0 := by
  rw [correctorTimePath,EulerCylinderSlowCurl.derivative,map_add,
    slowCurl_mean_zero P (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y)
      D.inverseDerivative (potentialPath_average_zero τ hτ hτT B Y),
    slowCurl_mean_zero P (potentialTimePath τ hτ hτT B Y) (potentialTimePath_orbit τ hτ hτT B Y)
      D.FInv.field (potentialTimePath_average_zero τ hτ hτT B Y),add_zero]

theorem corrector_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    corrector τ hτ hτT B Y (t,(x,θ)) = 0 :=
  pointField_zero_outside P D.support D.support_measurable (correctorPath τ hτ hτT B Y)
    (correctorPath_orbit τ hτ hτT B Y) D.support_compact.isClosed
    (correctorPath_supported τ hτ hτT B Y) (D.clamp t) (x,(θ : AddCircle P)) hx

theorem correctorDerivative_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    correctorDerivative τ hτ hτT B Y (t,(x,θ)) = 0 :=
  pointField_zero_outside P D.support D.support_measurable (correctorTimePath τ hτ hτT B Y)
    (correctorTimePath_orbit τ hτ hτT B Y) D.support_compact.isClosed
    (correctorTimePath_supported τ hτ hτT B Y) (D.clamp t) (x,(θ : AddCircle P)) hx

theorem curlCorrector_mean_zero (t : Icc (0 : ℝ) D.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, D.curlCorrector P (vector τ hτ hτT B Y) (t,(x,θ))) = 0 := by
  have he : (fun θ => D.curlCorrector P (vector τ hτ hτT B Y) (t,(x,θ))) =
      fun θ => corrector τ hτ hτT B Y (t,(x,θ)) := funext (curlCorrector_eq τ hτ hτT B Y t x)
  rw [he]
  exact (pathAverage_eq_zero_iff P (correctorPath τ hτ hτT B Y) (correctorPath_orbit τ hτ hτT B Y)).mp
    (correctorPath_average_zero τ hτ hτT B Y) (D.clamp t) x

end EulerTransversePacketPrimary


namespace EulerTransversePacketPrimary

open Set EulerSmoothLimit EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerTransversePacketProvider EulerPacketCylinderField EulerCylinderFieldReflection

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hY : reflection P (Y.value : CylinderL2 P U) = -(Y.value : CylinderL2 P U))

include hSym hF hM hH hY

theorem curlCorrector_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    D.curlCorrector P (vector τ hτ hτT B Y) (t,(-x,-θ)) =
      -D.curlCorrector P (vector τ hτ hτT B Y) (t,(x,θ)) := by
  apply D.curlCorrector_odd P (vector τ hτ hτT B Y) t
  · simpa only [Data.clamp_coe] using D.inverse_even hF t
  · exact (vectorField τ hτ hτT B Y).raw_smooth t
  · exact vector_periodic τ hτ hτT B Y t
  · exact vector_mean_zero τ hτ hτT B Y t
  · exact vector_odd τ hτ hτT B Y hSym hF hM hH hY t

theorem correctorDerivative_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    correctorDerivative τ hτ hτT B Y (t,(-x,-θ)) =
      -correctorDerivative τ hτ hτT B Y (t,(x,θ)) :=
  (correctorField τ hτ hτT B Y).timeDerivative_odd (correctorDerivativeField τ hτ hτT B Y)
    D.T_pos (correctorField_time τ hτ hτT B Y)
    (curlCorrector_odd τ hτ hτT B Y hSym hF hM hH hY) t x θ

end EulerTransversePacketPrimary
end
end EulerChunkUnit

section EulerChunkUnit

/-! Literal known-grade jet data are reconstructed from only the genuine prefix fields. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

structure PrefixFields (P T : ℝ) [Fact (0 < P)] (p : ℕ) (a : ℕ → Profile) where
  high : ∀ i, i < p → Field P T (a i).high
  mean : ∀ i, i < p → Field P T (a i).mean
  corrector : ∀ i, i < p → Field P T (a i).corrector

variable {P T : ℝ} [Fact (0 < P)] {p : ℕ} {a : ℕ → Profile}

/-- No grade at or above p is used to obtain the spatial part of the known jets. -/
def PrefixFields.knownJet (F : PrefixFields P T p a) (O : Operators) (hp : 1 ≤ p) (i : ℕ) :
    SpatialJetField P T (fun z => knownJets O p a z i) := by
  classical
  by_cases hi : i < p
  · by_cases hz : i = 0
    · refine (SpatialJetField.zero P T).congr ?_
      intro t x θ
      simp [knownJets,history,velocityJet,hz,show 0 < p by omega]
    · let G := ((SpatialJetField.ofField O.interval (F.high i hi)).add
        (SpatialJetField.ofField O.interval (F.mean i hi))).add
        (SpatialJetField.ofField O.interval (F.corrector (i-1) (by omega)))
      refine G.congr ?_
      intro t x θ
      simp only [knownJets,history,hi,ite_true,velocityJet,hz,ite_false]
      rfl
  · by_cases he : i = p
    · refine (SpatialJetField.ofField O.interval (F.corrector (p-1) (by omega))).congr ?_
      intro t x θ
      simp [knownJets,history,he]
    · refine (SpatialJetField.zero P T).congr ?_
      intro t x θ
      simp only [knownJets,history,hi,ite_false,he]
      rfl

end EulerPacketCylinderField
end
end EulerChunkUnit


