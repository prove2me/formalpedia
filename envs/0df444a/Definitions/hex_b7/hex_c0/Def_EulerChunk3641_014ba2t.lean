-- Prove2me | Definitions.hex_b7.hex_c0.Def_EulerChunk3641_014ba2t
-- name    : EulerChunk3641_014ba2t
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:12:38.760401+00:00
-- url     : https://prove2.me/theorems/b7c0b70b-c3e5-54e5-aa2e-6274e74087b8
-- title:
--   EulerChunk3641_014ba2t
-- statement:
--   EulerChunk3641_014ba2t is the next chunk in the Euler development, following the published EulerChunk3641_014bz2t chunk. It continues the argument, importing only the published predecessor chunk.

import Definitions.hex_e2.hex_21.Def_EulerChunk3641_014bz2t

section EulerChunkUnit

/-! Actual admissible forcing restriction and the history trace used as forward initial data. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerTimeIntervalRestriction
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderSmoothOrbit
  EulerPacketProfileRecursion EulerCylinderAngleAverage
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField}

def shiftedRaw (τ : ℝ) (raw : VectorField) : VectorField := fun z => raw (τ+z.1,z.2)

namespace Forcing

variable (G : Forcing P D raw)

/-- Restriction keeps the literal original forcing on the history interval. -/
def initial (τ : ℝ) (hτ : 0 < τ) (hτT : τ ≤ D.T) : Forcing P (D.initial τ hτ hτT) raw where
  path := G.path.comp (initialInclusion D.T τ hτT)
  path_orbit := timeComp_orbit_contDiff P
    (includePath P D.support D.support_measurable G.path) G.path_orbit (initialInclusion D.T τ hτT)
  raw_eq t x θ := by
    have h := G.raw_eq (initialInclusion D.T τ hτT t) x θ
    have he := congrFun (pointField_timeComp P
      (includePath P D.support D.support_measurable G.path) G.path_orbit
      (initialInclusion D.T τ hτT) t) (x,(θ : AddCircle P))
    exact h.trans he.symm
  mean_zero t := G.mean_zero (initialInclusion D.T τ hτT t)

/-- The forward forcing uses elapsed time s and the literal source time τ+s. -/
def tail (τ : ℝ) (hτ : 0 ≤ τ) (hτT : τ < D.T) :
    Forcing P (D.tail τ hτ hτT) (shiftedRaw τ raw) where
  path := G.path.comp (tailInclusion D.T τ hτ)
  path_orbit := timeComp_orbit_contDiff P
    (includePath P D.support D.support_measurable G.path) G.path_orbit (tailInclusion D.T τ hτ)
  raw_eq t x θ := by
    have h := G.raw_eq (tailInclusion D.T τ hτ t) x θ
    have he := congrFun (pointField_timeComp P
      (includePath P D.support D.support_measurable G.path) G.path_orbit
      (tailInclusion D.T τ hτ) t) (x,(θ : AddCircle P))
    exact h.trans he.symm
  mean_zero t := G.mean_zero (tailInclusion D.T τ hτ t)

end Forcing

namespace HistoryData

variable (B : HistoryData D) (G : Forcing P D raw)

/-- The genuine terminal coordinate velocity of the history problem,
with its actual support, mixed smoothness, and zero angular mean. -/
def terminalInitial : InitialData P D where
  value := ⟨B.coordinatePath G ⟨D.T,D.T_pos.le,le_rfl⟩,
    B.coordinatePath_supported G ⟨D.T,D.T_pos.le,le_rfl⟩⟩
  orbit := (ContinuousMap.evalCLM ℝ ⟨D.T,D.T_pos.le,le_rfl⟩ :
    C(Icc (0 : ℝ) D.T,CylinderL2 P U) →L[ℝ] CylinderL2 P U).contDiff.comp (B.coordinatePath_orbit G)
  mean_zero := B.coordinatePath_mean_zero G ⟨D.T,D.T_pos.le,le_rfl⟩

/-- The history trace in the same fixed reference-plane coordinates is the
actual initial datum passed to the forward interval. -/
def forwardInitial (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T) :
    InitialData P (D.tail τ hτ.le hτT) where
  value := ((B.initial τ hτ hτT.le).terminalInitial (G.initial τ hτ hτT.le)).value
  orbit := ((B.initial τ hτ hτT.le).terminalInitial (G.initial τ hτ hτT.le)).orbit
  mean_zero := ((B.initial τ hτ hτT.le).terminalInitial (G.initial τ hτ hτT.le)).mean_zero

theorem forwardInitial_eq (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T) :
    ((B.forwardInitial G τ hτ hτT).value : CylinderL2 P U) =
      (B.initial τ hτ hτT.le).coordinatePath (G.initial τ hτ hτT.le) ⟨τ,hτ.le,le_rfl⟩ := rfl

end HistoryData
end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The joined inverse uses coercivity only on the actual history interval.
Its source Hessian need not satisfy a smallness condition on the full
history-plus-forward time interval.
-/

noncomputable section

namespace EulerTransversePacketJoin

open Set EulerSmoothLimit EulerLpCylinderTranslation EulerTransversePacketProvider
  EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- The terminal coordinate of the actual local history, used as forward data. -/
def forwardInitial : InitialData P (D.tail τ hτ.le hτT) where
  value := (B.terminalInitial (G.initial τ hτ hτT.le)).value
  orbit := (B.terminalInitial (G.initial τ hτ hτT.le)).orbit
  mean_zero := (B.terminalInitial (G.initial τ hτ hτT.le)).mean_zero

theorem forwardInitial_eq :
    ((forwardInitial τ hτ hτT B G).value : CylinderL2 P U) =
      B.coordinatePath (G.initial τ hτ hτT.le) ⟨τ,hτ.le,le_rfl⟩ := rfl

end EulerTransversePacketJoin
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual normalized scalar pressure for the transverse history

The pressure is the literal mean-zero angular integral of the normal
residual of the constructed history. Its L² realization, zero mean, spatial
smoothness, support, and pointwise equation (11) are proved here.
-/

noncomputable section

namespace EulerTransversePacketProvider.HistoryData

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerCylinderSmoothOrbit EulerCylinderAngleAverage EulerVolterraConvolution EulerMetricTransport
  EulerSourceNormalResidualBounds EulerSourceNormalCoefficient EulerPacketProfileRecursion
  EulerCylinderScalarPrimitive
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) {raw : VectorField} (G : Forcing P D raw)

abbrev forceField (t : Icc (0 : ℝ) D.T) := pointField P (forcingPath G) G.path_orbit t

def normalResidual (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) : ℝ :=
  (⟪D.normal.field t x.1,forceField G t x⟫_ℝ-
    2*⟪D.normal.field t x.1,D.M.field t x.1 (B.field G t x)⟫_ℝ)/‖D.normal.field t x.1‖^2

def residualPath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ) :=
  sourceResidual P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    (forcingPath G) (B.velocityPath G)

theorem residualPath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (B.residualPath G)) :=
  sourceResidual_contDiff P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    (forcingPath G) (B.velocityPath G) G.path_orbit (B.velocityPath_orbit G)

theorem residualPath_slice_smooth (t : Icc (0 : ℝ) D.T) :
    ContDiff ℝ ∞ (fun a => translate P a (B.residualPath G t)) :=
  (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ) →L[ℝ]
    CylinderL2 P ℝ).contDiff.comp (B.residualPath_orbit G)

theorem residualPath_average_zero (t : Icc (0 : ℝ) D.T) : average P (B.residualPath G t) = 0 := by
  have hf : average P (forcingPath G t) = 0 := G.mean_zero t
  change average P (fullOperatorMap P
    (normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t)
    (forcingPath G t-(2 : ℝ) • fullOperatorMap P (D.M.field t) (B.velocityPath G t))) = 0
  rw [average_fullOperator,map_sub,map_smul,average_fullOperator,
    B.velocityPath_mean_zero G t,hf,map_zero,smul_zero,sub_self,map_zero]

theorem normalResidual_continuous (t : Icc (0 : ℝ) D.T) : Continuous (B.normalResidual G t) := by
  have hA := smoothField_continuous P _ (B.field_smooth G t)
  have hF := smoothField_continuous P _ (pointField_smooth P (forcingPath G) G.path_orbit t)
  have hM : Continuous (fun x : LiftDomain P => D.M.field t x.1) :=
    (D.M.field t).continuous.comp continuous_fst
  have hm : Continuous (fun x : LiftDomain P => D.normal.field t x.1) :=
    (D.normal.field t).continuous.comp continuous_fst
  exact ((hm.inner hF).sub (continuous_const.mul (hm.inner (hM.clm_apply hA)))).div
    (hm.norm.pow 2) (fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (normal_ne_zero t x.1)))

theorem normalResidual_smooth (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (B.normalResidual G t) x) := by
  have hp : ContDiff ℝ ∞ (fun h : LiftTangent => x.1+h.1) := contDiff_const.add contDiff_fst
  have hm := (D.normal.smooth t).comp hp
  have hM := (D.M.smooth t).comp hp
  have hA := B.field_smooth G t x
  have hF := pointField_smooth P (forcingPath G) G.path_orbit t x
  have hd : ∀ h : LiftTangent, ⟪D.normal.field t (x.1+h.1),D.normal.field t (x.1+h.1)⟫_ℝ ≠ 0 := by
    intro h
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (normal_ne_zero t (x.1+h.1)))
  have h := ((hm.inner ℝ hF).sub ((contDiff_const (c := (2 : ℝ))).mul
    (hm.inner ℝ (hM.clm_apply hA)))).div (hm.inner ℝ hm) hd
  convert h using 1 <;> first
    | rfl
    | (funext z; simp only [localFieldLift,normalResidual,forceField,Function.comp_apply,
        real_inner_self_eq_norm_sq,Pi.div_apply])

/-- The actual scalar L² source equals the literal normal quotient. -/
theorem residualPath_ae (t : Icc (0 : ℝ) D.T) :
    B.residualPath G t =ᵐ[liftMeasure P] B.normalResidual G t := by
  let v := B.velocityPath G t
  let w := fullOperatorMap P (D.M.field t) v
  let r := forcingPath G t-(2 : ℝ) • w
  let N := normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t
  filter_upwards [EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P N) r,
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.M.field t)) v,
    Lp.coeFn_sub (forcingPath G t) ((2 : ℝ) • w),Lp.coeFn_smul (2 : ℝ) w,
    B.field_ae G t,pointField_ae P (forcingPath G) G.path_orbit t] with x hn hM hr hs hv hf
  change (EulerLpOperatorField.full (liftMeasure P) (fieldLift P N) r) x = _
  rw [hn]
  change normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t x.1 (r x) = _
  rw [normalFunctional_apply]
  change ⟪D.normal.field t x.1,(forcingPath G t-(2 : ℝ) • w) x⟫_ℝ/_ = _
  rw [hr]
  simp only [Pi.sub_apply]
  rw [hs]
  simp only [Pi.smul_apply]
  change ⟪D.normal.field t x.1,forcingPath G t x-(2 : ℝ) •
    (EulerLpOperatorField.full (liftMeasure P) (fieldLift P (D.M.field t)) v) x⟫_ℝ/_ = _
  rw [hM,inner_sub_right,inner_smul_right]
  change (⟪D.normal.field t x.1,forcingPath G t x⟫_ℝ-
    2*⟪D.normal.field t x.1,D.M.field t x.1 (B.velocityPath G t x)⟫_ℝ)/_ = _
  rw [hv,hf]
  rfl

theorem normalResidual_mean_zero (t : Icc (0 : ℝ) D.T) (y : Space) :
    (∫ θ in (0 : ℝ)..P, B.normalResidual G t (y,(θ : AddCircle P))) = 0 :=
  scalar_mean_zero P (B.residualPath G t) (B.residualPath_slice_smooth G t)
    (B.normalResidual G t) (B.normalResidual_continuous G t) (B.residualPath_ae G t)
    (B.residualPath_average_zero G t) y

/-- The actual mean-zero periodic angular integral. -/
def pressureField (t : Icc (0 : ℝ) D.T) : LiftDomain P → ℝ :=
  classicalPrimitive P (B.normalResidual G t) (B.normalResidual_continuous G t)
    (B.normalResidual_mean_zero G t)

theorem pressureField_ae (t : Icc (0 : ℝ) D.T) :
    B.pressurePath G t =ᵐ[liftMeasure P] B.pressureField G t :=
  primitive_ae_constructed P (B.residualPath G t) (B.residualPath_slice_smooth G t)
    (B.normalResidual G t) (B.normalResidual_continuous G t) (B.residualPath_ae G t)
    (B.normalResidual_mean_zero G t)

theorem pressureField_angle (t : Icc (0 : ℝ) D.T) (y : Space) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => B.pressureField G t (y,(s : AddCircle P)))
      (B.normalResidual G t (y,(θ : AddCircle P))) θ :=
  classicalPrimitive_angle P _ _ _ y θ

theorem pressureField_mean_zero (t : Icc (0 : ℝ) D.T) (y : Space) :
    (∫ θ in (0 : ℝ)..P, B.pressureField G t (y,(θ : AddCircle P))) = 0 :=
  classicalPrimitive_mean_zero P _ _ _ y

theorem pressureField_smooth (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (B.pressureField G t) x) :=
  classicalPrimitive_smooth P _ _ _ (B.normalResidual_smooth G t) x

theorem pressureField_eq_scalarPointField (t : Icc (0 : ℝ) D.T) :
    B.pressureField G t = scalarPointField P (B.pressurePath G) (B.pressurePath_orbit G) t :=
  (scalarPointField_eq P (B.pressurePath G) (B.pressurePath_orbit G) t
    (B.pressureField G t) (smoothField_continuous P _ (B.pressureField_smooth G t))
    (B.pressureField_ae G t)).symm

theorem normalResidual_zero_outside (t : Icc (0 : ℝ) D.T) (y : Space) (hy : y ∉ D.support)
    (θ : AddCircle P) : B.normalResidual G t (y,θ) = 0 := by
  have hf : forceField G t (y,θ) = 0 := by
    change pointField P (forcingPath G) G.path_orbit t (y,θ) = 0
    rw [pointField_eq_representative]
    exact representative_zero_outside P D.support D.support_measurable D.support_compact.isClosed
      _ _ (G.path t).property (y,θ) hy
  simp only [normalResidual,hf,B.field_zero_outside G t (y,θ) hy,
    map_zero,inner_zero_right,mul_zero,sub_self,zero_div]

theorem pressureField_zero_outside (t : Icc (0 : ℝ) D.T) (y : Space) (hy : y ∉ D.support)
    (θ : AddCircle P) : B.pressureField G t (y,θ) = 0 :=
  classicalPrimitive_zero P _ _ _ y (B.normalResidual_zero_outside G t y hy) θ

/-- Equation (11) before taking the angular integral, valid at every point. -/
theorem field_balance (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    B.derivativeField G t x+D.M.field t x.1 (B.field G t x)+
      B.normalResidual G t x • D.normal.field t x.1 = forceField G t x := by
  have hae : (fun y : LiftDomain P => B.derivativeField G t y+D.M.field t y.1 (B.field G t y)+
      B.normalResidual G t y • D.normal.field t y.1) =ᵐ[liftMeasure P] forceField G t := by
    filter_upwards [B.balance_ae G t,B.field_ae G t,B.derivativeField_ae G t,
      pointField_ae P (forcingPath G) G.path_orbit t] with y he ha hd hf
    rw [ha,hd,hf] at he
    exact he
  have hA := smoothField_continuous P _ (B.field_smooth G t)
  have hD := smoothField_continuous P _ (B.derivativeField_smooth G t)
  have hF := smoothField_continuous P _ (pointField_smooth P (forcingPath G) G.path_orbit t)
  have hM : Continuous (fun y : LiftDomain P => D.M.field t y.1) :=
    (D.M.field t).continuous.comp continuous_fst
  have hm : Continuous (fun y : LiftDomain P => D.normal.field t y.1) :=
    (D.normal.field t).continuous.comp continuous_fst
  exact congrFun (Measure.eq_of_ae_eq hae ((hD.add (hM.clm_apply hA)).add
    ((B.normalResidual_continuous G t).smul hm)) hF) x

/-- The constructed history and its literal normalized pressure solve (11). -/
theorem field_pressure_equation (t : Icc (0 : ℝ) D.T) (y : Space) (θ : ℝ) :
    B.derivativeField G t (y,(θ : AddCircle P))+
      D.M.field t y (B.field G t (y,(θ : AddCircle P)))+
      deriv (fun s : ℝ => B.pressureField G t (y,(s : AddCircle P))) θ • D.normal.field t y =
        raw (t,(y,θ)) := by
  rw [(B.pressureField_angle G t y θ).deriv,G.raw_eq t y θ]
  exact B.field_balance G t (y,(θ : AddCircle P))

end EulerTransversePacketProvider.HistoryData
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual angular means of the reconstructed continuous-time cylinder fields. -/

noncomputable section

namespace EulerCylinderAngleAverage

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The actual L² kernel condition and the literal classical mean agree at every time. -/
theorem pointField_mean_zero_iff (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) (t : K) :
    average P (p t) = 0 ↔
      ∀ y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y,(s : AddCircle P))) = 0 := by
  have h := average_eq_zero_iff P (sobolevPath P 3 p hp t) (pointField P p hp t)
    (smoothField_continuous P _ (pointField_smooth P p hp t))
    (by simpa only [sobolevPath_value] using pointField_ae P p hp t)
  simpa only [sobolevPath_value] using h

theorem pathAverage_eq_zero_iff (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) :
    pathAverage P p = 0 ↔
      ∀ t y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y,(s : AddCircle P))) = 0 := by
  constructor
  · intro h t
    apply (pointField_mean_zero_iff P p hp t).mp
    exact congrArg (fun q : C(K,LiftL2 P) => q t) h
  · intro h
    apply ContinuousMap.ext
    intro t
    exact (pointField_mean_zero_iff P p hp t).mpr (h t)

theorem pathAverage_orbit_contDiff (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (pathAverage P p)) := by
  simpa only [Function.comp_def, pathAverage_translation] using
    (pathAverage (K := K) (V := Vector3) P).contDiff.comp hp

end EulerCylinderAngleAverage
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual transverse forward operator on raw packet fields

The returned velocity and normalized pressure come from the constructed
supported cylinder solution. All source-frame hypotheses are discharged by
the deformation data. This module covers the forward interval, with genuine
prescribed initial coordinates; the zero initial datum gives the forced
operator used when t₀ = 0.
-/

noncomputable section

namespace EulerTransversePacketProvider

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerMeanCoefficients EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerCylinderSmoothOrbit EulerCylinderAngleAverage EulerSourceCylinderClassical
  EulerPacketPointJets EulerPacketProfileRecursion EulerMetricTransport
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

namespace Forcing

variable {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

def vector : VectorField := fun z =>
  field P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def vectorDerivative : VectorField := fun z =>
  derivativeField P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def scalar : ScalarField := fun z =>
  pressureField P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    G.mean_zero I.mean_zero (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

theorem vector_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    HasDerivWithinAt (fun r => G.vector I (r,(x,θ))) (G.vectorDerivative I (t,(x,θ)))
      (Icc (0 : ℝ) D.T) t := by
  have h := field_hasDerivWithinAt P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit D.frame_derivative t (x,(θ : AddCircle P))
  simpa only [vector,vectorDerivative,Data.clamp,projIcc_of_mem D.T_pos.le t.property] using h

/-- The literal transverse equation, including its constructed angular pressure. -/
theorem equation (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.vectorDerivative I (t,(x,θ))+D.strain (t,(x,θ)) (G.vector I (t,(x,θ)))+
      deriv (fun s : ℝ => G.scalar I (t,(x,s))) θ • D.normalField (t,(x,θ)) = raw (t,(x,θ)) := by
  have h := field_pressure_equation P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    G.mean_zero I.mean_zero D.frame_tangent D.frame_range D.frame_strain t x θ
  rw [← G.raw_eq t x θ] at h
  simpa only [vector,vectorDerivative,scalar,Data.strain,Data.normalField,Data.clamp_coe] using h

theorem vector_tangent (t : ℝ) (x : Space) (θ : ℝ) :
    ⟪D.normalField (t,(x,θ)),G.vector I (t,(x,θ))⟫_ℝ = 0 :=
  field_tangent P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit D.normal D.frame_tangent (D.clamp t) (x,(θ : AddCircle P))

theorem scalar_normalized (t : ℝ) (x : Space) :
    (∫ θ in (0 : ℝ)..P, G.scalar I (t,(x,θ))) = 0 :=
  pressureField_mean_zero P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    G.mean_zero I.mean_zero (D.clamp t) x

theorem vector_mean_zero (t : ℝ) (x : Space) :
    (∫ θ in (0 : ℝ)..P, G.vector I (t,(x,θ))) = 0 := by
  have hz := EulerSourceCylinderEquation.velocity_average_zero P D.support D.support_measurable
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value G.mean_zero I.mean_zero (D.clamp t)
  exact (pointField_mean_zero_iff P
    (includePath P D.support D.support_measurable (G.velocityPath I))
    (G.velocityPath_orbit I) (D.clamp t)).mp hz x

theorem vector_spatial_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Space × ℝ => G.vector I (t,y)) := by
  have h := field_smooth P D.support D.support_measurable D.support_compact D.T D.T_pos.le
      D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
      G.path_orbit I.orbit (D.clamp t) 0
  convert h using 1
  first
    | rfl
    | (funext y; simp only [vector,localFieldLift,Prod.fst_zero,Prod.snd_zero,zero_add])

theorem vectorDerivative_spatial_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Space × ℝ => G.vectorDerivative I (t,y)) := by
  have h := derivativeField_smooth P D.support D.support_measurable D.support_compact D.T D.T_pos.le
      D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
      G.path_orbit I.orbit (D.clamp t) 0
  convert h using 1
  first
    | rfl
    | (funext y; simp only [vectorDerivative,localFieldLift,Prod.fst_zero,Prod.snd_zero,zero_add])

theorem scalar_spatial_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Space × ℝ => G.scalar I (t,y)) := by
  have h := pressureField_smooth P D.support D.support_measurable D.support_compact D.T D.T_pos.le
      D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
      G.path_orbit I.orbit D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
      G.mean_zero I.mean_zero (D.clamp t) 0
  convert h using 1
  first
    | rfl
    | (funext y; simp only [scalar,localFieldLift,Prod.fst_zero,Prod.snd_zero,zero_add])

theorem vector_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    G.vector I (t,(x,θ)) = 0 := by
  by_contra h
  exact hx (field_tsupport_subset P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit (D.clamp t) (subset_closure h))

theorem scalar_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    G.scalar I (t,(x,θ)) = 0 :=
  pressureField_zero_outside P D.support D.support_measurable D.support_compact D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
    G.path_orbit I.orbit D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    G.mean_zero I.mean_zero (D.clamp t) x hx θ

theorem vector_periodic (t : ℝ) (x : Space) : Function.Periodic (fun θ => G.vector I (t,(x,θ))) P := by
  intro θ
  simp only [vector,AddCircle.coe_add_period]

theorem scalar_periodic (t : ℝ) (x : Space) : Function.Periodic (fun θ => G.scalar I (t,(x,θ))) P := by
  intro θ
  simp only [scalar,AddCircle.coe_add_period]

end Forcing

/-- A total raw-field map backed by the actual forward solution on its admissible domain. -/
def highSolve (P : ℝ) [Fact (0 < P)] (D : Data U) (I : InitialData P D)
    (raw : VectorField) : VectorField × ScalarField := by
  classical
  exact if h : Nonempty (Forcing P D raw) then
    let G := Classical.choice h
    (G.vector I,G.scalar I)
  else (0,0)

theorem highSolve_of_admissible (D : Data U) (I : InitialData P D) (raw : VectorField)
    (h : Nonempty (Forcing P D raw)) :
    highSolve P D I raw = ((Classical.choice h).vector I,(Classical.choice h).scalar I) := by
  simp only [highSolve,dif_pos h]

theorem highSolve_contract (D : Data U) (I : InitialData P D) (raw : VectorField)
    (h : Nonempty (Forcing P D raw)) :
    ∃ a_t : VectorField,
      (∀ (t : Icc (0 : ℝ) D.T) x θ,
        HasDerivWithinAt (fun r => (highSolve P D I raw).1 (r,(x,θ)))
          (a_t (t,(x,θ))) (Icc (0 : ℝ) D.T) t) ∧
      (∀ (t : Icc (0 : ℝ) D.T) x θ,
        a_t (t,(x,θ))+D.strain (t,(x,θ)) ((highSolve P D I raw).1 (t,(x,θ)))+
          deriv (fun s => (highSolve P D I raw).2 (t,(x,s))) θ • D.normalField (t,(x,θ)) = raw (t,(x,θ))) ∧
      (∀ t, ContDiff ℝ ∞ (fun y : Space × ℝ => (highSolve P D I raw).1 (t,y))) ∧
      (∀ t, ContDiff ℝ ∞ (fun y : Space × ℝ => (highSolve P D I raw).2 (t,y))) ∧
      (∀ t x, (∫ θ in (0 : ℝ)..P, (highSolve P D I raw).2 (t,(x,θ))) = 0) := by
  rw [highSolve_of_admissible D I raw h]
  exact ⟨(Classical.choice h).vectorDerivative I,
    (Classical.choice h).vector_hasDerivWithinAt I,
    (Classical.choice h).equation I,
    (Classical.choice h).vector_spatial_smooth I,
    (Classical.choice h).scalar_spatial_smooth I,
    (Classical.choice h).scalar_normalized I⟩

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The history trace matches the actual forward transverse solve

The forward datum is the constructed history coordinate velocity. Both
physical velocities therefore agree at the source time τ, with the same
deformation frame on the two intervals.
-/

noncomputable section

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerTimeIntervalRestriction
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerCylinderSmoothOrbit EulerPacketProfileRecursion EulerCylinderAngleAverage
  EulerTransversePacketProvider
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

def pastVelocity : C(Icc (0 : ℝ) τ,LiftL2 P) :=
  B.velocityPath (G.initial τ hτ hτT.le)

def futureVelocity : C(Icc (0 : ℝ) (D.T-τ),LiftL2 P) :=
  includePath P D.support D.support_measurable
    ((G.tail τ hτ.le hτT).velocityPath (forwardInitial τ hτ hτT B G))

def pastDerivative : C(Icc (0 : ℝ) τ,LiftL2 P) :=
  B.derivativePath (G.initial τ hτ hτT.le)

def futureDerivative : C(Icc (0 : ℝ) (D.T-τ),LiftL2 P) :=
  includePath P D.support D.support_measurable
    ((G.tail τ hτ.le hτT).derivativePath (forwardInitial τ hτ hτT B G))

def pastPressure : C(Icc (0 : ℝ) τ,CylinderL2 P ℝ) :=
  B.pressurePath (G.initial τ hτ hτT.le)

def futurePressure : C(Icc (0 : ℝ) (D.T-τ),CylinderL2 P ℝ) :=
  (G.tail τ hτ.le hτT).pressurePath (forwardInitial τ hτ hτT B G)

theorem pastVelocity_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (pastVelocity τ hτ hτT B G)) :=
  B.velocityPath_orbit (G.initial τ hτ hτT.le)

theorem futureVelocity_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (futureVelocity τ hτ hτT B G)) :=
  (G.tail τ hτ.le hτT).velocityPath_orbit (forwardInitial τ hτ hτT B G)

theorem pastDerivative_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (pastDerivative τ hτ hτT B G)) :=
  B.derivativePath_orbit (G.initial τ hτ hτT.le)

theorem futureDerivative_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (futureDerivative τ hτ hτT B G)) :=
  (G.tail τ hτ.le hτT).derivativePath_orbit (forwardInitial τ hτ hτT B G)

theorem pastPressure_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (pastPressure τ hτ hτT B G)) :=
  B.pressurePath_orbit (G.initial τ hτ hτT.le)

theorem futurePressure_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (futurePressure τ hτ hτT B G)) :=
  (G.tail τ hτ.le hτT).pressurePath_orbit (forwardInitial τ hτ hτT B G)

/-- The actual forward velocity starts from the actual history velocity. -/
theorem velocity_match : pastVelocity τ hτ hτT B G ⟨τ,hτ.le,le_rfl⟩ =
    futureVelocity τ hτ hτT B G ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  let th : Icc (0 : ℝ) (D.initial τ hτ hτT.le).T := ⟨τ,hτ.le,le_rfl⟩
  let tf : Icc (0 : ℝ) (D.tail τ hτ.le hτT).T := ⟨0,le_rfl,(D.tail τ hτ.le hτT).T_pos.le⟩
  have hQ : (D.initial τ hτ hτT.le).frame.field th = (D.tail τ hτ.le hτT).frame.field tf := by
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    change D.F.field ⟨τ,hτ.le,hτT.le⟩ x (D.R v : Space) =
      D.F.field ⟨τ+0,by linarith,by linarith⟩ x (D.R v : Space)
    simp only [add_zero]
  change fullOperatorMap P ((D.initial τ hτ hτT.le).frame.field th)
    (B.coordinatePath (G.initial τ hτ hτT.le) th) =
      fullOperatorMap P ((D.tail τ hτ.le hτT).frame.field tf)
        ((EulerSourceCylinderEquation.coordinates P D.support D.support_measurable
          (D.tail τ hτ.le hτT).T (D.tail τ hτ.le hτT).T_pos.le (D.tail τ hτ.le hτT).frame
          (D.tail τ hτ.le hτT).frameDerivative (D.tail τ hτ.le hτT).frameLower
          (D.tail τ hτ.le hτT).frameLower_pos (D.tail τ hτ.le hτT).frame_lower
          (G.tail τ hτ.le hτT).path (forwardInitial τ hτ hτT B G).value tf :
            Supported P U D.support D.support_measurable) : CylinderL2 P U)
  dsimp only [tf]
  erw [EulerSourceCylinderEquation.coordinates_initial,hQ]
  rfl

end EulerTransversePacketJoin
end
end EulerChunkUnit


