-- Prove2me | Definitions.hex_15.hex_82.Def_EulerChunk3641_014da2t
-- name    : EulerChunk3641_014da2t
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:25:46.338937+00:00
-- url     : https://prove2.me/theorems/15820730-8de2-517c-bd57-9dcdab7c3e0c
-- title:
--   EulerChunk3641_014da2t
-- statement:
--   EulerChunk3641_014da2t is a chunk in the Euler development, following the published EulerChunk3641_014cb2t chunk. It continues the argument, importing the published predecessor and Mathlib.

import Definitions.hex_96.hex_84.Def_EulerChunk3641_014cb2t

section EulerChunkUnit

/-!
# The actual complete forced transverse path

The constructed history and forward paths are joined using their proved
matching traces. The result has a true continuous time derivative across
the junction, and its mixed translation orbit is smooth in the uniform
time-path topology.
-/

noncomputable section

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerPacketProfileRecursion EulerTransversePacketProvider EulerElapsedTimePathGluing
  EulerVolterraConvolution EulerParameterWordGevrey
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

def velocityPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  join D.T τ hτ.le hτT.le (pastVelocity τ hτ hτT B G) (futureVelocity τ hτ hτT B G)
    (velocity_match τ hτ hτT B G)

def derivativePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  join D.T τ hτ.le hτT.le (pastDerivative τ hτ hτT B G) (futureDerivative τ hτ hτT B G)
    (derivative_match τ hτ hτT B G)

def pressurePath : C(Icc (0 : ℝ) D.T,CylinderL2 P ℝ) :=
  join D.T τ hτ.le hτT.le (pastPressure τ hτ hτT B G) (futurePressure τ hτ hτT B G)
    (pressure_match τ hτ hτT B G)

theorem velocityPath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (velocityPath τ hτ hτT B G)) :=
  join_orbit_contDiff P D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G)
    (pastVelocity_orbit τ hτ hτT B G) (futureVelocity_orbit τ hτ hτT B G)

theorem derivativePath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (derivativePath τ hτ hτT B G)) :=
  join_orbit_contDiff P D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B G)
    (pastDerivative_orbit τ hτ hτT B G) (futureDerivative_orbit τ hτ hτT B G)

theorem pressurePath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (pressurePath τ hτ hτT B G)) :=
  join_orbit_contDiff P D.T τ hτ.le hτT.le _ _ (pressure_match τ hτ hτT B G)
    (pastPressure_orbit τ hτ hτT B G) (futurePressure_orbit τ hτ hτT B G)

theorem velocityPath_left (t : Icc (0 : ℝ) τ) :
    velocityPath τ hτ hτT B G ⟨t,t.property.1,t.property.2.trans hτT.le⟩ =
      pastVelocity τ hτ hτT B G t :=
  join_left D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G) t

theorem derivativePath_left (t : Icc (0 : ℝ) τ) :
    derivativePath τ hτ hτT B G ⟨t,t.property.1,t.property.2.trans hτT.le⟩ =
      pastDerivative τ hτ hτT B G t :=
  join_left D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B G) t

theorem pressurePath_left (t : Icc (0 : ℝ) τ) :
    pressurePath τ hτ hτT B G ⟨t,t.property.1,t.property.2.trans hτT.le⟩ =
      pastPressure τ hτ hτT B G t :=
  join_left D.T τ hτ.le hτT.le _ _ (pressure_match τ hτ hτT B G) t

theorem velocityPath_right (t : Icc τ D.T) :
    velocityPath τ hτ hτT B G ⟨t,hτ.le.trans t.property.1,t.property.2⟩ =
      futureVelocity τ hτ hτT B G ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩ :=
  join_right D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G) t

theorem derivativePath_right (t : Icc τ D.T) :
    derivativePath τ hτ hτT B G ⟨t,hτ.le.trans t.property.1,t.property.2⟩ =
      futureDerivative τ hτ hτT B G ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩ :=
  join_right D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B G) t

theorem pressurePath_right (t : Icc τ D.T) :
    pressurePath τ hτ hτT B G ⟨t,hτ.le.trans t.property.1,t.property.2⟩ =
      futurePressure τ hτ hτT B G ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩ :=
  join_right D.T τ hτ.le hτT.le _ _ (pressure_match τ hτ hτT B G) t

/-- The physical time derivative exists through τ, on the closed whole interval. -/
theorem velocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (velocityPath τ hτ hτT B G))
      (derivativePath τ hτ hτT B G t) (Icc (0 : ℝ) D.T) t := by
  apply join_hasDerivWithinAt D.T τ hτ.le hτT.le
    (pastVelocity τ hτ hτT B G) (futureVelocity τ hτ hτT B G)
    (velocity_match τ hτ hτT B G) (pastDerivative τ hτ hτT B G) (futureDerivative τ hτ hτT B G)
    (derivative_match τ hτ hτT B G) _ _ t
  · exact B.velocityPath_time (G.initial τ hτ hτT.le)
  · exact (G.tail τ hτ.le hτT).vectorField_time (forwardInitial τ hτ hτT B G)

/-- The gluing step itself has no external radius cost. -/
theorem velocityPath_block_le {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q n : ℕ) (a : LiftTangent) :
    block directions q (fun b => pathTranslate P b (velocityPath τ hτ hτT B G)) n a ≤
      block directions q (fun b => pathTranslate P b (pastVelocity τ hτ hτT B G)) n a+
        block directions q (fun b => pathTranslate P b (futureVelocity τ hτ hτT B G)) n a :=
  join_orbit_block P D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G)
    (pastVelocity_orbit τ hτ hτT B G) (futureVelocity_orbit τ hτ hτT B G) directions q n a

theorem derivativePath_block_le {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q n : ℕ) (a : LiftTangent) :
    block directions q (fun b => pathTranslate P b (derivativePath τ hτ hτT B G)) n a ≤
      block directions q (fun b => pathTranslate P b (pastDerivative τ hτ hτT B G)) n a+
        block directions q (fun b => pathTranslate P b (futureDerivative τ hτ hτT B G)) n a :=
  join_orbit_block P D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B G)
    (pastDerivative_orbit τ hτ hτT B G) (futureDerivative_orbit τ hτ hτT B G) directions q n a

theorem pressurePath_block_le {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q n : ℕ) (a : LiftTangent) :
    block directions q (fun b => pathTranslate P b (pressurePath τ hτ hτT B G)) n a ≤
      block directions q (fun b => pathTranslate P b (pastPressure τ hτ hτT B G)) n a+
        block directions q (fun b => pathTranslate P b (futurePressure τ hτ hτT B G)) n a :=
  join_orbit_block P D.T τ hτ.le hτT.le _ _ (pressure_match τ hτ hτT B G)
    (pastPressure_orbit τ hτ hτT B G) (futurePressure_orbit τ hτ hτT B G) directions q n a

end EulerTransversePacketJoin
end
end EulerChunkUnit

section EulerChunkUnit

/-! Equality of actual cylinder L² slices identifies their continuous representatives everywhere. -/

noncomputable section

namespace EulerCylinderSmoothOrbit

open MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerMetricTransport EulerCylinderScalarPrimitive
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K L : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace L] [CompactSpace L]

theorem pointField_eq_of_slice_eq (p : C(K,LiftL2 P)) (q : C(L,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
    (hq : ContDiff ℝ ∞ (fun a => pathTranslate P a q))
    (t : K) (s : L) (he : p t = q s) : pointField P p hp t = pointField P q hq s := by
  have h := pointField_ae P p hp t
  rw [he] at h
  exact Measure.eq_of_ae_eq (h.symm.trans (pointField_ae P q hq s))
    (smoothField_continuous P _ (pointField_smooth P p hp t))
    (smoothField_continuous P _ (pointField_smooth P q hq s))

theorem scalarPointField_eq_of_slice_eq (p : C(K,CylinderL2 P ℝ)) (q : C(L,CylinderL2 P ℝ))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
    (hq : ContDiff ℝ ∞ (fun a => pathTranslate P a q))
    (t : K) (s : L) (he : p t = q s) : scalarPointField P p hp t = scalarPointField P q hq s := by
  have h := scalarPointField_ae P p hp t
  rw [he] at h
  exact Measure.eq_of_ae_eq (h.symm.trans (scalarPointField_ae P q hq s))
    (scalarPointField_continuous P p hp t) (scalarPointField_continuous P q hq s)

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual normalized transverse pressure supplies the literal next-grade pressure gradient. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderScalarPrimitive
  EulerPacketProfileRecursion EulerPacketCylinderField

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

theorem scalar_eq_pointField (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.scalar I (t,(x,θ)) =
      scalarPointField P (G.pressurePath I) (G.pressurePath_orbit I) t (x,(θ : AddCircle P)) := by
  simpa only [scalar,Data.clamp_coe] using congrFun
    (EulerSourceCylinderClassical.pressureField_eq_pointField P D.support D.support_measurable
      D.support_compact D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos
      D.frame_lower G.path I.value G.path_orbit I.orbit D.M D.normal D.normalLower
      D.normalLower_pos D.normal_lower G.mean_zero I.mean_zero t) (x,(θ : AddCircle P))

/-- The next known-force pressure term comes from the constructed scalar pressure itself. -/
def scalarGradientField : Field P D.T (pressureGradient (G.scalar I)) :=
  EulerPacketCylinderField.scalarGradientField (G.scalar I) (G.pressurePath I)
    (G.pressurePath_orbit I) (G.scalar_eq_pointField I)

end Forcing

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (I : InitialData P D) (raw : VectorField)
  (h : Nonempty (Forcing P D raw))

/-- The total high operator has the required pressure-gradient witness on admissible forcing. -/
def highSolvePressureGradientField : Field P D.T (pressureGradient (highSolve P D I raw).2) :=
  ((Classical.choice h).scalarGradientField I).congr (fun _ _ _ => by
    rw [highSolve_of_admissible D I raw h])

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The complete transverse history/forward field as a genuine cylinder path

All raw fields are canonical continuous representatives of the constructed
L² paths. Restriction recovers the actual history and forward solutions.
-/

noncomputable section

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerCylinderSmoothOrbit EulerCylinderScalarPrimitive EulerPacketProfileRecursion
  EulerTransversePacketProvider EulerPacketCylinderField EulerLpCylinderPaths
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

def vector : VectorField := fun z =>
  pointField P (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def vectorDerivative : VectorField := fun z =>
  pointField P (derivativePath τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def scalar : ScalarField := fun z =>
  scalarPointField P (pressurePath τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def vectorField : Field P D.T (vector τ hτ hτT B G) where
  path := velocityPath τ hτ hτT B G
  orbit := velocityPath_orbit τ hτ hτT B G
  raw_eq t x θ := by simp only [vector,Data.clamp_coe]

def vectorDerivativeField : Field P D.T (vectorDerivative τ hτ hτT B G) where
  path := derivativePath τ hτ hτT B G
  orbit := derivativePath_orbit τ hτ hτT B G
  raw_eq t x θ := by simp only [vectorDerivative,Data.clamp_coe]

theorem vectorField_time : TimeDerivative D.T_pos.le (vectorField τ hτ hτT B G)
    (vectorDerivativeField τ hτ hτT B G) := velocityPath_time τ hτ hτT B G

theorem vector_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    HasDerivWithinAt (fun s => vector τ hτ hτT B G (s,(x,θ)))
      (vectorDerivative τ hτ hτT B G (t,(x,θ))) (Icc (0 : ℝ) D.T) t :=
  (vectorField τ hτ hτT B G).raw_hasDerivWithinAt D.T_pos.le
    (vectorDerivativeField τ hτ hτT B G) (vectorField_time τ hτ hτT B G) t x θ

theorem scalar_eq_pointField (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(x,θ)) =
      scalarPointField P (pressurePath τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
        t (x,(θ : AddCircle P)) := by simp only [scalar,Data.clamp_coe]

def scalarGradientField : Field P D.T (pressureGradient (scalar τ hτ hτT B G)) :=
  EulerPacketCylinderField.scalarGradientField (scalar τ hτ hτT B G)
    (pressurePath τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (scalar_eq_pointField τ hτ hτT B G)

theorem vector_left (t : Icc (0 : ℝ) τ) (x : Space) (θ : ℝ) :
    vector τ hτ hτT B G (t,(x,θ)) =
      B.field (G.initial τ hτ hτT.le) t (x,(θ : AddCircle P)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,t.property.1,t.property.2.trans hτT.le⟩
  have he := congrFun (pointField_eq_of_slice_eq P (velocityPath τ hτ hτT B G)
    (pastVelocity τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (pastVelocity_orbit τ hτ hτT B G) tg t (velocityPath_left τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change pointField P (velocityPath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he

theorem vectorDerivative_left (t : Icc (0 : ℝ) τ) (x : Space) (θ : ℝ) :
    vectorDerivative τ hτ hτT B G (t,(x,θ)) =
      B.derivativeField (G.initial τ hτ hτT.le) t (x,(θ : AddCircle P)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,t.property.1,t.property.2.trans hτT.le⟩
  have he := congrFun (pointField_eq_of_slice_eq P (derivativePath τ hτ hτT B G)
    (pastDerivative τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    (pastDerivative_orbit τ hτ hτT B G) tg t (derivativePath_left τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change pointField P (derivativePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he

theorem scalar_left (t : Icc (0 : ℝ) τ) (x : Space) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(x,θ)) =
      B.pressureField (G.initial τ hτ hτT.le) t (x,(θ : AddCircle P)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,t.property.1,t.property.2.trans hτT.le⟩
  have he := congrFun (scalarPointField_eq_of_slice_eq P (pressurePath τ hτ hτT B G)
    (pastPressure τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (pastPressure_orbit τ hτ hτT B G) tg t (pressurePath_left τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change scalarPointField P (pressurePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans (congrFun (B.pressureField_eq_scalarPointField
    (G.initial τ hτ hτT.le) t) (x,(θ : AddCircle P))).symm

theorem vector_right (t : Icc τ D.T) (x : Space) (θ : ℝ) :
    vector τ hτ hτT B G (t,(x,θ)) =
      (G.tail τ hτ.le hτT).vector (forwardInitial τ hτ hτT B G) ((t : ℝ)-τ,(x,θ)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,hτ.le.trans t.property.1,t.property.2⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩
  have he := congrFun (pointField_eq_of_slice_eq P (velocityPath τ hτ hτT B G)
    (futureVelocity τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (futureVelocity_orbit τ hτ hτT B G) tg tf (velocityPath_right τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change pointField P (velocityPath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans (((G.tail τ hτ.le hτT).vectorField (forwardInitial τ hτ hτT B G)).raw_eq tf x θ).symm

theorem vectorDerivative_right (t : Icc τ D.T) (x : Space) (θ : ℝ) :
    vectorDerivative τ hτ hτT B G (t,(x,θ)) =
      (G.tail τ hτ.le hτT).vectorDerivative (forwardInitial τ hτ hτT B G) ((t : ℝ)-τ,(x,θ)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,hτ.le.trans t.property.1,t.property.2⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩
  have he := congrFun (pointField_eq_of_slice_eq P (derivativePath τ hτ hτT B G)
    (futureDerivative τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    (futureDerivative_orbit τ hτ hτT B G) tg tf (derivativePath_right τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change pointField P (derivativePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans (((G.tail τ hτ.le hτT).vectorDerivativeField (forwardInitial τ hτ hτT B G)).raw_eq tf x θ).symm

theorem scalar_right (t : Icc τ D.T) (x : Space) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(x,θ)) =
      (G.tail τ hτ.le hτT).scalar (forwardInitial τ hτ hτT B G) ((t : ℝ)-τ,(x,θ)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,hτ.le.trans t.property.1,t.property.2⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩
  have he := congrFun (scalarPointField_eq_of_slice_eq P (pressurePath τ hτ hτT B G)
    (futurePressure τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (futurePressure_orbit τ hτ hτT B G) tg tf (pressurePath_right τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change scalarPointField P (pressurePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans ((G.tail τ hτ.le hτT).scalar_eq_pointField (forwardInitial τ hτ hτT B G) tf x θ).symm

end EulerTransversePacketJoin
end
end EulerChunkUnit

section EulerChunkUnit

/-! Joint continuity and actual spatial support of the concrete forward packet fields. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerLpCylinderPaths EulerCylinderSmoothOrbit EulerSourceCylinderClassical
  EulerPacketProfileRecursion EulerMetricTransport

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

namespace Forcing

variable {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

omit [Fact (0 < P)] [CompleteSpace U] in
private theorem continuous_cover :
    Continuous (fun z : Icc (0 : ℝ) D.T × (Space × ℝ) => (z.1,(z.2.1,(z.2.2 : AddCircle P)))) :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((AddCircle.continuous_mk' P).comp (continuous_snd.comp continuous_snd)))

theorem vector_joint_continuous :
    Continuous (fun z : Icc (0 : ℝ) D.T × (Space × ℝ) => G.vector I (z.1,z.2)) := by
  have h := (field_joint_continuous P D.support D.support_measurable D.support_compact
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value G.path_orbit I.orbit).comp (continuous_cover (P := P) (D := D))
  simpa only [vector,Data.clamp_coe,Function.comp_def] using h

theorem scalar_joint_continuous :
    Continuous (fun z : Icc (0 : ℝ) D.T × (Space × ℝ) => G.scalar I (z.1,z.2)) := by
  have h := (pressureField_joint_continuous P D.support D.support_measurable D.support_compact
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value G.path_orbit I.orbit D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    G.mean_zero I.mean_zero).comp (continuous_cover (P := P) (D := D))
  simpa only [scalar,Data.clamp_coe,Function.comp_def] using h

theorem vectorDerivative_joint_continuous :
    Continuous (fun z : Icc (0 : ℝ) D.T × (Space × ℝ) => G.vectorDerivative I (z.1,z.2)) := by
  have h := (pointField_joint_continuous P
    (includePath P D.support D.support_measurable (G.derivativePath I))
    (G.derivativePath_orbit I)).comp (continuous_cover (P := P) (D := D))
  simpa only [vectorDerivative,derivativeField,Data.clamp_coe,Function.comp_def] using h

theorem vectorDerivative_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    G.vectorDerivative I (t,(x,θ)) = 0 := by
  change pointField P (includePath P D.support D.support_measurable (G.derivativePath I))
    (G.derivativePath_orbit I) (D.clamp t) (x,(θ : AddCircle P)) = 0
  rw [pointField_eq_representative]
  exact representative_zero_outside P D.support D.support_measurable D.support_compact.isClosed
    _ _ (G.derivativePath I (D.clamp t)).property (x,(θ : AddCircle P)) hx

theorem vector_support (t θ : ℝ) :
    tsupport (fun x : Space => G.vector I (t,(x,θ))) ⊆ D.support := by
  apply closure_minimal _ D.support_compact.isClosed
  intro x hx
  by_contra hn
  exact hx (G.vector_zero_outside I t x hn θ)

theorem scalar_support (t θ : ℝ) :
    tsupport (fun x : Space => G.scalar I (t,(x,θ))) ⊆ D.support := by
  apply closure_minimal _ D.support_compact.isClosed
  intro x hx
  by_contra hn
  exact hx (G.scalar_zero_outside I t x hn θ)

theorem vector_compact (t θ : ℝ) : HasCompactSupport (fun x : Space => G.vector I (t,(x,θ))) :=
  D.support_compact.of_isClosed_subset (isClosed_tsupport _) (G.vector_support I t θ)

theorem scalar_compact (t θ : ℝ) : HasCompactSupport (fun x : Space => G.scalar I (t,(x,θ))) :=
  D.support_compact.of_isClosed_subset (isClosed_tsupport _) (G.scalar_support I t θ)

end Forcing

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual support and angular normalization of the joined transverse provider. -/

noncomputable section

namespace EulerElapsedTimePathGluing

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem join_mem (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (u : C(Icc (0 : ℝ) τ,E)) (v : C(Icc (0 : ℝ) (S-τ),E))
    (hm : u ⟨τ,hτ0,le_rfl⟩ = v ⟨0,le_rfl,sub_nonneg.mpr hτS⟩)
    (J : Set E) (hu : ∀ t, u t ∈ J) (hv : ∀ t, v t ∈ J) (t : Icc (0 : ℝ) S) :
    join S τ hτ0 hτS u v hm t ∈ J := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    have he : join S τ hτ0 hτS u v hm t = u th := join_left S τ hτ0 hτS u v hm th
    rw [he]
    exact hu th
  · let tr : Icc τ S := ⟨t,(not_le.mp ht).le,t.property.2⟩
    have he := join_right S τ hτ0 hτS u v hm tr
    change join S τ hτ0 hτS u v hm t = _ at he
    rw [he]
    exact hv _

end EulerElapsedTimePathGluing

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerCylinderSmoothOrbit EulerCylinderScalarPrimitive EulerPacketProfileRecursion
  EulerTransversePacketProvider EulerPacketCylinderField EulerLpCylinderPaths
  EulerElapsedTimePathGluing EulerCylinderAngleAverage
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

theorem velocityPath_supported (t : Icc (0 : ℝ) D.T) :
    velocityPath τ hτ hτT B G t ∈ Supported P Space D.support D.support_measurable :=
  join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G) _
    (B.velocityPath_supported (G.initial τ hτ hτT.le))
    (fun s => ((G.tail τ hτ.le hτT).velocityPath (forwardInitial τ hτ hτT B G) s).property) t

theorem derivativePath_supported (t : Icc (0 : ℝ) D.T) :
    derivativePath τ hτ hτT B G t ∈ Supported P Space D.support D.support_measurable :=
  join_mem D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B G) _
    (B.derivativePath_supported (G.initial τ hτ hτT.le))
    (fun s => ((G.tail τ hτ.le hτT).derivativePath (forwardInitial τ hτ hτT B G) s).property) t

theorem velocityPath_mean_zero (t : Icc (0 : ℝ) D.T) : average P (velocityPath τ hτ hτT B G t) = 0 := by
  apply join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G)
    {u | average P u = 0} _ _ t
  · exact B.velocityPath_mean_zero (G.initial τ hτ hτT.le)
  · intro s
    exact EulerSourceCylinderEquation.velocity_average_zero P D.support D.support_measurable
      (D.T-τ) (sub_pos.mpr hτT).le (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
      (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos (D.tail τ hτ.le hτT).frame_lower
      (G.tail τ hτ.le hτT).path (forwardInitial τ hτ hτT B G).value
      (G.tail τ hτ.le hτT).mean_zero (forwardInitial τ hτ hτT B G).mean_zero s

theorem vector_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    vector τ hτ hτT B G (t,(x,θ)) = 0 := by
  change pointField P (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (D.clamp t) (x,(θ : AddCircle P)) = 0
  rw [pointField_eq_representative]
  exact representative_zero_outside P D.support D.support_measurable D.support_compact.isClosed
    _ _ (velocityPath_supported τ hτ hτT B G (D.clamp t)) (x,(θ : AddCircle P)) hx

theorem vectorDerivative_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    vectorDerivative τ hτ hτT B G (t,(x,θ)) = 0 := by
  change pointField P (derivativePath τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    (D.clamp t) (x,(θ : AddCircle P)) = 0
  rw [pointField_eq_representative]
  exact representative_zero_outside P D.support D.support_measurable D.support_compact.isClosed
    _ _ (derivativePath_supported τ hτ hτT B G (D.clamp t)) (x,(θ : AddCircle P)) hx

theorem vector_mean_zero (t : ℝ) (x : Space) :
    (∫ θ in (0 : ℝ)..P, vector τ hτ hτT B G (t,(x,θ))) = 0 :=
  (pointField_mean_zero_iff P (velocityPath τ hτ hτT B G)
    (velocityPath_orbit τ hτ hτT B G) (D.clamp t)).mp
      (velocityPath_mean_zero τ hτ hτT B G (D.clamp t)) x

theorem scalar_zero_outside (t : Icc (0 : ℝ) D.T) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(x,θ)) = 0 := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [scalar_left τ hτ hτT B G th x θ]
    exact B.pressureField_zero_outside (G.initial τ hτ hτT.le) th x hx _
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    rw [scalar_right τ hτ hτT B G tr x θ]
    exact (G.tail τ hτ.le hτT).scalar_zero_outside (forwardInitial τ hτ hτT B G) _ x hx θ

theorem scalar_normalized (t : Icc (0 : ℝ) D.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, scalar τ hτ hτT B G (t,(x,θ))) = 0 := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    have he : (fun θ => scalar τ hτ hτT B G (t,(x,θ))) =
        fun θ : ℝ => B.pressureField (G.initial τ hτ hτT.le) th (x,(θ : AddCircle P)) :=
      funext (fun θ => scalar_left τ hτ hτT B G th x θ)
    rw [he]
    exact B.pressureField_mean_zero (G.initial τ hτ hτT.le) th x
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    have he : (fun θ => scalar τ hτ hτT B G (t,(x,θ))) =
        fun θ => (G.tail τ hτ.le hτT).scalar (forwardInitial τ hτ hτT B G) ((t : ℝ)-τ,(x,θ)) :=
      funext (fun θ => scalar_right τ hτ hτT B G tr x θ)
    rw [he]
    exact (G.tail τ hτ.le hτT).scalar_normalized (forwardInitial τ hτ hτT B G) _ x

theorem vector_periodic (t : ℝ) (x : Space) : Function.Periodic (fun θ => vector τ hτ hτT B G (t,(x,θ))) P := by
  intro θ
  simp only [vector,AddCircle.coe_add_period]

theorem scalar_periodic (t : ℝ) (x : Space) : Function.Periodic (fun θ => scalar τ hτ hτT B G (t,(x,θ))) P := by
  intro θ
  simp only [scalar,AddCircle.coe_add_period]

end EulerTransversePacketJoin
end
end EulerChunkUnit


