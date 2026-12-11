-- Prove2me | Definitions.hex_d4.hex_60.Def_EulerChunk3641_015dau
-- name    : EulerChunk3641_015dau
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:49:13.992102+00:00
-- url     : https://prove2.me/theorems/d460ff34-b76c-529d-82ee-f3b899d360ba
-- title:
--   EulerChunk3641_015dau
-- statement:
--   EulerChunk3641_015dau is a chunk in the Euler development, successor of the published EulerChunk3641_015cbu chunk. It develops exact homogeneity of admissible forcing and the actual joined inverse, within a fixed unit-amplitude radius budget.

import Definitions.hex_a2.hex_7b.Def_EulerChunk3641_015cbu
section EulerChunkUnit

/-!
Exact homogeneity of admissible forcing and the actual joined inverse.
This permits one fixed unit-amplitude radius budget for every recursive
forcing amplitude, including zero.
-/

noncomputable section

namespace EulerTransversePacketProvider.Forcing

open Set ContinuousLinearMap EulerSmoothLimit EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerPacketProfileRecursion EulerPacketCylinderField EulerCylinderAngleAverage

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw raw' : VectorField}

/-- Scalar multiplication of the literal forcing, with its genuine path witness. -/
def smul (G : Forcing P D raw) (a : ℝ) : Forcing P D (a • raw) where
  path := a • G.path
  path_orbit := by simpa only [map_smul] using G.path_orbit.const_smul a
  raw_eq := (Field.smul (⟨includePath P D.support D.support_measurable G.path,
    G.path_orbit,G.raw_eq⟩ : Field P D.T raw) a).raw_eq
  mean_zero t := by
    change average P (a • (G.path t : CylinderL2 P Space)) = 0
    rw [map_smul,G.mean_zero t,smul_zero]

theorem velocityPath_eq_smul (G : Forcing P D raw) (H : Forcing P D raw')
    (I J : InitialData P D) (a : ℝ) (h : H.path = a • G.path) (hi : J.value = a • I.value) :
    H.velocityPath J = a • G.velocityPath I := by
  change EulerSourceCylinderEquation.velocity P D.support D.support_measurable D.T D.T_pos.le
      D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower H.path J.value = _
  rw [h,hi]
  exact EulerSourceCylinderEquation.velocity_smul P D.support D.support_measurable D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower a G.path I.value

theorem derivativePath_eq_smul (G : Forcing P D raw) (H : Forcing P D raw')
    (I J : InitialData P D) (a : ℝ) (h : H.path = a • G.path) (hi : J.value = a • I.value) :
    H.derivativePath J = a • G.derivativePath I := by
  change EulerSourceCylinderEquation.velocityDerivative P D.support D.support_measurable D.T D.T_pos.le
      D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower H.path J.value = _
  rw [h,hi]
  exact EulerSourceCylinderEquation.velocityDerivative_smul P D.support D.support_measurable D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower a G.path I.value

end EulerTransversePacketProvider.Forcing

namespace EulerTransversePacketProvider.HistoryData

open Set ContinuousLinearMap EulerSmoothLimit EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerPacketProfileRecursion EulerTimeLp

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) {raw raw' : VectorField}
  (G : Forcing P D raw) (H : Forcing P D raw') (a : ℝ) (h : H.path = a • G.path)

include h

theorem coordinatePath_eq_smul : B.coordinatePath H = a • B.coordinatePath G := by
  have hf : forcingPath H = a • forcingPath G := by unfold forcingPath; rw [h,map_smul]
  change B.coefficients.velocityPath P (pathLp D.T D.T_pos.le (forcingPath H)) = _
  rw [hf,pathLp_smul,map_smul]
  rfl

theorem velocityPath_eq_smul : B.velocityPath H = a • B.velocityPath G := by
  have hf : forcingPath H = a • forcingPath G := by unfold forcingPath; rw [h,map_smul]
  change B.coefficients.physicalVelocity P (forcingPath H) = _
  rw [hf,B.coefficients.physicalVelocity_smul P a (forcingPath G)]
  rfl

theorem derivativePath_eq_smul : B.derivativePath H = a • B.derivativePath G := by
  have hf : forcingPath H = a • forcingPath G := by unfold forcingPath; rw [h,map_smul]
  change B.coefficients.physicalDerivative P (forcingPath H) = _
  rw [hf,B.coefficients.physicalDerivative_smul P a (forcingPath G)]
  rfl

end EulerTransversePacketProvider.HistoryData

namespace EulerElapsedTimePathGluing

open Set EulerPacketTimePathGluing

theorem join_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S τ : ℝ) (hτ : 0 ≤ τ) (hτS : τ ≤ S)
    (u : C(Icc (0 : ℝ) τ,E)) (v : C(Icc (0 : ℝ) (S-τ),E))
    (hm : u ⟨τ,hτ,le_rfl⟩ = v ⟨0,le_rfl,sub_nonneg.mpr hτS⟩) (a : ℝ) :
    join S τ hτ hτS (a • u) (a • v) (congrArg (a • ·) hm) =
      a • join S τ hτ hτS u v hm := by
  apply ContinuousMap.ext
  intro t
  change (if (t : ℝ) ≤ τ then a • u (projIcc 0 τ hτ t)
    else a • v (elapsedTime S τ (projIcc τ S hτS t))) =
      a • (if (t : ℝ) ≤ τ then u (projIcc 0 τ hτ t)
        else v (elapsedTime S τ (projIcc τ S hτS t)))
  split <;> rfl

end EulerElapsedTimePathGluing

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerPacketProfileRecursion EulerTransversePacketProvider EulerElapsedTimePathGluing
  EulerTimeIntervalRestriction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw raw' : VectorField}
  (G : Forcing P D raw) (H : Forcing P D raw') (a : ℝ) (h : H.path = a • G.path)

include h

omit [CompleteSpace U] in
theorem initial_forcing_eq_smul : (H.initial τ hτ hτT.le).path = a • (G.initial τ hτ hτT.le).path := by
  change initialPath D.T τ hτT.le H.path = a • initialPath D.T τ hτT.le G.path
  rw [h,map_smul]

omit [CompleteSpace U] in
theorem tail_forcing_eq_smul : (H.tail τ hτ.le hτT).path = a • (G.tail τ hτ.le hτT).path := by
  change tailPath D.T τ hτ.le H.path = a • tailPath D.T τ hτ.le G.path
  rw [h,map_smul]

theorem forwardInitial_eq_smul : (forwardInitial τ hτ hτT B H).value =
    a • (forwardInitial τ hτ hτT B G).value := by
  apply Subtype.ext
  change B.coordinatePath (H.initial τ hτ hτT.le) ⟨τ,hτ.le,le_rfl⟩ =
    a • B.coordinatePath (G.initial τ hτ hτT.le) ⟨τ,hτ.le,le_rfl⟩
  rw [B.coordinatePath_eq_smul (G.initial τ hτ hτT.le) (H.initial τ hτ hτT.le) a
    (initial_forcing_eq_smul τ hτ hτT G H a h),ContinuousMap.smul_apply]

theorem pastVelocity_eq_smul : pastVelocity τ hτ hτT B H = a • pastVelocity τ hτ hτT B G :=
  B.velocityPath_eq_smul (G.initial τ hτ hτT.le) (H.initial τ hτ hτT.le) a
    (initial_forcing_eq_smul τ hτ hτT G H a h)

theorem pastDerivative_eq_smul : pastDerivative τ hτ hτT B H = a • pastDerivative τ hτ hτT B G :=
  B.derivativePath_eq_smul (G.initial τ hτ hτT.le) (H.initial τ hτ hτT.le) a
    (initial_forcing_eq_smul τ hτ hτT G H a h)

theorem futureVelocity_eq_smul : futureVelocity τ hτ hτT B H = a • futureVelocity τ hτ hτT B G := by
  unfold futureVelocity
  rw [(G.tail τ hτ.le hτT).velocityPath_eq_smul (H.tail τ hτ.le hτT)
    (forwardInitial τ hτ hτT B G) (forwardInitial τ hτ hτT B H) a
    (tail_forcing_eq_smul τ hτ hτT G H a h) (forwardInitial_eq_smul τ hτ hτT B G H a h)]
  exact (includePath P D.support D.support_measurable).map_smul a _

theorem futureDerivative_eq_smul : futureDerivative τ hτ hτT B H = a • futureDerivative τ hτ hτT B G := by
  unfold futureDerivative
  rw [(G.tail τ hτ.le hτT).derivativePath_eq_smul (H.tail τ hτ.le hτT)
    (forwardInitial τ hτ hτT B G) (forwardInitial τ hτ hτT B H) a
    (tail_forcing_eq_smul τ hτ hτT G H a h) (forwardInitial_eq_smul τ hτ hτT B G H a h)]
  exact (includePath P D.support D.support_measurable).map_smul a _

theorem velocityPath_eq_smul : velocityPath τ hτ hτT B H = a • velocityPath τ hτ hτT B G := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.smul_apply]
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [velocityPath_left τ hτ hτT B H th,velocityPath_left τ hτ hτT B G th,
      pastVelocity_eq_smul τ hτ hτT B G H a h,ContinuousMap.smul_apply]
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    rw [velocityPath_right τ hτ hτT B H tr,velocityPath_right τ hτ hτT B G tr,
      futureVelocity_eq_smul τ hτ hτT B G H a h,ContinuousMap.smul_apply]

theorem derivativePath_eq_smul : derivativePath τ hτ hτT B H = a • derivativePath τ hτ hτT B G := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.smul_apply]
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [derivativePath_left τ hτ hτT B H th,derivativePath_left τ hτ hτT B G th,
      pastDerivative_eq_smul τ hτ hτT B G H a h,ContinuousMap.smul_apply]
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    rw [derivativePath_right τ hτ hτT B H tr,derivativePath_right τ hτ hτT B G tr,
      futureDerivative_eq_smul τ hτ hτT B G H a h,ContinuousMap.smul_apply]

end EulerTransversePacketJoin
end
end EulerChunkUnit

section EulerChunkUnit

/-! A raw cylinder field determines its actual continuous L² path uniquely. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}

theorem path_eq_of_same_raw (G H : Field P T raw) : G.path = H.path := by
  apply ContinuousMap.ext
  intro t
  apply Lp.ext
  filter_upwards [pointField_ae P G.path G.orbit t,pointField_ae P H.path H.orbit t] with z hg hh
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have he := (G.raw_eq t z.1 θ).symm.trans (H.raw_eq t z.1 θ)
  rw [hθ] at he
  exact hg.trans (he.trans hh.symm)

theorem path_eq_of_raw_eq (G : Field P T raw) (H : Field P T raw')
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw' (t,(x,θ)) = raw (t,(x,θ))) :
    G.path = H.path :=
  (G.congr he).path_eq_of_same_raw H

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Total raw-field provider for a positive history time

Every admissible input is sent to the constructed history/forward solution.
Its raw PDE, tangent constraint, parity, actual Field witnesses, true time
derivative, pressure gradient and literal curl corrector are all exported.
-/

noncomputable section

namespace EulerTransversePacketProvider.Forcing

open EulerLpCylinderPaths

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {raw : EulerPacketProfileRecursion.VectorField}

/-- The genuine cylinder forcing path is determined by its prescribed raw field. -/
theorem path_unique (G H : Forcing P D raw) : G.path = H.path := by
  have he := G.forcingField.path_eq_of_same_raw H.forcingField
  have hp := congrArg (projectPath P D.support D.support_measurable) he
  simpa only [forcingField,project_include] using hp

end EulerTransversePacketProvider.Forcing

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderSmoothOrbit
  EulerPacketProfileRecursion EulerTransversePacketProvider EulerTimeIntervalRestriction
  EulerPacketCylinderField EulerSourceNormalResidualBounds EulerPacketPointJets

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G H : Forcing P D raw)

theorem vector_independent_of_witness : vector τ hτ hτT B G = vector τ hτ hτT B H := by
  have hv : velocityPath τ hτ hτT B G = velocityPath τ hτ hτT B H := by
    simpa only [one_smul] using velocityPath_eq_smul τ hτ hτT B H G 1
      (by simpa only [one_smul] using G.path_unique H)
  funext z
  exact congrFun (pointField_eq_of_slice_eq P _ _ (velocityPath_orbit τ hτ hτT B G)
    (velocityPath_orbit τ hτ hτT B H) (D.clamp z.1) (D.clamp z.1)
    (congrArg (fun p => p (D.clamp z.1)) hv)) (z.2.1,(z.2.2 : AddCircle P))

theorem scalar_independent_of_witness : scalar τ hτ hτT B G = scalar τ hτ hτT B H := by
  have hv : velocityPath τ hτ hτT B G = velocityPath τ hτ hτT B H := by
    simpa only [one_smul] using velocityPath_eq_smul τ hτ hτT B H G 1
      (by simpa only [one_smul] using G.path_unique H)
  have hp : pressurePath τ hτ hτT B G = pressurePath τ hτ hτT B H := by
    rw [pressurePath_eq_source,pressurePath_eq_source,hv]
    exact congrArg (fun p => sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
      (includePath P D.support D.support_measurable p) (velocityPath τ hτ hτT B H)) (G.path_unique H)
  funext z
  exact congrFun (scalarPointField_eq_of_slice_eq P _ _ (pressurePath_orbit τ hτ hτT B G)
    (pressurePath_orbit τ hτ hτT B H) (D.clamp z.1) (D.clamp z.1)
    (congrArg (fun p => p (D.clamp z.1)) hp)) (z.2.1,(z.2.2 : AddCircle P))

theorem vector_tangent (t : Set.Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    ⟪D.normalField (t,(x,θ)),vector τ hτ hτT B G (t,(x,θ))⟫_ℝ = 0 := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [vector_left τ hτ hτT B G th x θ]
    simp only [Data.normalField,Data.clamp_coe]
    change ⟪(D.initial τ hτ hτT.le).normal.field th x,
      B.field (G.initial τ hτ hτT.le) th (x,(θ : AddCircle P))⟫_ℝ = 0
    exact B.field_tangent (G.initial τ hτ hτT.le) th (x,(θ : AddCircle P))
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    let tf : Icc (0 : ℝ) (D.tail τ hτ.le hτT).T :=
      ⟨(t : ℝ)-τ,sub_nonneg.mpr tr.property.1,sub_le_sub_right t.property.2 τ⟩
    have he : tailInclusion D.T τ hτ.le tf = t := by
      apply Subtype.ext
      change τ+((t : ℝ)-τ) = t
      ring
    have hm : (D.tail τ hτ.le hτT).normalField (tf,(x,θ)) = D.normalField (t,(x,θ)) := by
      simp only [Data.normalField,Data.clamp_coe]
      change D.normal.field (tailInclusion D.T τ hτ.le tf) x = _
      rw [he]
    rw [vector_right τ hτ hτT B G tr x θ,← hm]
    exact (G.tail τ hτ.le hτT).vector_tangent (forwardInitial τ hτ hτT B G) tf x θ

/-- The total high operator, backed by the unique genuine solution on admissible inputs. -/
def highSolve (raw : VectorField) : VectorField × ScalarField := by
  classical
  exact if h : Nonempty (Forcing P D raw) then
    (vector τ hτ hτT B (Classical.choice h),scalar τ hτ hτT B (Classical.choice h))
  else (0,0)

theorem highSolve_of_admissible (h : Nonempty (Forcing P D raw)) :
    highSolve (P := P) τ hτ hτT B raw =
      (vector τ hτ hτT B (Classical.choice h),scalar τ hτ hτT B (Classical.choice h)) := by
  simp only [highSolve,dif_pos h]

theorem highSolve_eq : highSolve (P := P) τ hτ hτT B raw =
    (vector τ hτ hτT B G,scalar τ hτ hτT B G) := by
  rw [highSolve_of_admissible τ hτ hτT B ⟨G⟩]
  exact Prod.ext (vector_independent_of_witness τ hτ hτT B _ G)
    (scalar_independent_of_witness τ hτ hτT B _ G)

variable (h : Nonempty (Forcing P D raw))

def highVectorField : Field P D.T (highSolve (P := P) τ hτ hτT B raw).1 :=
  (vectorField τ hτ hτT B (Classical.choice h)).congr (fun t x θ => by
    rw [highSolve_of_admissible τ hτ hτT B h])

def highDerivativeField : Field P D.T (vectorDerivative τ hτ hτT B (Classical.choice h)) :=
  vectorDerivativeField τ hτ hτT B (Classical.choice h)

theorem highVectorField_time : TimeDerivative D.T_pos.le
    (highVectorField τ hτ hτT B h) (highDerivativeField τ hτ hτT B h) :=
  vectorField_time τ hτ hτT B (Classical.choice h)

def highPressureGradientField : Field P D.T (pressureGradient (highSolve (P := P) τ hτ hτT B raw).2) :=
  (scalarGradientField τ hτ hτT B (Classical.choice h)).congr (fun t x θ => by
    rw [highSolve_of_admissible τ hτ hτT B h])

def highCorrectorField : Field P D.T (D.curlCorrector P (highSolve (P := P) τ hτ hτT B raw).1) where
  path := correctorPath τ hτ hτT B (Classical.choice h)
  orbit := correctorPath_orbit τ hτ hτT B (Classical.choice h)
  raw_eq t x θ := by
    rw [highSolve_of_admissible τ hτ hτT B h]
    exact (correctorField τ hτ hτT B (Classical.choice h)).raw_eq t x θ

def highCorrectorDerivativeField : Field P D.T (correctorDerivative τ hτ hτT B (Classical.choice h)) where
  path := correctorTimePath τ hτ hτT B (Classical.choice h)
  orbit := correctorTimePath_orbit τ hτ hτT B (Classical.choice h)
  raw_eq t x θ := (correctorDerivativeField τ hτ hτT B (Classical.choice h)).raw_eq t x θ

theorem highCorrectorField_time : TimeDerivative D.T_pos.le
    (highCorrectorField τ hτ hτT B h) (highCorrectorDerivativeField τ hτ hτT B h) := by
  intro t
  exact correctorPath_time τ hτ hτT B (Classical.choice h) t

include h in
theorem highSolve_equation (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ)))
        (slicedJet (Icc (0 : ℝ) D.T) (highSolve (P := P) τ hτ hτT B raw).1 (t,(x,θ)))+
      fastPressure (D.normalField (t,(x,θ)))
        (pressureJet (highSolve (P := P) τ hτ hτT B raw).2 (t,(x,θ))) = raw (t,(x,θ)) := by
  rw [highSolve_of_admissible τ hτ hτT B h]
  exact jet_equation τ hτ hτT B (Classical.choice h) t x θ

include h in
theorem highSolve_parity
    (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
    (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ))) :
    (∀ (t : Icc (0 : ℝ) D.T) x θ, (highSolve (P := P) τ hτ hτT B raw).1 (t,(-x,-θ)) =
      -(highSolve (P := P) τ hτ hτT B raw).1 (t,(x,θ))) ∧
    (∀ (t : Icc (0 : ℝ) D.T) x θ, (highSolve (P := P) τ hτ hτT B raw).2 (t,(-x,-θ)) =
      (highSolve (P := P) τ hτ hτT B raw).2 (t,(x,θ))) := by
  rw [highSolve_of_admissible τ hτ hτT B h]
  exact ⟨vector_odd τ hτ hτT B (Classical.choice h) hSym hF hM hH hraw,
    scalar_even τ hτ hτT B (Classical.choice h) hSym hF hM hH hraw⟩

end EulerTransversePacketJoin
end
end EulerChunkUnit

section EulerChunkUnit

/-! Literal source operators with the complete positive-history-time high inverse. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketProfileRecursion

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))

def joinedSourceOperators : Operators where
  interval := Icc (0 : ℝ) M.T
  period := P
  inverseFrame z := D.FInv.field (D.clamp z.1) z.2.1
  strain := D.strain
  normal := D.normalField
  meanSolve := EulerMeanPacketProvider.meanSolve M
  highSolve := EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B
  curlCorrector := D.curlCorrector P

def joinedSourceCoefficientData (hT : M.T = D.T) :
    CoefficientData P M.T (joinedSourceOperators P M D τ hτ hτT B) where
  period_eq := rfl
  interval_eq := rfl
  inverse := (sourceCoefficientData P M D (EulerTransversePacketProvider.InitialData.zero P D) hT).inverse
  strain := (sourceCoefficientData P M D (EulerTransversePacketProvider.InitialData.zero P D) hT).strain
  normal := (sourceCoefficientData P M D (EulerTransversePacketProvider.InitialData.zero P D) hT).normal

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The three actual, strictly known pieces of a recursive velocity jet. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

/-- The previous corrector carries velocity grade `i` and profile grade `i-1`. -/
inductive KnownPiece where
  | high
  | mean
  | corrector
  deriving DecidableEq

instance : Fintype KnownPiece where
  elems := {.high, .mean, .corrector}
  complete k := by cases k <;> simp

namespace KnownPiece

def active (k : KnownPiece) (p i : ℕ) : Prop :=
  match k with
  | .high => 1 ≤ i ∧ i < p
  | .mean => 2 ≤ i ∧ i < p
  | .corrector => 2 ≤ i ∧ i ≤ p

instance (k : KnownPiece) (p i : ℕ) : Decidable (k.active p i) := by
  cases k <;> unfold active <;> infer_instance

def profileIndex (k : KnownPiece) (i : ℕ) : ℕ :=
  match k with
  | .high | .mean => i
  | .corrector => i-1

def raw (k : KnownPiece) (p : ℕ) (a : ℕ → Profile) (i : ℕ) : VectorField :=
  if k.active p i then
    match k with
    | .high => (a i).high
    | .mean => (a i).mean
    | .corrector => (a (i-1)).corrector
  else 0

def jet (k : KnownPiece) (O : Operators) (p : ℕ) (a : ℕ → Profile)
    (z : Domain) (i : ℕ) : VectorJet :=
  slicedJet O.interval (k.raw p a i) z

theorem jet_zero_of_inactive (k : KnownPiece) (O : Operators) (p : ℕ)
    (a : ℕ → Profile) (z : Domain) (i : ℕ) (hi : ¬ k.active p i) :
    k.jet O p a z i = 0 := by
  simp only [jet, raw, hi, ite_false, slicedJet_zero']

theorem active_profile_lt (k : KnownPiece) (p i : ℕ) (hi : k.active p i) :
    k.profileIndex i < p := by
  cases k <;> simp only [active, profileIndex] at * <;> omega

end KnownPiece

theorem knownJets_eq_pieces (O : Operators) (p : ℕ) (hp : 2 ≤ p)
    (a : ℕ → Profile) (hc : (a 0).corrector = 0) (hb : (a 1).mean = 0)
    (z : Domain) (i : ℕ) :
    knownJets O p a z i = KnownPiece.high.jet O p a z i +
      KnownPiece.mean.jet O p a z i + KnownPiece.corrector.jet O p a z i := by
  by_cases hi0 : i = 0
  · subst i
    simp [knownJets, history, velocityJet, KnownPiece.jet, KnownPiece.raw,
      KnownPiece.active, slicedJet_zero', show 0 < p by omega]
  by_cases hi1 : i = 1
  · subst i
    simp [knownJets, history, velocityJet, KnownPiece.jet, KnownPiece.raw,
      KnownPiece.active, slicedJet_zero', show 1 < p by omega, hc, hb]
  have hi2 : 2 ≤ i := by omega
  by_cases hip : i < p
  · simp [knownJets, history, velocityJet, KnownPiece.jet, KnownPiece.raw,
      KnownPiece.active, hi0, hip, hi2, show 1 ≤ i by omega, show i ≤ p by omega]
  by_cases hie : i = p
  · subst i
    simp [knownJets, history, KnownPiece.jet, KnownPiece.raw, KnownPiece.active,
      slicedJet_zero', hp]
  · simp [knownJets, history, KnownPiece.jet, KnownPiece.raw, KnownPiece.active,
      slicedJet_zero', hip, hie, show ¬ i ≤ p by omega]

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- Each masked component remains an actual field from the strict prefix. -/
def PrefixFields.piece (F : PrefixFields P T p a) (k : KnownPiece) (i : ℕ) :
    Field P T (k.raw p a i) := by
  by_cases hi : k.active p i
  · cases k with
    | high =>
      exact (F.high i hi.2).congr (fun _ _ _ => by simp only [KnownPiece.raw, hi, ite_true])
    | mean =>
      exact (F.mean i hi.2).congr (fun _ _ _ => by simp only [KnownPiece.raw, hi, ite_true])
    | corrector =>
      have hp : i-1 < p := by simp only [KnownPiece.active] at hi; omega
      exact (F.corrector (i-1) hp).congr (fun _ _ _ => by simp only [KnownPiece.raw, hi, ite_true])
  · exact (Field.zero P T).congr (fun _ _ _ => by simp only [KnownPiece.raw, hi, ite_false])

def PrefixFields.pieceJet (F : PrefixFields P T p a) (O : Operators) (k : KnownPiece) (i : ℕ) :
    SpatialJetField P T (fun z => k.jet O p a z i) :=
  SpatialJetField.ofField O.interval (F.piece k i)

theorem KnownPiece.high_tangent
    (h : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      inner ℝ (O.normal (t,(x,θ))) ((a i).high (t,(x,θ))) = 0)
    (i : ℕ) (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    inner ℝ (O.normal (t,(x,θ))) ((KnownPiece.high.jet O p a (t,(x,θ)) i).1) = 0 := by
  by_cases hi : KnownPiece.high.active p i
  · simpa only [KnownPiece.jet, KnownPiece.raw, hi, ite_true, slicedJet] using h i hi.2 t x θ
  · simp only [KnownPiece.jet_zero_of_inactive _ _ _ _ _ _ hi, Prod.fst_zero, inner_zero_right]

theorem KnownPiece.mean_angle
    (h : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0)))
    (i : ℕ) (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    KnownPiece.mean.raw p a i (t,(x,θ)) = KnownPiece.mean.raw p a i (t,(x,0)) := by
  by_cases hi : KnownPiece.mean.active p i
  · simpa only [KnownPiece.raw, hi, ite_true] using h i hi.2 t x θ
  · simp only [KnownPiece.raw, hi, ite_false, Pi.zero_apply]

theorem PrefixFields.meanPiece_angleIndependent (F : PrefixFields P T p a)
    (h : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0)))
    (i : ℕ) (t : Icc (0 : ℝ) T) (x : Space) :
    AngleIndependentJet (fun θ => KnownPiece.mean.jet O p a (t,(x,θ)) i) :=
  (F.piece .mean i).slicedJet_angleIndependent O.interval (KnownPiece.mean_angle h i) t x

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Fixed bounded vector operations preserve the genuine nonlinear H6 word estimates. -/

noncomputable section

namespace EulerCylinderPathProduct

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerCylinderConstantMap
  EulerCylinderSobolev EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

theorem pathMap_block_le (A : Space →L[ℝ] Space) (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (q n : ℕ) (a : LiftTangent) :
    block standardDirection q (fun b : LiftTangent => pathTranslate P b (pathMap P A p)) n a ≤
      ‖A‖*block standardDirection q (fun b : LiftTangent => pathTranslate P b p) n a := by
  have he : (fun b : LiftTangent => pathTranslate P b (pathMap P A p)) =
      pathMap P A ∘ (fun b : LiftTangent => pathTranslate P b p) :=
    funext (fun b => (pathMap_translation P A b p).symm)
  rw [he]
  have hnorm : ‖pathMap (K := K) P A‖ ≤ ‖A‖ := pathMap_norm (K := K) P A
  have h := block_comp_clm_le (P := LiftTangent) (E := C(K,LiftL2 P)) (F := C(K,LiftL2 P))
    standardDirection q (pathMap (K := K) P A)
    (fun b : LiftTangent => pathTranslate P b p) hp n a
  exact h.trans (mul_le_mul_of_nonneg_right hnorm
    (block_nonneg standardDirection q (fun b : LiftTangent => pathTranslate P b p) n a))

variable (B : Space →L[ℝ] Space →L[ℝ] Space) (p q : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a q))

/-- The field word radius is unchanged by an arbitrary fixed bounded bilinear vector map. -/
theorem bilinearProductPath_majorant (R A C : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (d e : ℕ) (a : LiftTangent)
    (hb : ∀ n, block standardDirection 6 (fun b : LiftTangent => pathTranslate P b p) n a ≤
      A*majorant R d n)
    (hc : ∀ n, block standardDirection 6 (fun b : LiftTangent => pathTranslate P b q) n a ≤
      C*majorant R e n) (n : ℕ) :
    block standardDirection 6
      (fun b : LiftTangent => pathTranslate P b (bilinearProductPath P B p q hp hq)) n a ≤
      (9*productBlockConstant P*‖B‖*A*C)*majorant R (d+e) n := by
  have ht (i : Fin 3) :
      block standardDirection 6
        (fun b : LiftTangent => pathTranslate P b (bilinearTerm P B p q hp hq i)) n a ≤
      (3*productBlockConstant P*‖B‖*A*C)*majorant R (d+e) n := by
    have hi : ‖B (basisVector i)‖ ≤ ‖B‖ := by
      simpa [basisVector] using B.le_opNorm (basisVector i)
    have hs := scalarProductPath_majorant P (component i) (component_norm i)
      p q hp hq R A C hR hA hC d e a hb hc n
    have hpos : 0 ≤ (3*productBlockConstant P*A*C)*majorant R (d+e) n :=
      mul_nonneg (by have := productBlockConstant_nonneg P; positivity) (majorant_nonneg R hR _ _)
    have h := (pathMap_block_le P (B (basisVector i))
      (scalarProductPath P (component i) (component_norm i) p q hp hq)
      (scalarProductPath_orbit P (component i) (component_norm i) p q hp hq) 6 n a).trans
      (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    exact h.trans ((mul_le_mul_of_nonneg_right hi hpos).trans_eq (by ring))
  let f := fun i : Fin 3 => fun b : LiftTangent => pathTranslate P b (bilinearTerm P B p q hp hq i)
  have he : (fun b : LiftTangent => pathTranslate P b (bilinearProductPath P B p q hp hq)) =
      ∑ i : Fin 3, f i := by
    funext b
    simp only [bilinearProductPath, map_sum, f, Finset.sum_apply]
  rw [he]
  have h := block_finset_sum_le standardDirection 6 univ f
    (fun i _ => bilinearTerm_orbit P B p q hp hq i) n a
  exact h.trans ((sum_le_sum (fun i _ => ht i)).trans_eq (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring))

end EulerCylinderPathProduct
end
end EulerChunkUnit


