-- Prove2me | Definitions.hex_28.hex_26.Def_EulerChunk3641_015bbu
-- name    : EulerChunk3641_015bbu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:36:43.128416+00:00
-- url     : https://prove2.me/theorems/28265268-479a-5b4d-ae80-f09b66429f0d
-- title:
--   EulerChunk3641_015bbu
-- statement:
--   EulerChunk3641_015bbu is a chunk in the Euler development, successor of the published EulerChunk3641_015bau chunk. It gives the actual terminal-data primary supplying the grade-one profile and regularity/locality data required by the recursive packet construction.

import Definitions.hex_f9.hex_1b.Def_EulerChunk3641_015bau
section EulerChunkUnit

/-! The actual terminal-data primary supplies the grade-one profile and all
regularity/locality data required by the recursive packet construction. -/

noncomputable section

namespace EulerTransversePacketPrimary

open EulerPacketCylinderField EulerPacketProfileRecursion EulerTransversePacketProvider

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)
  (O : Operators) (hcorrector : O.curlCorrector = D.curlCorrector P)

/-- This primary is constructed from the terminal history and its genuine
forward continuation, including its actual pressure and slow curl. -/
def profileRegularity : ProfileRegularity P D.T D.T_pos.le D.support
    (primaryProfile O (vector τ hτ hτT B Y) (scalar τ hτ hτT B Y)) where
  high := vectorField τ hτ hτT B Y
  mean := Field.zero P D.T
  corrector := (correctorField τ hτ hτT B Y).congr (fun _ _ _ => by
    change O.curlCorrector (vector τ hτ hτT B Y) _ = D.curlCorrector P (vector τ hτ hτT B Y) _
    rw [hcorrector])
  pressure := scalarGradientField τ hτ hτT B Y
  high_t := vectorDerivative τ hτ hτT B Y
  mean_t := 0
  corrector_t := correctorDerivative τ hτ hτT B Y
  highDerivative := vectorDerivativeField τ hτ hτT B Y
  meanDerivative := Field.zero P D.T
  correctorDerivative := correctorDerivativeField τ hτ hτT B Y
  high_time := vectorField_time τ hτ hτT B Y
  mean_time := Field.zero_time D.T_pos.le
  corrector_time := correctorField_time τ hτ hτT B Y
  high_zero t x hx θ := vector_zero_outside τ hτ hτT B Y t x hx θ
  corrector_zero t x hx θ := by
    change O.curlCorrector (vector τ hτ hτT B Y) (t,(x,θ)) = 0
    rw [hcorrector,curlCorrector_eq τ hτ hτT B Y t x θ]
    exact corrector_zero_outside τ hτ hτT B Y t x hx θ
  pressure_zero t x hx θ := scalarGradient_zero_outside τ hτ hτT B Y t x hx θ
  mean_angle _ _ _ := rfl

end EulerTransversePacketPrimary
end
end EulerChunkUnit

section EulerChunkUnit

/-! Literal packet operators and coefficient witnesses from the given analytic source data. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerMeanCoefficients EulerPacketPointJets EulerPacketProfileRecursion

def MatrixCoefficient.changeTime {T T' : ℝ} {raw : Domain → Space →L[ℝ] Space}
    (G : MatrixCoefficient T raw) (h : T = T') : MatrixCoefficient T' raw := h ▸ G

def VectorCoefficient.changeTime {T T' : ℝ} {raw : VectorField}
    (G : VectorCoefficient T raw) (h : T = T') : VectorCoefficient T' raw := h ▸ G

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (I : EulerTransversePacketProvider.InitialData P D)

/-- Every linear solve and the curl corrector is the concrete source construction. -/
def sourceOperators : Operators where
  interval := Icc (0 : ℝ) M.T
  period := P
  inverseFrame z := D.FInv.field (D.clamp z.1) z.2.1
  strain := D.strain
  normal := D.normalField
  meanSolve := EulerMeanPacketProvider.meanSolve M
  highSolve := EulerTransversePacketProvider.highSolve P D I
  curlCorrector := D.curlCorrector P

/-- No regularity of a solved field or abstract operator family is an input here. -/
def sourceCoefficientData (hT : M.T = D.T) : CoefficientData P M.T (sourceOperators P M D I) where
  period_eq := rfl
  interval_eq := rfl
  inverse := (show MatrixCoefficient D.T (fun z => D.FInv.field (D.clamp z.1) z.2.1) from {
    path := D.FInv.field
    orbit := D.FInv.translation_contDiff
    raw_eq := fun t _ _ => by rw [EulerTransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm
  strain := (show MatrixCoefficient D.T D.strain from {
    path := D.M.field
    orbit := D.M.translation_contDiff
    raw_eq := fun t _ _ => by
      simp only [EulerTransversePacketProvider.Data.strain,EulerTransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm
  normal := (show VectorCoefficient D.T D.normalField from {
    path := D.normal.field
    orbit := D.normal.translation_contDiff
    raw_eq := fun t _ _ => by
      simp only [EulerTransversePacketProvider.Data.normalField,EulerTransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Joint parity of the actual source history inverse and its normalized pressure. -/

noncomputable section

namespace EulerTransversePacketProvider.HistoryData

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderSmoothOrbit EulerCylinderFieldReflection
  EulerPacketProfileRecursion EulerCylinderScalarPrimitive EulerMetricTransport

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) {raw : VectorField} (G : Forcing P D raw)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ)))

include hF hM hH hraw

theorem coordinatePath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (B.coordinatePath G t) = -B.coordinatePath G t :=
  B.coefficients.velocityPath_odd P (D.frame_even hF) (D.frameDerivative_even hF hM) hH
    (forcingPath G) (G.path_reflection_neg hraw) t

theorem velocityPath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (B.velocityPath G t) = -B.velocityPath G t :=
  B.coefficients.physicalVelocity_odd P (D.frame_even hF) (D.frameDerivative_even hF hM) hH
    (forcingPath G) (G.path_reflection_neg hraw) t

theorem derivativePath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (B.derivativePath G t) = -B.derivativePath G t :=
  B.coefficients.physicalDerivative_odd P (D.frame_even hF) (D.frameDerivative_even hF hM) hH
    (forcingPath G) (G.path_reflection_neg hraw) t

theorem field_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    B.field G t (-x,((-θ : ℝ) : AddCircle P)) = -B.field G t (x,(θ : AddCircle P)) := by
  have he := representative_of_reflection P (B.velocityPath G t) (B.field G t)
    (B.field_ae G t) (smoothField_continuous P _ (B.field_smooth G t)) (-1)
    (by simpa only [neg_one_smul] using B.velocityPath_reflection_neg G hF hM hH hraw t)
    (x,(θ : AddCircle P))
  simpa only [Prod.neg_mk,AddCircle.coe_neg,neg_one_smul] using he

theorem normalResidual_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    B.normalResidual G t (-x,((-θ : ℝ) : AddCircle P)) =
      -B.normalResidual G t (x,(θ : AddCircle P)) := by
  have hf : forceField G t (-x,((-θ : ℝ) : AddCircle P)) =
      -forceField G t (x,(θ : AddCircle P)) := by
    change pointField P (forcingPath G) G.path_orbit t (-x,((-θ : ℝ) : AddCircle P)) =
      -pointField P (forcingPath G) G.path_orbit t (x,(θ : AddCircle P))
    rw [← G.raw_eq t (-x) (-θ),← G.raw_eq t x θ]
    exact hraw t x θ
  change (⟪D.normal.field t (-x),forceField G t (-x,((-θ : ℝ) : AddCircle P))⟫_ℝ-
    2*⟪D.normal.field t (-x),D.M.field t (-x) (B.field G t (-x,((-θ : ℝ) : AddCircle P)))⟫_ℝ)/
    ‖D.normal.field t (-x)‖^2 = _
  rw [D.normal_even hF,hM,hf,B.field_odd G hF hM hH hraw]
  simp only [map_neg,inner_neg_right,normalResidual]
  ring

theorem pressureField_even (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    B.pressureField G t (-x,((-θ : ℝ) : AddCircle P)) =
      B.pressureField G t (x,(θ : AddCircle P)) :=
  classicalPrimitive_joint_even P (B.normalResidual G t) (B.normalResidual_continuous G t)
    (B.normalResidual_mean_zero G t) (B.normalResidual_odd G hF hM hH hraw t) x θ

end EulerTransversePacketProvider.HistoryData
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The literal corrector of the joined high solution

The actual global velocity and its true time derivative construct Q, Q_t,
C and C_t. The returned Field is for the literal raw curlCorrector used by
the recursion, including at the history/forward junction.
-/

noncomputable section

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerMeanCoefficients
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderSmoothOrbit EulerSourcePotentialCoefficient
  EulerPacketProfileRecursion EulerVolterraConvolution EulerMetricTransport
  EulerTransversePacketProvider EulerPacketCylinderField
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

def potentialPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderPotential.potentialPath P D.potentialCoefficientPath (velocityPath τ hτ hτT B G)

def potentialTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderPotential.potentialDerivative P D.T D.potentialCoefficientPath D.potentialDerivative
    (velocityPath τ hτ hτT B G) (derivativePath τ hτ hτT B G)

theorem potentialPath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (potentialPath τ hτ hτT B G)) :=
  EulerCylinderPotential.potentialPath_orbit P D.potentialCoefficientPath D.potentialCoefficientPath_orbit
    (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)

theorem potentialTimePath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (potentialTimePath τ hτ hτT B G)) :=
  EulerCylinderPotential.potentialDerivative_orbit P D.T D.potentialCoefficientPath D.potentialDerivative
    D.potentialCoefficientPath_orbit D.potentialDerivative_orbit
    (velocityPath τ hτ hτT B G) (derivativePath τ hτ hτT B G)
    (velocityPath_orbit τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)

theorem potentialPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (potentialPath τ hτ hτT B G))
      (potentialTimePath τ hτ hτT B G t) (Icc (0 : ℝ) D.T) t :=
  EulerCylinderPotential.potentialPath_hasDerivWithinAt P D.T D.T_pos.le
    D.potentialCoefficientPath D.potentialDerivative (velocityPath τ hτ hτT B G) (derivativePath τ hτ hτT B G)
    D.potentialCoefficientPath_time (velocityPath_time τ hτ hτT B G) t

def correctorPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderSlowCurl.path P D.FInv.field (potentialPath τ hτ hτT B G)

def correctorTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderSlowCurl.derivative P D.T D.FInv.field D.inverseDerivative
    (potentialPath τ hτ hτT B G) (potentialTimePath τ hτ hτT B G)

theorem correctorPath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (correctorPath τ hτ hτT B G)) :=
  EulerCylinderSlowCurl.path_orbit P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G)

theorem correctorTimePath_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (correctorTimePath τ hτ hτT B G)) :=
  EulerCylinderSlowCurl.derivative_orbit P D.T D.FInv.field D.inverseDerivative
    D.FInv.translation_contDiff D.inverseDerivative_orbit
    (potentialPath τ hτ hτT B G) (potentialTimePath τ hτ hτT B G)
    (potentialPath_orbit τ hτ hτT B G) (potentialTimePath_orbit τ hτ hτT B G)

theorem correctorPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (correctorPath τ hτ hτT B G))
      (correctorTimePath τ hτ hτT B G t) (Icc (0 : ℝ) D.T) t :=
  EulerCylinderSlowCurl.path_hasDerivWithinAt P D.T D.T_pos.le D.FInv.field D.inverseDerivative
    (potentialPath τ hτ hτT B G) (potentialTimePath τ hτ hτT B G)
    (potentialPath_orbit τ hτ hτT B G) (potentialTimePath_orbit τ hτ hτT B G)
    D.inverse_hasDerivWithinAt (potentialPath_time τ hτ hτT B G) t

def corrector : VectorField := fun z =>
  pointField P (correctorPath τ hτ hτT B G) (correctorPath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def correctorDerivative : VectorField := fun z =>
  pointField P (correctorTimePath τ hτ hτT B G) (correctorTimePath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

theorem velocityPath_raw_mean_zero (t : Icc (0 : ℝ) D.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, pointField P (velocityPath τ hτ hτT B G)
      (velocityPath_orbit τ hτ hτT B G) t (x,(θ : AddCircle P))) = 0 := by
  simpa only [vector,Data.clamp_coe] using vector_mean_zero τ hτ hτT B G t x

theorem rawPotential_eq (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    D.rawPotential P (vector τ hτ hτT B G) (t,(x,θ)) =
      pointField P (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G) t (x,(θ : AddCircle P)) := by
  have he : (fun s : ℝ => vector τ hτ hτT B G (t,(x,s))) = fun s : ℝ =>
      pointField P (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G) t (x,(s : AddCircle P)) :=
    funext (fun s => (vectorField τ hτ hτT B G).raw_eq t x s)
  rw [Data.rawPotential,Data.clamp_coe,he]
  exact (EulerCylinderPotential.potentialField_source_formula P D.potentialCoefficientPath
    D.potentialCoefficientPath_orbit (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (velocityPath_raw_mean_zero τ hτ hτT B G) (fun t x => D.normal.field t x)
    (potentialCoefficient_apply D.normal D.normalLower D.normalLower_pos D.normal_lower) t x θ).symm

theorem corrector_formula (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    corrector τ hτ hτT B G (t,(x,θ)) =
      EulerMeanBoundary.curlMatrix
        ((EulerLiftedWeakDerivative.fieldFDeriv P
          (pointField P (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G) t) (x,(θ : AddCircle P))).comp
          ((ContinuousLinearMap.inl ℝ Space ℝ).comp (D.FInv.field t x))) := by
  change EulerCylinderSlowCurl.field P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G) (D.clamp t) (x,(θ : AddCircle P)) = _
  rw [Data.clamp_coe]
  exact EulerCylinderSlowCurl.field_formula P D.FInv.field D.FInv.translation_contDiff
    (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G) t (x,(θ : AddCircle P))

theorem curlCorrector_eq (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    D.curlCorrector P (vector τ hτ hτT B G) (t,(x,θ)) = corrector τ hτ hτT B G (t,(x,θ)) := by
  have he : (fun y : LiftTangent => D.rawPotential P (vector τ hτ hτT B G) (t,y)) =
      fun y : LiftTangent => pointField P (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G)
        t (y.1,(y.2 : AddCircle P)) := funext (fun y => rawPotential_eq τ hτ hτT B G t y.1 y.2)
  rw [Data.curlCorrector,Data.clamp_coe,he,coverField_fderiv,corrector_formula τ hτ hτT B G t x θ]

def correctorField : Field P D.T (D.curlCorrector P (vector τ hτ hτT B G)) where
  path := correctorPath τ hτ hτT B G
  orbit := correctorPath_orbit τ hτ hτT B G
  raw_eq t x θ := (curlCorrector_eq τ hτ hτT B G t x θ).trans (by simp only [corrector,Data.clamp_coe])

def correctorDerivativeField : Field P D.T (correctorDerivative τ hτ hτT B G) where
  path := correctorTimePath τ hτ hτT B G
  orbit := correctorTimePath_orbit τ hτ hτT B G
  raw_eq t x θ := by simp only [correctorDerivative,Data.clamp_coe]

theorem correctorField_time : TimeDerivative D.T_pos.le
    (correctorField τ hτ hτT B G) (correctorDerivativeField τ hτ hτT B G) :=
  correctorPath_time τ hτ hτT B G

end EulerTransversePacketJoin
end
end EulerChunkUnit

section EulerChunkUnit

/-! Support and zero angular mean of the literal joined corrector and its actual time derivative. -/

noncomputable section

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderSmoothOrbit EulerCylinderLocalSupport
  EulerCylinderAngleAverage EulerCylinderCorrectorMeanZero EulerPacketProfileRecursion
  EulerTransversePacketProvider EulerElapsedTimePathGluing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

theorem derivativePath_mean_zero (t : Icc (0 : ℝ) D.T) :
    average P (derivativePath τ hτ hτT B G t) = 0 := by
  apply join_mem D.T τ hτ.le hτT.le _ _ (derivative_match τ hτ hτT B G)
    {u | average P u = 0} _ _ t
  · exact B.derivativePath_mean_zero (G.initial τ hτ hτT.le)
  · intro s
    exact EulerSourceCylinderEquation.velocityDerivative_average_zero P D.support D.support_measurable
      (D.T-τ) (sub_pos.mpr hτT).le
      (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
      (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos
      (D.tail τ hτ.le hτT).frame_lower (G.tail τ hτ.le hτT).path
      (forwardInitial τ hτ hτT B G).value (G.tail τ hτ.le hτT).mean_zero
      (forwardInitial τ hτ hτT B G).mean_zero s

theorem potentialPath_supported (t : Icc (0 : ℝ) D.T) :
    potentialPath τ hτ hτT B G t ∈ Supported P Space D.support D.support_measurable :=
  EulerCylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
    (velocityPath τ hτ hτT B G) D.potentialCoefficientPath (velocityPath_supported τ hτ hτT B G) t

theorem potentialTimePath_supported (t : Icc (0 : ℝ) D.T) :
    potentialTimePath τ hτ hτT B G t ∈ Supported P Space D.support D.support_measurable := by
  apply (Supported P Space D.support D.support_measurable).add_mem
  · exact EulerCylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
      (velocityPath τ hτ hτT B G) D.potentialDerivative (velocityPath_supported τ hτ hτT B G) t
  · exact EulerCylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
      (derivativePath τ hτ hτT B G) D.potentialCoefficientPath (derivativePath_supported τ hτ hτT B G) t

theorem correctorPath_supported (t : Icc (0 : ℝ) D.T) :
    correctorPath τ hτ hτT B G t ∈ Supported P Space D.support D.support_measurable :=
  slowCurlPath_supported P D.support D.support_measurable (potentialPath τ hτ hτT B G)
    (potentialPath_orbit τ hτ hτT B G) D.FInv.field D.support_compact.isClosed
    (potentialPath_supported τ hτ hτT B G) t

theorem correctorTimePath_supported (t : Icc (0 : ℝ) D.T) :
    correctorTimePath τ hτ hτT B G t ∈ Supported P Space D.support D.support_measurable := by
  apply (Supported P Space D.support D.support_measurable).add_mem
  · exact slowCurlPath_supported P D.support D.support_measurable (potentialPath τ hτ hτT B G)
      (potentialPath_orbit τ hτ hτT B G) D.inverseDerivative D.support_compact.isClosed
      (potentialPath_supported τ hτ hτT B G) t
  · exact slowCurlPath_supported P D.support D.support_measurable (potentialTimePath τ hτ hτT B G)
      (potentialTimePath_orbit τ hτ hτT B G) D.FInv.field D.support_compact.isClosed
      (potentialTimePath_supported τ hτ hτT B G) t

theorem potentialPath_average_zero : pathAverage P (potentialPath τ hτ hτT B G) = 0 :=
  potentialPath_mean_zero P (velocityPath τ hτ hτT B G) D.potentialCoefficientPath
    (ContinuousMap.ext (velocityPath_mean_zero τ hτ hτT B G))

theorem potentialTimePath_average_zero : pathAverage P (potentialTimePath τ hτ hτT B G) = 0 := by
  rw [potentialTimePath,EulerCylinderPotential.potentialDerivative,map_add,
    potentialPath_mean_zero P (velocityPath τ hτ hτT B G) D.potentialDerivative
      (ContinuousMap.ext (velocityPath_mean_zero τ hτ hτT B G)),
    potentialPath_mean_zero P (derivativePath τ hτ hτT B G) D.potentialCoefficientPath
      (ContinuousMap.ext (derivativePath_mean_zero τ hτ hτT B G)),add_zero]

theorem correctorPath_average_zero : pathAverage P (correctorPath τ hτ hτT B G) = 0 :=
  slowCurl_mean_zero P (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G)
    D.FInv.field (potentialPath_average_zero τ hτ hτT B G)

theorem correctorTimePath_average_zero : pathAverage P (correctorTimePath τ hτ hτT B G) = 0 := by
  rw [correctorTimePath,EulerCylinderSlowCurl.derivative,map_add,
    slowCurl_mean_zero P (potentialPath τ hτ hτT B G) (potentialPath_orbit τ hτ hτT B G)
      D.inverseDerivative (potentialPath_average_zero τ hτ hτT B G),
    slowCurl_mean_zero P (potentialTimePath τ hτ hτT B G) (potentialTimePath_orbit τ hτ hτT B G)
      D.FInv.field (potentialTimePath_average_zero τ hτ hτT B G),add_zero]

theorem corrector_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    corrector τ hτ hτT B G (t,(x,θ)) = 0 :=
  pointField_zero_outside P D.support D.support_measurable (correctorPath τ hτ hτT B G)
    (correctorPath_orbit τ hτ hτT B G) D.support_compact.isClosed
    (correctorPath_supported τ hτ hτT B G) (D.clamp t) (x,(θ : AddCircle P)) hx

theorem correctorDerivative_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    correctorDerivative τ hτ hτT B G (t,(x,θ)) = 0 :=
  pointField_zero_outside P D.support D.support_measurable (correctorTimePath τ hτ hτT B G)
    (correctorTimePath_orbit τ hτ hτT B G) D.support_compact.isClosed
    (correctorTimePath_supported τ hτ hτT B G) (D.clamp t) (x,(θ : AddCircle P)) hx

theorem curlCorrector_mean_zero (t : Icc (0 : ℝ) D.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, D.curlCorrector P (vector τ hτ hτT B G) (t,(x,θ))) = 0 := by
  have he : (fun θ => D.curlCorrector P (vector τ hτ hτT B G) (t,(x,θ))) =
      fun θ => corrector τ hτ hτT B G (t,(x,θ)) := funext (curlCorrector_eq τ hτ hτT B G t x)
  rw [he]
  exact (pathAverage_eq_zero_iff P (correctorPath τ hτ hτT B G) (correctorPath_orbit τ hτ hτT B G)).mp
    (correctorPath_average_zero τ hτ hτT B G) (D.clamp t) x

end EulerTransversePacketJoin
end
end EulerChunkUnit

section EulerChunkUnit

/-! Joint parity of the complete constructed high inverse, pressure and actual corrector. -/

noncomputable section

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderFieldReflection
  EulerPacketProfileRecursion EulerTransversePacketProvider EulerTimeIntervalRestriction
  EulerElapsedTimePathGluing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ)))

include hF hM hH hraw

theorem forwardInitial_reflection_neg :
    reflection P ((forwardInitial τ hτ hτT B G).value : CylinderL2 P U) =
      -((forwardInitial τ hτ hτT B G).value : CylinderL2 P U) :=
  B.coordinatePath_reflection_neg (G.initial τ hτ hτT.le)
    (fun t x => hF (initialInclusion D.T τ hτT.le t) x)
    (fun t x => hM (initialInclusion D.T τ hτT.le t) x) hH
    (fun t x θ => hraw (initialInclusion D.T τ hτT.le t) x θ) ⟨τ,hτ.le,le_rfl⟩

include hSym

theorem futureVelocity_reflection_neg (t : Icc (0 : ℝ) (D.T-τ)) :
    reflection P (futureVelocity τ hτ hτT B G t) = -futureVelocity τ hτ hτT B G t :=
  (G.tail τ hτ.le hτT).velocityPath_reflection_neg (forwardInitial τ hτ hτT B G) hSym
    (fun s x => hF (tailInclusion D.T τ hτ.le s) x)
    (fun s x => hM (tailInclusion D.T τ hτ.le s) x)
    (fun s x θ => hraw (tailInclusion D.T τ hτ.le s) x θ)
    (forwardInitial_reflection_neg τ hτ hτT B G hF hM hH hraw) t

theorem velocityPath_reflection_neg (t : Icc (0 : ℝ) D.T) :
    reflection P (velocityPath τ hτ hτT B G t) = -velocityPath τ hτ hτT B G t := by
  apply join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G)
    {u | reflection P u = -u} _ _ t
  · exact B.velocityPath_reflection_neg (G.initial τ hτ hτT.le)
      (fun s x => hF (initialInclusion D.T τ hτT.le s) x)
      (fun s x => hM (initialInclusion D.T τ hτT.le s) x) hH
      (fun s x θ => hraw (initialInclusion D.T τ hτT.le s) x θ)
  · exact futureVelocity_reflection_neg τ hτ hτT B G hSym hF hM hH hraw

theorem vector_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    vector τ hτ hτT B G (t,(-x,-θ)) = -vector τ hτ hτT B G (t,(x,θ)) :=
  (vectorField τ hτ hτT B G).raw_odd_of_reflection_neg t
    (velocityPath_reflection_neg τ hτ hτT B G hSym hF hM hH hraw t) x θ

theorem vectorDerivative_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    vectorDerivative τ hτ hτT B G (t,(-x,-θ)) = -vectorDerivative τ hτ hτT B G (t,(x,θ)) :=
  (vectorField τ hτ hτT B G).timeDerivative_odd (vectorDerivativeField τ hτ hτT B G)
    D.T_pos (vectorField_time τ hτ hτT B G) (vector_odd τ hτ hτT B G hSym hF hM hH hraw) t x θ

theorem scalar_even (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(-x,-θ)) = scalar τ hτ hτT B G (t,(x,θ)) := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [scalar_left τ hτ hτT B G th (-x) (-θ),scalar_left τ hτ hτT B G th x θ]
    exact B.pressureField_even (G.initial τ hτ hτT.le)
      (fun s x => hF (initialInclusion D.T τ hτT.le s) x)
      (fun s x => hM (initialInclusion D.T τ hτT.le s) x) hH
      (fun s x θ => hraw (initialInclusion D.T τ hτT.le s) x θ) th x θ
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    let tf : Icc (0 : ℝ) (D.T-τ) :=
      ⟨(t : ℝ)-τ,sub_nonneg.mpr tr.property.1,sub_le_sub_right t.property.2 τ⟩
    rw [scalar_right τ hτ hτT B G tr (-x) (-θ),scalar_right τ hτ hτT B G tr x θ]
    exact (G.tail τ hτ.le hτT).scalar_even (forwardInitial τ hτ hτT B G) hSym
      (fun s x => hF (tailInclusion D.T τ hτ.le s) x)
      (fun s x => hM (tailInclusion D.T τ hτ.le s) x)
      (fun s x θ => hraw (tailInclusion D.T τ hτ.le s) x θ)
      (forwardInitial_reflection_neg τ hτ hτT B G hF hM hH hraw) tf x θ

theorem curlCorrector_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    D.curlCorrector P (vector τ hτ hτT B G) (t,(-x,-θ)) =
      -D.curlCorrector P (vector τ hτ hτT B G) (t,(x,θ)) := by
  apply D.curlCorrector_odd P (vector τ hτ hτT B G) t
  · simpa only [Data.clamp_coe] using D.inverse_even hF t
  · exact (vectorField τ hτ hτT B G).raw_smooth t
  · exact vector_periodic τ hτ hτT B G t
  · exact vector_mean_zero τ hτ hτT B G t
  · exact vector_odd τ hτ hτT B G hSym hF hM hH hraw t

theorem correctorDerivative_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    correctorDerivative τ hτ hτT B G (t,(-x,-θ)) =
      -correctorDerivative τ hτ hτT B G (t,(x,θ)) :=
  (correctorField τ hτ hτT B G).timeDerivative_odd (correctorDerivativeField τ hτ hτT B G)
    D.T_pos (correctorField_time τ hτ hτT B G) (curlCorrector_odd τ hτ hτT B G hSym hF hM hH hraw) t x θ

end EulerTransversePacketJoin
end
end EulerChunkUnit


