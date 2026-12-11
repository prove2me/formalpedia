-- Prove2me | Definitions.hex_e2.hex_21.Def_EulerChunk3641_014bz2t
-- name    : EulerChunk3641_014bz2t
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:08:12.012323+00:00
-- url     : https://prove2.me/theorems/e221fcea-33b1-5a4a-ac15-5615b479996b
-- title:
--   EulerChunk3641_014bz2t
-- statement:
--   EulerChunk3641_014bz2t is the next chunk in the Euler development, following the published EulerChunk3641_014a2t2 chunk. It continues the argument, importing only the published predecessor chunk.

import Definitions.hex_76.hex_a3.Def_EulerChunk3641_014a2t2

section EulerChunkUnit

/-!
Genuine mixed spatial/angular regularity of the nonzero-terminal cylinder
inverse. The terminal datum's actual translation orbit is the only field
regularity assumption; output regularity follows from the forced inverse.
-/

noncomputable section

namespace EulerLpCylinderTranslation

open ContinuousLinearMap EulerLiftedGradientSpace
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem constantPath_orbit_contDiff (Y : CylinderL2 P V)
    (hY : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a Y)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (ContinuousMap.const K Y)) := by
  convert (ContinuousLinearMap.const ℝ K).contDiff.comp hY using 1
  funext a
  apply ContinuousMap.ext
  intro t
  rfl

end EulerLpCylinderTranslation

namespace EulerCylinderDirichlet.Coefficients

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTimeLp EulerVolterraConvolution EulerMeanCoefficients
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

variable (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q))
  (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁))
  (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H))
  (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a Y))

omit [CompleteSpace U] [CompleteSpace E] in
include hY in
theorem endpointConstant_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent =>
      pathTranslate P a (ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y))) := by
  apply constantPath_orbit_contDiff
  simpa only [map_smul] using hY.const_smul T⁻¹

omit [CompleteSpace U] [CompleteSpace E] in
include hQ₁ hY in
theorem endpointForcing_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (D.endpointForcing P Y)) := by
  have hp := product_orbit_contDiff P D.Q₁ hQ₁
    (ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y))
    (endpointConstant_orbit_contDiff P Y hY)
  have he : D.endpointForcing P Y = (2 : ℝ) • fullMultiplierMap P D.Q₁
      (ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y)) := rfl
  simpa only [he,map_smul] using hp.const_smul (2 : ℝ)

include hQ hQ₁ hH hY

theorem endpointCoordinate_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (D.endpointCoordinate P Y)) := by
  rw [D.endpointCoordinate_eq_forced P Y]
  simp only [map_sub]
  exact (endpointConstant_orbit_contDiff P Y hY).sub
    (D.velocityPath_orbit_contDiff P hQ hQ₁ hH (D.endpointForcing P Y)
      (D.endpointForcing_orbit_contDiff P hQ₁ Y hY))

theorem endpointAcceleration_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (D.endpointAcceleration P Y)) := by
  rw [D.endpointAcceleration_eq_forced P Y]
  simp only [map_neg]
  exact (D.accelerationPath_orbit_contDiff P hQ hQ₁ hH (D.endpointForcing P Y)
    (D.endpointForcing_orbit_contDiff P hQ₁ Y hY)).neg

theorem endpointVelocity_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (D.endpointVelocity P Y)) := by
  change ContDiff ℝ ∞ (fun a : LiftTangent =>
    pathTranslate P a (fullMultiplierMap P D.Q (D.endpointCoordinate P Y)))
  exact product_orbit_contDiff P D.Q hQ _ (D.endpointCoordinate_orbit_contDiff P hQ hQ₁ hH Y hY)

theorem endpointDerivative_orbit_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (D.endpointDerivative P Y)) := by
  have hv := product_orbit_contDiff P D.Q₁ hQ₁ _
    (D.endpointCoordinate_orbit_contDiff P hQ hQ₁ hH Y hY)
  have ha := product_orbit_contDiff P D.Q hQ _
    (D.endpointAcceleration_orbit_contDiff P hQ hQ₁ hH Y hY)
  have he : D.endpointDerivative P Y =
      fullMultiplierMap P D.Q₁ (D.endpointCoordinate P Y)+
        fullMultiplierMap P D.Q (D.endpointAcceleration P Y) := rfl
  simpa only [he,map_add] using hv.add ha

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Spatial support and zero angular mean of the actual affine-terminal
cylinder inverse. Both properties are inherited from its genuine L²
terminal datum through the explicit forced reduction.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerLpCylinderPaths EulerTimeLp EulerCylinderAngleAverage

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

section Support

variable (S : Set Space) (hS : MeasurableSet S)

omit [CompleteSpace U] [CompleteSpace E] in
theorem frame_supported (u : CylinderL2 P U) (hu : u ∈ Supported P U S hS)
    (t : Icc (0 : ℝ) T) : D.frame P t u ∈ Supported P E S hS := by
  apply (spatialCutoff_fix P S hS _).2
  rw [← D.frame_cutoff P S hS,(spatialCutoff_fix P S hS u).1 hu]

omit [CompleteSpace U] [CompleteSpace E] in
theorem frameDerivative_supported (u : CylinderL2 P U) (hu : u ∈ Supported P U S hS)
    (t : Icc (0 : ℝ) T) : D.frameDerivative P t u ∈ Supported P E S hS := by
  apply (spatialCutoff_fix P S hS _).2
  rw [← D.frameDerivative_cutoff P S hS,(spatialCutoff_fix P S hS u).1 hu]

variable (Y : CylinderL2 P U) (hY : Y ∈ Supported P U S hS)

include hY

omit [CompleteSpace U] [CompleteSpace E] in
theorem endpointForcing_supported (t : Icc (0 : ℝ) T) :
    D.endpointForcing P Y t ∈ Supported P E S hS := by
  rw [D.endpointForcing_apply P Y t]
  exact (Supported P E S hS).smul_mem _
    (D.frameDerivative_supported P S hS _ ((Supported P U S hS).smul_mem _ hY) t)

theorem endpointCoordinate_supported (t : Icc (0 : ℝ) T) :
    D.endpointCoordinate P Y t ∈ Supported P U S hS := by
  rw [D.endpointCoordinate_eq_const_sub P Y t]
  exact (Supported P U S hS).sub_mem ((Supported P U S hS).smul_mem _ hY)
    (D.velocityPath_supported P S hS (D.endpointForcing P Y)
      (D.endpointForcing_supported P S hS Y hY) t)

theorem endpointAcceleration_supported (t : Icc (0 : ℝ) T) :
    D.endpointAcceleration P Y t ∈ Supported P U S hS := by
  rw [D.endpointAcceleration_eq_forced P Y,ContinuousMap.neg_apply]
  exact (Supported P U S hS).neg_mem
    (D.accelerationPath_supported P S hS (D.endpointForcing P Y)
      (D.endpointForcing_supported P S hS Y hY) t)

theorem endpointVelocity_supported (t : Icc (0 : ℝ) T) :
    D.endpointVelocity P Y t ∈ Supported P E S hS :=
  D.frame_supported P S hS _ (D.endpointCoordinate_supported P S hS Y hY t) t

theorem endpointDerivative_supported (t : Icc (0 : ℝ) T) :
    D.endpointDerivative P Y t ∈ Supported P E S hS :=
  (Supported P E S hS).add_mem
    (D.frameDerivative_supported P S hS _ (D.endpointCoordinate_supported P S hS Y hY t) t)
    (D.frame_supported P S hS _ (D.endpointAcceleration_supported P S hS Y hY t) t)

end Support

section Mean

variable (Y : CylinderL2 P U) (hY : average P Y = 0)

include hY

theorem endpointForcing_mean_zero (t : Icc (0 : ℝ) T) : average P (D.endpointForcing P Y t) = 0 := by
  rw [D.endpointForcing_apply P Y t,map_smul]
  change (2 : ℝ) • average P (fullOperatorMap P (D.Q₁ t) (T⁻¹ • Y)) = 0
  rw [average_fullOperator,map_smul,hY,smul_zero,map_zero,smul_zero]

theorem endpointCoordinate_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.endpointCoordinate P Y t) = 0 := by
  rw [D.endpointCoordinate_eq_const_sub P Y t,map_sub,map_smul,hY,smul_zero,
    D.velocityPath_mean_zero P (D.endpointForcing P Y) (D.endpointForcing_mean_zero P Y hY) t,sub_zero]

theorem endpointAcceleration_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.endpointAcceleration P Y t) = 0 := by
  rw [D.endpointAcceleration_eq_forced P Y,ContinuousMap.neg_apply,map_neg,
    D.accelerationPath_mean_zero P (D.endpointForcing P Y) (D.endpointForcing_mean_zero P Y hY) t,neg_zero]

theorem endpointVelocity_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.endpointVelocity P Y t) = 0 := by
  change average P (fullOperatorMap P (D.Q t) (D.endpointCoordinate P Y t)) = 0
  rw [average_fullOperator,D.endpointCoordinate_mean_zero P Y hY t,map_zero]

theorem endpointDerivative_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.endpointDerivative P Y t) = 0 := by
  change average P (fullOperatorMap P (D.Q₁ t) (D.endpointCoordinate P Y t)+
    fullOperatorMap P (D.Q t) (D.endpointAcceleration P Y t)) = 0
  rw [map_add,average_fullOperator,average_fullOperator,
    D.endpointCoordinate_mean_zero P Y hY t,D.endpointAcceleration_mean_zero P Y hY t,
    map_zero,map_zero,add_zero]

end Mean

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The actual source history with prescribed compact terminal displacement.
`Y.value` is an L² field of reference-plane coordinates. It is passed to
the constructed affine-endpoint inverse, not imposed as a solution law.
-/

noncomputable section

namespace EulerTransversePacketEndpoint

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderAngleAverage
  EulerVolterraConvolution EulerTransversePacketProvider EulerCylinderSmoothOrbit
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) (Y : InitialData P D)

def displacementPath : C(Icc (0 : ℝ) D.T,CylinderL2 P U) :=
  B.coefficients.endpointDisplacement P (Y.value : CylinderL2 P U)

def coordinatePath : C(Icc (0 : ℝ) D.T,CylinderL2 P U) :=
  B.coefficients.endpointCoordinate P (Y.value : CylinderL2 P U)

def coordinateDerivativePath : C(Icc (0 : ℝ) D.T,CylinderL2 P U) :=
  B.coefficients.endpointAcceleration P (Y.value : CylinderL2 P U)

def velocityPath : C(Icc (0 : ℝ) D.T,CylinderL2 P Space) :=
  B.coefficients.endpointVelocity P (Y.value : CylinderL2 P U)

def derivativePath : C(Icc (0 : ℝ) D.T,CylinderL2 P Space) :=
  B.coefficients.endpointDerivative P (Y.value : CylinderL2 P U)

theorem displacement_initial : displacementPath B Y ⟨0,le_rfl,D.T_pos.le⟩ = 0 :=
  B.coefficients.endpointDisplacement_initial P Y.value

theorem displacement_terminal : displacementPath B Y ⟨D.T,D.T_pos.le,le_rfl⟩ = Y.value :=
  B.coefficients.endpointDisplacement_terminal P Y.value

theorem coordinatePath_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (coordinatePath B Y)) :=
  B.coefficients.endpointCoordinate_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff Y.value Y.orbit

theorem coordinateDerivativePath_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (coordinateDerivativePath B Y)) :=
  B.coefficients.endpointAcceleration_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff Y.value Y.orbit

theorem velocityPath_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (velocityPath B Y)) :=
  B.coefficients.endpointVelocity_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff Y.value Y.orbit

theorem derivativePath_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (derivativePath B Y)) :=
  B.coefficients.endpointDerivative_orbit_contDiff P D.frame.translation_contDiff
    D.frameDerivative.translation_contDiff B.H.translation_contDiff Y.value Y.orbit

theorem displacementPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (displacementPath B Y))
      (coordinatePath B Y t) (Icc (0 : ℝ) D.T) t :=
  B.coefficients.endpointDisplacement_hasDerivWithinAt P Y.value t

theorem coordinatePath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (coordinatePath B Y))
      (coordinateDerivativePath B Y t) (Icc (0 : ℝ) D.T) t :=
  B.coefficients.endpointCoordinate_hasDerivWithinAt P Y.value t

theorem velocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (velocityPath B Y))
      (derivativePath B Y t) (Icc (0 : ℝ) D.T) t :=
  B.coefficients.endpointVelocity_hasDerivWithinAt P Y.value t

theorem coordinatePath_supported (t : Icc (0 : ℝ) D.T) :
    coordinatePath B Y t ∈ Supported P U D.support D.support_measurable :=
  B.coefficients.endpointCoordinate_supported P D.support D.support_measurable
    Y.value Y.value.property t

theorem velocityPath_supported (t : Icc (0 : ℝ) D.T) :
    velocityPath B Y t ∈ Supported P Space D.support D.support_measurable :=
  B.coefficients.endpointVelocity_supported P D.support D.support_measurable
    Y.value Y.value.property t

theorem derivativePath_supported (t : Icc (0 : ℝ) D.T) :
    derivativePath B Y t ∈ Supported P Space D.support D.support_measurable :=
  B.coefficients.endpointDerivative_supported P D.support D.support_measurable
    Y.value Y.value.property t

theorem coordinatePath_mean_zero (t : Icc (0 : ℝ) D.T) :
    average P (coordinatePath B Y t) = 0 :=
  B.coefficients.endpointCoordinate_mean_zero P Y.value Y.mean_zero t

theorem velocityPath_mean_zero (t : Icc (0 : ℝ) D.T) :
    average P (velocityPath B Y t) = 0 :=
  B.coefficients.endpointVelocity_mean_zero P Y.value Y.mean_zero t

theorem derivativePath_mean_zero (t : Icc (0 : ℝ) D.T) :
    average P (derivativePath B Y t) = 0 :=
  B.coefficients.endpointDerivative_mean_zero P Y.value Y.mean_zero t

def terminalInitial : InitialData P D where
  value := ⟨coordinatePath B Y ⟨D.T,D.T_pos.le,le_rfl⟩,
    coordinatePath_supported B Y _⟩
  orbit := (ContinuousMap.evalCLM ℝ ⟨D.T,D.T_pos.le,le_rfl⟩ :
    C(Icc (0 : ℝ) D.T,CylinderL2 P U) →L[ℝ] CylinderL2 P U).contDiff.comp
      (coordinatePath_orbit B Y)
  mean_zero := coordinatePath_mean_zero B Y _

theorem velocityPath_ae (t : Icc (0 : ℝ) D.T) :
    velocityPath B Y t =ᵐ[liftMeasure P] fun x => D.frame.field t x.1 (coordinatePath B Y t x) :=
  B.coefficients.endpointVelocity_ae P Y.value t

theorem balance_ae (t : Icc (0 : ℝ) D.T) :
    ∀ᵐ x ∂liftMeasure P,
      derivativePath B Y t x+D.M.field t x.1 (velocityPath B Y t x)+
        (-(2*⟪D.normal.field t x.1,D.M.field t x.1 (velocityPath B Y t x)⟫_ℝ)/
          ‖D.normal.field t x.1‖^2) • D.normal.field t x.1 = 0 :=
  B.coefficients.endpoint_physical_balance_ae P Y.value
    (fun t x => D.M.field t x) (fun t x => D.normal.field t x)
    (HistoryData.normal_ne_zero (D := D)) D.frame_tangent D.frame_range D.frame_strain t

end EulerTransversePacketEndpoint
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Restricting the time parameter of genuine smooth coefficient fields

Continuous precomposition keeps the actual spatial jets and has norm at
most one. In particular it does not enlarge the spatial factorial radius
when a source field is restricted to a history interval or shifted to a
forward interval.
-/

noncomputable section

namespace EulerMeanCoefficients

open EulerSmoothLimit
open scoped ContDiff BoundedContinuousFunction

variable {K L V : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace L] [CompactSpace L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (Space →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (Space →ᵇ (Space [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (Space →ᵇ (Space [×n]→L[ℝ] V)) := inferInstance

namespace SmoothCoefficientPath

/-- Actual time precomposition, including every spatial jet. -/
def comp (A : SmoothCoefficientPath K V) (φ : C(L,K)) : SmoothCoefficientPath L V where
  field := A.field.comp φ
  smooth t := A.smooth (φ t)
  jet n := (A.jet n).comp φ
  jet_eq n t x := A.jet_eq n (φ t) x

@[simp] theorem comp_apply (A : SmoothCoefficientPath K V) (φ : C(L,K)) (t : L) (x : Space) :
    (A.comp φ).field t x = A.field (φ t) x := rfl

theorem comp_norm_le (A : SmoothCoefficientPath K V) (φ : C(L,K)) :
    ‖(A.comp φ).field‖ ≤ ‖A.field‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  exact A.field.norm_coe_le_norm (φ t)

theorem comp_jet_norm_le (A : SmoothCoefficientPath K V) (φ : C(L,K)) (n : ℕ) :
    ‖(A.comp φ).jet n‖ ≤ ‖A.jet n‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  exact (A.jet n).norm_coe_le_norm (φ t)

theorem comp_translation (A : SmoothCoefficientPath K V) (φ : C(L,K)) (a : Space) :
    translateCoefficientPath (A.comp φ).field a =
      (translateCoefficientPath A.field a).comp φ := rfl

/-- A continuous change of time parameter preserves each literal spatial
derivative bound with exactly the same constant. -/
theorem comp_derivative_bound (A : SmoothCoefficientPath K V) (φ : C(L,K))
    (n : ℕ) (C : ℝ)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (A.field t : Space → V) x‖ ≤ C)
    (t : L) (x : Space) :
    ‖iteratedFDeriv ℝ n ((A.comp φ).field t : Space → V) x‖ ≤ C :=
  hb (φ t) x

theorem comp_translation_bound (A : SmoothCoefficientPath K V) (φ : C(L,K))
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ t x, ‖iteratedFDeriv ℝ n (A.field t : Space → V) x‖ ≤ C)
    (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (A.comp φ).field) a‖ ≤ C :=
  (A.comp φ).norm_iteratedFDeriv_translation_le n C hC
    (A.comp_derivative_bound φ n C hb) a

end SmoothCoefficientPath

end EulerMeanCoefficients

namespace EulerTimeIntervalRestriction

open Set EulerVolterraConvolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def initialInclusion (S τ : ℝ) (hτS : τ ≤ S) : C(Icc (0 : ℝ) τ,Icc (0 : ℝ) S) :=
  ⟨fun t => ⟨t,t.property.1,t.property.2.trans hτS⟩,
    continuous_subtype_val.subtype_mk _⟩

def tailInclusion (S τ : ℝ) (hτ : 0 ≤ τ) : C(Icc (0 : ℝ) (S-τ),Icc (0 : ℝ) S) :=
  ⟨fun t => ⟨τ+t,add_nonneg hτ t.property.1,by linarith [t.property.2]⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

def initialPath (S τ : ℝ) (hτS : τ ≤ S) : C(Icc (0 : ℝ) S,V) →L[ℝ] C(Icc (0 : ℝ) τ,V) :=
  ContinuousMap.compCLM ℝ V (initialInclusion S τ hτS)

def tailPath (S τ : ℝ) (hτ : 0 ≤ τ) : C(Icc (0 : ℝ) S,V) →L[ℝ] C(Icc (0 : ℝ) (S-τ),V) :=
  ContinuousMap.compCLM ℝ V (tailInclusion S τ hτ)

theorem initialPath_norm (S τ : ℝ) (hτS : τ ≤ S) : ‖initialPath (V := V) S τ hτS‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  exact A.norm_coe_le_norm _

theorem tailPath_norm (S τ : ℝ) (hτ : 0 ≤ τ) : ‖tailPath (V := V) S τ hτ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  exact A.norm_coe_le_norm _

theorem initial_extend (S τ : ℝ) (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτS : τ ≤ S)
    (A : C(Icc (0 : ℝ) S,V)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) :
    extendPath τ hτ (initialPath S τ hτS A) t = extendPath S hS A t := by
  simp only [extendPath, projIcc_of_mem hτ ht, initialPath, ContinuousMap.compCLM_apply,
    ContinuousMap.comp_apply, initialInclusion]
  rw [projIcc_of_mem hS ⟨ht.1,ht.2.trans hτS⟩]
  rfl

theorem tail_extend (S τ : ℝ) (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτS : τ ≤ S)
    (A : C(Icc (0 : ℝ) S,V)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (S-τ)) :
    extendPath (S-τ) (sub_nonneg.mpr hτS) (tailPath S τ hτ A) t = extendPath S hS A (τ+t) := by
  have hs : τ+t ∈ Icc (0 : ℝ) S := ⟨add_nonneg hτ ht.1,by linarith [ht.2]⟩
  simp only [extendPath, projIcc_of_mem (sub_nonneg.mpr hτS) ht, tailPath, ContinuousMap.compCLM_apply,
    ContinuousMap.comp_apply, tailInclusion, projIcc_of_mem hS hs]
  rfl

/-- A true within-time derivative restricts to the closed history interval. -/
theorem initialPath_hasDerivWithinAt (S τ : ℝ) (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτS : τ ≤ S)
    (A A₁ : C(Icc (0 : ℝ) S,V))
    (hd : ∀ t ∈ Icc (0 : ℝ) S, HasDerivWithinAt (extendPath S hS A)
      (extendPath S hS A₁ t) (Icc (0 : ℝ) S) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) :
    HasDerivWithinAt (extendPath τ hτ (initialPath S τ hτS A))
      (extendPath τ hτ (initialPath S τ hτS A₁) t) (Icc (0 : ℝ) τ) t := by
  rw [initial_extend S τ hS hτ hτS A₁ t ht]
  exact ((hd t ⟨ht.1,ht.2.trans hτS⟩).mono (Icc_subset_Icc le_rfl hτS)).congr_of_mem
    (fun s hs => initial_extend S τ hS hτ hτS A s hs) ht

/-- Translation of the time variable has derivative one, including the
within-derivatives at both ends of the forward interval. -/
theorem tailPath_hasDerivWithinAt (S τ : ℝ) (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτS : τ ≤ S)
    (A A₁ : C(Icc (0 : ℝ) S,V))
    (hd : ∀ t ∈ Icc (0 : ℝ) S, HasDerivWithinAt (extendPath S hS A)
      (extendPath S hS A₁ t) (Icc (0 : ℝ) S) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (S-τ)) :
    HasDerivWithinAt (extendPath (S-τ) (sub_nonneg.mpr hτS) (tailPath S τ hτ A))
      (extendPath (S-τ) (sub_nonneg.mpr hτS) (tailPath S τ hτ A₁) t) (Icc (0 : ℝ) (S-τ)) t := by
  have hm : MapsTo (fun s : ℝ => τ+s) (Icc (0 : ℝ) (S-τ)) (Icc (0 : ℝ) S) := by
    intro s hs
    exact ⟨add_nonneg hτ hs.1,by linarith [hs.2]⟩
  have hc := (hd (τ+t) (hm ht)).scomp t ((hasDerivAt_id t).const_add τ).hasDerivWithinAt hm
  rw [tail_extend S τ hS hτ hτS A₁ t ht]
  simpa only [one_smul] using hc.congr_of_mem
    (fun s hs => tail_extend S τ hS hτ hτS A s hs) ht

end EulerTimeIntervalRestriction
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual source data on the history and forward time intervals

These constructions restrict the given deformation and its inverse. The
time derivative follows by restriction or by the affine change t = τ+s;
spatial derivatives are retained literally by continuous precomposition.
-/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerTransverseSourceCoefficientPath EulerTimeIntervalRestriction EulerVolterraConvolution
  EulerBoundedFieldCalculus
open scoped BoundedContinuousFunction ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

namespace Data

variable (D : Data U)

/-- The prescribed source fields on [0,τ]. -/
def initial (τ : ℝ) (hτ : 0 < τ) (hτT : τ ≤ D.T) : Data U where
  T := τ
  T_pos := hτ
  support := D.support
  support_compact := D.support_compact
  m₀ := D.m₀
  m₀_unit := D.m₀_unit
  R := D.R
  F := D.F.comp (initialInclusion D.T τ hτT)
  F₁ := D.F₁.comp (initialInclusion D.T τ hτT)
  FInv := D.FInv.comp (initialInclusion D.T τ hτT)
  M := D.M.comp (initialInclusion D.T τ hτT)
  inverse_left t x v := D.inverse_left (initialInclusion D.T τ hτT t) x v
  inverse_right t x v := D.inverse_right (initialInclusion D.T τ hτT t) x v
  frame_time t ht x :=
    initialPath_hasDerivWithinAt D.T τ D.T_pos.le hτ.le hτT
      (pathEvaluation x D.F.field) (pathEvaluation x D.F₁.field)
      (fun s hs => D.frame_time s hs x) t ht
  strain_equation t x v := D.strain_equation (initialInclusion D.T τ hτT t) x v

/-- The prescribed source fields on [τ,T], with elapsed time starting at zero. -/
def tail (τ : ℝ) (hτ : 0 ≤ τ) (hτT : τ < D.T) : Data U where
  T := D.T-τ
  T_pos := sub_pos.mpr hτT
  support := D.support
  support_compact := D.support_compact
  m₀ := D.m₀
  m₀_unit := D.m₀_unit
  R := D.R
  F := D.F.comp (tailInclusion D.T τ hτ)
  F₁ := D.F₁.comp (tailInclusion D.T τ hτ)
  FInv := D.FInv.comp (tailInclusion D.T τ hτ)
  M := D.M.comp (tailInclusion D.T τ hτ)
  inverse_left t x v := D.inverse_left (tailInclusion D.T τ hτ t) x v
  inverse_right t x v := D.inverse_right (tailInclusion D.T τ hτ t) x v
  frame_time t ht x :=
    tailPath_hasDerivWithinAt D.T τ D.T_pos.le hτ hτT.le
      (pathEvaluation x D.F.field) (pathEvaluation x D.F₁.field)
      (fun s hs => D.frame_time s hs x) t ht
  strain_equation t x v := D.strain_equation (tailInclusion D.T τ hτ t) x v

@[simp] theorem initial_frame_apply (τ : ℝ) (hτ : 0 < τ) (hτT : τ ≤ D.T)
    (t : Icc (0 : ℝ) τ) (x : Space) (v : U) :
    (D.initial τ hτ hτT).frame.field t x v =
      D.frame.field (initialInclusion D.T τ hτT t) x v := rfl

@[simp] theorem tail_frame_apply (τ : ℝ) (hτ : 0 ≤ τ) (hτT : τ < D.T)
    (t : Icc (0 : ℝ) (D.T-τ)) (x : Space) (v : U) :
    (D.tail τ hτ hτT).frame.field t x v =
      D.frame.field (tailInclusion D.T τ hτ t) x v := rfl

theorem initial_inverseBound_le (τ : ℝ) (hτ : 0 < τ) (hτT : τ ≤ D.T) :
    (D.initial τ hτ hτT).inverseBound ≤ D.inverseBound := by
  change 1+‖(D.FInv.comp (initialInclusion D.T τ hτT)).field‖ ≤ 1+‖D.FInv.field‖
  linarith [D.FInv.comp_norm_le (initialInclusion D.T τ hτT)]

theorem tail_inverseBound_le (τ : ℝ) (hτ : 0 ≤ τ) (hτT : τ < D.T) :
    (D.tail τ hτ hτT).inverseBound ≤ D.inverseBound := by
  change 1+‖(D.FInv.comp (tailInclusion D.T τ hτ)).field‖ ≤ 1+‖D.FInv.field‖
  linarith [D.FInv.comp_norm_le (tailInclusion D.T τ hτ)]

end Data

namespace HistoryData

variable {D : Data U} (B : HistoryData D)

/-- The source Jacobi law and positivity remain valid on the actual history interval. -/
def initial (τ : ℝ) (hτ : 0 < τ) (hτT : τ ≤ D.T) : HistoryData (D.initial τ hτ hτT) where
  H := B.H.comp (initialInclusion D.T τ hτT)
  jacobi t ht x :=
    initialPath_hasDerivWithinAt D.T τ D.T_pos.le hτ.le hτT
      (pathEvaluation x D.F₁.field)
      (pathEvaluation x (-pathCompositionMap B.H.field D.F.field))
      (fun s hs => B.jacobi s hs x) t ht
  potential := B.potential
  potential_nonneg := B.potential_nonneg
  potential_bound t x v := B.potential_bound (initialInclusion D.T τ hτT t) x v
  small := by
    have hs : τ^2 ≤ D.T^2 := (sq_le_sq₀ hτ.le D.T_pos.le).mpr hτT
    have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 2))
      B.potential_nonneg
    exact hm.trans B.small

end HistoryData
end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! Time restriction and changes of time variable commute with actual smooth cylinder representatives. -/

noncomputable section

namespace EulerLpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerCylinderScalarPrimitive EulerMetricTransport EulerParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K L : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace L] [CompactSpace L]

section Paths

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem timeComp_orbit_contDiff (p : C(K,CylinderL2 P V))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) (φ : C(L,K)) :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (p.comp φ)) :=
  (ContinuousMap.compCLM ℝ (CylinderL2 P V) φ).contDiff.comp hp

theorem timeComp_norm (φ : C(L,K)) :
    ‖ContinuousMap.compCLM ℝ (CylinderL2 P V) φ‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg p)).2
  intro t
  exact p.norm_coe_le_norm (φ t)

theorem timeComp_block_le {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q : ℕ)
    (p : C(K,CylinderL2 P V)) (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
    (φ : C(L,K)) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => pathTranslate P b (p.comp φ)) n a ≤
      block directions q (fun b => pathTranslate P b p) n a :=
  (block_comp_clm_le directions q (ContinuousMap.compCLM ℝ (CylinderL2 P V) φ) _ hp n a).trans
    ((mul_le_mul_of_nonneg_right (timeComp_norm P φ) (block_nonneg directions q _ n a)).trans_eq
      (one_mul _))

end Paths

theorem pointField_timeComp (p : C(K,CylinderL2 P Space))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) (φ : C(L,K)) (t : L) :
    pointField P (p.comp φ) (timeComp_orbit_contDiff P p hp φ) t = pointField P p hp (φ t) := by
  apply Measure.eq_of_ae_eq
    ((pointField_ae P (p.comp φ) (timeComp_orbit_contDiff P p hp φ) t).symm.trans
      (pointField_ae P p hp (φ t)))
  · exact smoothField_continuous P _ (pointField_smooth P (p.comp φ) (timeComp_orbit_contDiff P p hp φ) t)
  · exact smoothField_continuous P _ (pointField_smooth P p hp (φ t))

theorem scalarPointField_timeComp (p : C(K,CylinderL2 P ℝ))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) (φ : C(L,K)) (t : L) :
    scalarPointField P (p.comp φ) (timeComp_orbit_contDiff P p hp φ) t =
      scalarPointField P p hp (φ t) :=
  Measure.eq_of_ae_eq
    ((scalarPointField_ae P (p.comp φ) (timeComp_orbit_contDiff P p hp φ) t).symm.trans
      (scalarPointField_ae P p hp (φ t)))
    (scalarPointField_continuous P (p.comp φ) (timeComp_orbit_contDiff P p hp φ) t)
    (scalarPointField_continuous P p hp (φ t))

end EulerLpCylinderTranslation
end
end EulerChunkUnit


