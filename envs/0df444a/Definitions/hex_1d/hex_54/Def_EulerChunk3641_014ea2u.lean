-- Prove2me | Definitions.hex_1d.hex_54.Def_EulerChunk3641_014ea2u
-- name    : EulerChunk3641_014ea2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T06:55:24.264946+00:00
-- url     : https://prove2.me/theorems/1d544831-5552-5058-a56b-a6e04966c2a4
-- title:
--   EulerChunk3641_014ea2u
-- statement:
--   EulerChunk3641_014ea2u is a chunk in the Euler development, following the published EulerChunk3641_014db2t chunk. It continues the argument, importing only that published predecessor chunk.

import Definitions.hex_05.hex_e3.Def_EulerChunk3641_014db2t

section EulerChunkUnit

/-! Literal joint parity is equivalent to parity of an actual cylinder-path witness. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerMetricTransport EulerCylinderFieldReflection EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

theorem reflection_eq_of_raw_parity (c : ℝ) (t : Icc (0 : ℝ) T)
    (h : ∀ x θ, raw (t,(-x,-θ)) = c • raw (t,(x,θ))) :
    reflection P (G.path t) = c • G.path t := by
  apply reflection_of_representative P (G.path t) (pointField P G.path G.orbit t)
    (pointField_ae P G.path G.orbit t) c
  rintro ⟨x,z⟩
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z
  have he := h x θ
  rw [G.raw_eq t (-x) (-θ), G.raw_eq t x θ] at he
  simpa only [AddCircle.coe_neg,hθ,Prod.neg_mk] using he

theorem raw_parity_of_reflection (c : ℝ) (t : Icc (0 : ℝ) T)
    (h : reflection P (G.path t) = c • G.path t) (x : Space) (θ : ℝ) :
    raw (t,(-x,-θ)) = c • raw (t,(x,θ)) := by
  have he := representative_of_reflection P (G.path t) (pointField P G.path G.orbit t)
    (pointField_ae P G.path G.orbit t)
    (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)) c h (x,(θ : AddCircle P))
  rw [G.raw_eq t (-x) (-θ), G.raw_eq t x θ]
  simpa only [AddCircle.coe_neg,Prod.neg_mk] using he

theorem reflection_neg_of_raw_odd (t : Icc (0 : ℝ) T)
    (h : ∀ x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ))) :
    reflection P (G.path t) = -G.path t := by
  have he := G.reflection_eq_of_raw_parity (-1) t (by simpa only [neg_one_smul] using h)
  simpa only [neg_one_smul] using he

theorem raw_odd_of_reflection_neg (t : Icc (0 : ℝ) T)
    (h : reflection P (G.path t) = -G.path t) (x : Space) (θ : ℝ) :
    raw (t,(-x,-θ)) = -raw (t,(x,θ)) := by
  have he := G.raw_parity_of_reflection (-1) t (by simpa only [neg_one_smul] using h) x θ
  simpa only [neg_one_smul] using he

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual potential and slow curl preserve the zero angular mean required by the packet recursion. -/

noncomputable section

namespace EulerCylinderCorrectorMeanZero

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerCylinderAngleAverage
  EulerCylinderAnglePrimitive EulerCylinderPotential EulerCylinderSlowCurl
  EulerParameterWordGevrey EulerCylinderSobolev
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

theorem average_primitive (u : LiftL2 P) :
    average P (primitive P u) = primitive P (average P u) :=
  average_intertwines P (primitive P) (fun s v => primitive_mixed_translation P (0,s) v) u

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

omit [CompactSpace K] in
theorem pathAverage_primitive (p : C(K,LiftL2 P)) :
    pathAverage P (pathPrimitive P p) = pathPrimitive P (pathAverage P p) := by
  apply ContinuousMap.ext
  intro t
  exact average_primitive P (p t)

theorem derivativePath_zero (i : Fin 4) : derivativePath P (0 : C(K,LiftL2 P)) i = 0 := by
  simp only [derivativePath, wordPath, map_zero, wordDerivative, iteratedFDeriv_one_apply,
    fderiv_const_apply, zero_apply]

variable (p : C(K,LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

include hp in
theorem pathAverage_derivativePath (i : Fin 4) :
    pathAverage P (derivativePath P p i) = derivativePath P (pathAverage P p) i := by
  have he : (fun a : LiftTangent => pathTranslate P a (pathAverage P p)) =
      pathAverage P ∘ (fun a : LiftTangent => pathTranslate P a p) :=
    funext (fun a => (pathAverage_translation P a p).symm)
  have hw := wordDerivative_comp_clm
    (P := LiftTangent) (E := C(K,LiftL2 P)) (F := C(K,LiftL2 P))
    standardDirection (pathAverage (K := K) (V := Space) P)
    (fun a : LiftTangent => pathTranslate P a p) hp (fun _ : Fin 1 => i) 0
  simpa only [derivativePath, wordPath, he] using hw.symm

theorem pathAverage_potentialPath (B : C(K,Space →ᵇ Space →L[ℝ] Space)) :
    pathAverage P (potentialPath P B p) = potentialPath P B (pathAverage P p) := by
  unfold potentialPath
  rw [pathAverage_fullMultiplier, pathAverage_primitive]

theorem potentialPath_mean_zero (B : C(K,Space →ᵇ Space →L[ℝ] Space))
    (hz : pathAverage P p = 0) : pathAverage P (potentialPath P B p) = 0 := by
  rw [pathAverage_potentialPath, hz]
  simp only [potentialPath, map_zero]

include hp in
theorem pathAverage_slowCurl (G : C(K,Space →ᵇ Space →L[ℝ] Space)) :
    pathAverage P (path P G p) = path P G (pathAverage P p) := by
  unfold path
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  rw [pathAverage_fullMultiplier, pathAverage_derivativePath P p hp]

include hp in
theorem slowCurl_mean_zero (G : C(K,Space →ᵇ Space →L[ℝ] Space))
    (hz : pathAverage P p = 0) : pathAverage P (path P G p) = 0 := by
  rw [pathAverage_slowCurl P p hp G, hz]
  simp only [path, term, derivativePath_zero, map_zero, Finset.sum_const_zero]

end EulerCylinderCorrectorMeanZero
end
end EulerChunkUnit

section EulerChunkUnit

/-! Zero angular mean of the actual transverse potential, corrector, and time derivatives. -/

noncomputable section

namespace EulerTransversePacketProvider.Forcing

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerLpCylinderPaths EulerCylinderSmoothOrbit EulerCylinderAngleAverage
  EulerCylinderCorrectorMeanZero EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

theorem fullVelocityPath_average_zero : pathAverage P (G.fullVelocityPath I) = 0 :=
  (pathAverage_eq_zero_iff P (G.fullVelocityPath I) (G.velocityPath_orbit I)).mpr
    (G.fullVelocityPath_mean_zero I)

theorem fullDerivativePath_average_zero : pathAverage P (G.fullDerivativePath I) = 0 := by
  apply ContinuousMap.ext
  intro t
  exact EulerSourceCylinderEquation.velocityDerivative_average_zero P D.support D.support_measurable
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value G.mean_zero I.mean_zero t

theorem potentialPath_average_zero : pathAverage P (G.potentialPath I) = 0 :=
  potentialPath_mean_zero P (G.fullVelocityPath I) D.potentialCoefficientPath
    (G.fullVelocityPath_average_zero I)

theorem potentialTimePath_average_zero : pathAverage P (G.potentialTimePath I) = 0 := by
  rw [potentialTimePath, EulerCylinderPotential.potentialDerivative, map_add,
    potentialPath_mean_zero P (G.fullVelocityPath I) D.potentialDerivative (G.fullVelocityPath_average_zero I),
    potentialPath_mean_zero P (G.fullDerivativePath I) D.potentialCoefficientPath (G.fullDerivativePath_average_zero I),
    add_zero]

theorem correctorPath_average_zero : pathAverage P (G.correctorPath I) = 0 :=
  slowCurl_mean_zero P (G.potentialPath I) (G.potentialPath_orbit I) D.FInv.field
    (G.potentialPath_average_zero I)

theorem correctorTimePath_average_zero : pathAverage P (G.correctorTimePath I) = 0 := by
  rw [correctorTimePath, EulerCylinderSlowCurl.derivative, map_add,
    slowCurl_mean_zero P (G.potentialPath I) (G.potentialPath_orbit I) D.inverseDerivative
      (G.potentialPath_average_zero I),
    slowCurl_mean_zero P (G.potentialTimePath I) (G.potentialTimePath_orbit I) D.FInv.field
      (G.potentialTimePath_average_zero I), add_zero]

theorem corrector_mean_zero (t : ℝ) (x : Space) :
    (∫ θ in (0 : ℝ)..P, G.corrector I (t,(x,θ))) = 0 :=
  (pathAverage_eq_zero_iff P (G.correctorPath I) (G.correctorPath_orbit I)).mp
    (G.correctorPath_average_zero I) (D.clamp t) x

theorem correctorDerivative_mean_zero (t : ℝ) (x : Space) :
    (∫ θ in (0 : ℝ)..P, G.correctorDerivative I (t,(x,θ))) = 0 :=
  (pathAverage_eq_zero_iff P (G.correctorTimePath I) (G.correctorTimePath_orbit I)).mp
    (G.correctorTimePath_average_zero I) (D.clamp t) x

end EulerTransversePacketProvider.Forcing
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal raw-field corrector operator used by the recursive packet definition. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerPacketProfileRecursion
  EulerPacketCylinderField EulerCylinderSmoothOrbit EulerSourcePotentialCoefficient
  EulerMetricTransport

namespace Data

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

/-- The specified mean-zero angular primitive, applied directly to a raw field. -/
def rawPotential (P : ℝ) (A : VectorField) : VectorField := fun z =>
  EulerPacketAngularPotential.potential P (D.normal.field (D.clamp z.1) z.2.1)
    (fun θ => A (z.1,(z.2.1,θ))) z.2.2

/-- The actual slow curl in deformation coordinates; this defines a total raw-field operator. -/
def curlCorrector (P : ℝ) (A : VectorField) : VectorField := fun z =>
  EulerMeanBoundary.curlMatrix
    ((fderiv ℝ (fun y : LiftTangent => D.rawPotential P A (z.1,y)) z.2).comp
      ((ContinuousLinearMap.inl ℝ Space ℝ).comp (D.FInv.field (D.clamp z.1) z.2.1)))

end Data

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

theorem rawPotential_eq (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    D.rawPotential P (G.vector I) (t,(x,θ)) =
      pointField P (G.potentialPath I) (G.potentialPath_orbit I) t (x,(θ : AddCircle P)) := by
  have he : (fun s : ℝ => G.vector I (t,(x,s))) = fun s : ℝ =>
      pointField P (G.fullVelocityPath I) (G.velocityPath_orbit I) t (x,(s : AddCircle P)) :=
    funext (fun s => (G.vectorField I).raw_eq t x s)
  rw [Data.rawPotential, Data.clamp_coe, he]
  exact (EulerCylinderPotential.potentialField_source_formula P D.potentialCoefficientPath
    D.potentialCoefficientPath_orbit (G.fullVelocityPath I) (G.velocityPath_orbit I)
    (G.fullVelocityPath_mean_zero I) (fun t x => D.normal.field t x)
    (potentialCoefficient_apply D.normal D.normalLower D.normalLower_pos D.normal_lower) t x θ).symm

theorem curlCorrector_eq (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    D.curlCorrector P (G.vector I) (t,(x,θ)) = G.corrector I (t,(x,θ)) := by
  have he : (fun y : LiftTangent => D.rawPotential P (G.vector I) (t,y)) =
      fun y : LiftTangent => pointField P (G.potentialPath I) (G.potentialPath_orbit I)
        t (y.1,(y.2 : AddCircle P)) := funext (fun y => G.rawPotential_eq I t y.1 y.2)
  rw [Data.curlCorrector, Data.clamp_coe, he, coverField_fderiv, G.corrector_formula I t x θ]

/-- The literal recursion operator has the already-constructed continuous L² witness. -/
def curlCorrectorField : Field P D.T (D.curlCorrector P (G.vector I)) where
  path := G.correctorPath I
  orbit := G.correctorPath_orbit I
  raw_eq t x θ := (G.curlCorrector_eq I t x θ).trans ((G.correctorField I).raw_eq t x θ)

theorem curlCorrectorField_time :
    TimeDerivative D.T_pos.le (G.curlCorrectorField I) (G.correctorDerivativeField I) :=
  G.correctorPath_time I

theorem curlCorrector_mean_zero (t : Icc (0 : ℝ) D.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, D.curlCorrector P (G.vector I) (t,(x,θ))) = 0 := by
  have he : (fun θ => D.curlCorrector P (G.vector I) (t,(x,θ))) =
      fun θ => G.corrector I (t,(x,θ)) := funext (fun θ => G.curlCorrector_eq I t x θ)
  rw [he]
  exact G.corrector_mean_zero I t x

end Forcing
end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! The normalized angular primitive reverses joint reflection parity. -/

noncomputable section

namespace EulerAngleMeanZeroPrimitive

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem primitive_neg (P : ℝ) (f : ℝ → E) :
    primitive P (fun θ => -f θ)=fun θ => -primitive P f θ := by
  funext θ
  simp only [primitive, rawPrimitive, intervalIntegral.integral_neg, smul_neg]
  abel

/-- Reflection of the argument contributes one minus sign to a primitive. -/
theorem primitive_reflection (P : ℝ) (hP : P ≠ 0) (f : ℝ → E) (hf : Continuous f)
    (hper : Function.Periodic f P) (hmean : ∫ θ in 0..P, f θ=0) :
    primitive P (fun θ => -f (-θ))=fun θ => primitive P f (-θ) := by
  symm
  apply primitive_unique P hP (fun θ => -f (-θ)) (hf.comp continuous_neg).neg
  · intro θ
    simpa only [Function.comp_def, id_eq, neg_smul, one_smul] using
      (primitive_hasDerivAt P f hf (-θ)).scomp θ ((hasDerivAt_id θ).neg)
  · rw [intervalIntegral.integral_comp_neg, neg_zero]
    have h := (primitive_periodic P f hf hper hmean).intervalIntegral_add_eq (-P) 0
    simp only [neg_add_cancel, zero_add] at h
    exact h.trans (primitive_mean_zero P hP f hf)

end EulerAngleMeanZeroPrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-! Jointly odd transverse profiles give the actual jointly even vector potential. -/

noncomputable section

namespace EulerPacketAngularPotential

open EulerSmoothLimit EulerPacketCrossProduct EulerAngleMeanZeroPrimitive MeasureTheory

theorem potential_joint_even (P : ℝ) (hP : P ≠ 0) (m : Space → Space)
    (A : Space → ℝ → Space) (hm : ∀ x, m (-x)=m x)
    (hA : ∀ x, Continuous (A x)) (hper : ∀ x, Function.Periodic (A x) P)
    (hmean : ∀ x, ∫ θ in 0..P, A x θ=0)
    (hodd : ∀ x θ, A (-x) (-θ)=-A x θ) (x : Space) (θ : ℝ) :
    potential P (m (-x)) (A (-x)) (-θ)=potential P (m x) (A x) θ := by
  let f : ℝ → Space := fun s => potentialMultiplier (m x) (A x s)
  have hf : Continuous f := (potentialMultiplier (m x)).continuous.comp (hA x)
  have hp : Function.Periodic f P := fun s => congrArg (potentialMultiplier (m x)) (hper x s)
  have hz : (∫ s in 0..P, f s)=0 := by
    change (∫ s in 0..P, potentialMultiplier (m x) (A x s))=0
    rw [(potentialMultiplier (m x)).intervalIntegral_comp_comm ((hA x).intervalIntegrable 0 P),
      hmean x, map_zero]
  have he : (fun s => potentialMultiplier (m (-x)) (A (-x) s))=fun s => -f (-s) := by
    funext s
    rw [hm]
    have ha : A (-x) s=-A x (-s) := by simpa only [neg_neg] using hodd x (-s)
    rw [ha, map_neg]
  change primitive P (fun s => potentialMultiplier (m (-x)) (A (-x) s)) (-θ)=primitive P f θ
  rw [he, primitive_reflection P hP f hf hp hz]
  simp only [neg_neg]

end EulerPacketAngularPotential
end
end EulerChunkUnit


