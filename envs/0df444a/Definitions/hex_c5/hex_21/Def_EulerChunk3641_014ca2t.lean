-- Prove2me | Definitions.hex_c5.hex_21.Def_EulerChunk3641_014ca2t
-- name    : EulerChunk3641_014ca2t
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T04:21:07.017464+00:00
-- url     : https://prove2.me/theorems/c5219ab5-9e18-59e6-a1a3-f0e2b1284a5f
-- title:
--   EulerChunk3641_014ca2t
-- statement:
--   EulerChunk3641_014ca2t is a chunk in the Euler comparator development, following the published EulerChunk3641_014bb2t chunk. It continues the transverse packet argument, importing only the published predecessor.

import Definitions.hex_ba.hex_62.Def_EulerChunk3641_014bb2t

section EulerChunkUnit

/-! The potential and slow curl of the actual transverse solution, with their genuine time derivatives. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerMeanCoefficients
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderSmoothOrbit EulerSourcePotentialCoefficient
  EulerPacketProfileRecursion EulerVolterraConvolution EulerMetricTransport
open scoped ContDiff BoundedContinuousFunction

namespace Data

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup PotentialField := inferInstance
private local instance : NormedSpace ℝ PotentialField := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,PotentialField) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,PotentialField) := inferInstance

abbrev potentialCoefficientPath :=
  potentialCoefficient D.normal D.normalLower D.normalLower_pos D.normal_lower

theorem potentialCoefficientPath_orbit :
    ContDiff ℝ ∞ (translateCoefficientPath D.potentialCoefficientPath) :=
  potentialCoefficient_translation_contDiff D.normal D.normalLower D.normalLower_pos D.normal_lower

theorem potentialCoefficientPath_time (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) (x : Space) :
    HasDerivWithinAt (fun r => extendPath D.T D.T_pos.le D.potentialCoefficientPath r x)
      (extendPath D.T D.T_pos.le D.potentialDerivative t x) (Icc (0 : ℝ) D.T) t := by
  exact (D.potential_hasDerivWithinAt ⟨t, ht⟩ x).congr_deriv
    (congrArg (fun s : Icc (0 : ℝ) D.T => D.potentialDerivative s x)
      (projIcc_of_mem D.T_pos.le ht).symm)

end Data

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
private local instance : NormedAddCommGroup (Supported P Space D.support D.support_measurable) := inferInstance
private local instance : NormedSpace ℝ (Supported P Space D.support D.support_measurable) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,LiftL2 P) := inferInstance

abbrev fullVelocityPath := includePath P D.support D.support_measurable (G.velocityPath I)
abbrev fullDerivativePath := includePath P D.support D.support_measurable (G.derivativePath I)

theorem fullVelocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (G.fullVelocityPath I))
      (G.fullDerivativePath I t) (Icc (0 : ℝ) D.T) t :=
  (Supported P Space D.support D.support_measurable).subtypeL.hasFDerivAt.comp_hasDerivWithinAt
    (t : ℝ) (G.velocityPath_time I t)

def potentialPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderPotential.potentialPath P D.potentialCoefficientPath (G.fullVelocityPath I)

def potentialTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderPotential.potentialDerivative P D.T D.potentialCoefficientPath D.potentialDerivative
    (G.fullVelocityPath I) (G.fullDerivativePath I)

theorem potentialPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (G.potentialPath I)) :=
  EulerCylinderPotential.potentialPath_orbit P D.potentialCoefficientPath D.potentialCoefficientPath_orbit
    (G.fullVelocityPath I) (G.velocityPath_orbit I)

theorem potentialTimePath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (G.potentialTimePath I)) :=
  EulerCylinderPotential.potentialDerivative_orbit P D.T D.potentialCoefficientPath D.potentialDerivative
    D.potentialCoefficientPath_orbit D.potentialDerivative_orbit
    (G.fullVelocityPath I) (G.fullDerivativePath I) (G.velocityPath_orbit I) (G.derivativePath_orbit I)

theorem potentialPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (G.potentialPath I))
      (G.potentialTimePath I t) (Icc (0 : ℝ) D.T) t :=
  EulerCylinderPotential.potentialPath_hasDerivWithinAt P D.T D.T_pos.le
    D.potentialCoefficientPath D.potentialDerivative (G.fullVelocityPath I) (G.fullDerivativePath I)
    D.potentialCoefficientPath_time (G.fullVelocityPath_time I) t

def correctorPath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderSlowCurl.path P D.FInv.field (G.potentialPath I)

def correctorTimePath : C(Icc (0 : ℝ) D.T,LiftL2 P) :=
  EulerCylinderSlowCurl.derivative P D.T D.FInv.field D.inverseDerivative
    (G.potentialPath I) (G.potentialTimePath I)

theorem correctorPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (G.correctorPath I)) :=
  EulerCylinderSlowCurl.path_orbit P D.FInv.field D.FInv.translation_contDiff
    (G.potentialPath I) (G.potentialPath_orbit I)

theorem correctorTimePath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (G.correctorTimePath I)) :=
  EulerCylinderSlowCurl.derivative_orbit P D.T D.FInv.field D.inverseDerivative
    D.FInv.translation_contDiff D.inverseDerivative_orbit (G.potentialPath I) (G.potentialTimePath I)
    (G.potentialPath_orbit I) (G.potentialTimePath_orbit I)

theorem correctorPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le (G.correctorPath I))
      (G.correctorTimePath I t) (Icc (0 : ℝ) D.T) t :=
  EulerCylinderSlowCurl.path_hasDerivWithinAt P D.T D.T_pos.le D.FInv.field D.inverseDerivative
    (G.potentialPath I) (G.potentialTimePath I) (G.potentialPath_orbit I) (G.potentialTimePath_orbit I)
    D.inverse_hasDerivWithinAt (G.potentialPath_time I) t

def corrector : VectorField := fun z =>
  pointField P (G.correctorPath I) (G.correctorPath_orbit I)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def correctorDerivative : VectorField := fun z =>
  pointField P (G.correctorTimePath I) (G.correctorTimePath_orbit I)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

theorem corrector_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    HasDerivWithinAt (fun r => G.corrector I (r,(x,θ)))
      (G.correctorDerivative I (t,(x,θ))) (Icc (0 : ℝ) D.T) t := by
  have h := pointField_hasDerivWithinAt P D.T D.T_pos.le (G.correctorPath I) (G.correctorTimePath I)
    (G.correctorPath_orbit I) (G.correctorTimePath_orbit I) (G.correctorPath_time I) t (x,(θ : AddCircle P))
  simpa only [corrector, correctorDerivative, Data.clamp, projIcc_of_mem D.T_pos.le t.property] using h

theorem fullVelocityPath_mean_zero (t : Icc (0 : ℝ) D.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, pointField P (G.fullVelocityPath I) (G.velocityPath_orbit I)
      t (x,(θ : AddCircle P))) = 0 := by
  simpa only [vector, EulerSourceCylinderClassical.field, Data.clamp_coe] using G.vector_mean_zero I t x

/-- This potential is exactly the manuscript's normalized angular integral of −m×A/|m|². -/
theorem potentialPath_eq_periodic (t : Icc (0 : ℝ) D.T) :
    pointField P (G.potentialPath I) (G.potentialPath_orbit I) t =
      EulerPacketPeriodicPotential.field P (fun x => D.normal.field t x)
        (pointField P (G.fullVelocityPath I) (G.velocityPath_orbit I) t) :=
  EulerCylinderPotential.potentialField_eq_periodic P D.potentialCoefficientPath
    D.potentialCoefficientPath_orbit (G.fullVelocityPath I) (G.velocityPath_orbit I)
    (G.fullVelocityPath_mean_zero I) (fun t x => D.normal.field t x)
    (potentialCoefficient_apply D.normal D.normalLower D.normalLower_pos D.normal_lower) t

/-- The stored corrector is the literal slow curl with the actual inverse deformation. -/
theorem corrector_formula (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.corrector I (t,(x,θ)) =
      EulerMeanBoundary.curlMatrix
        ((EulerLiftedWeakDerivative.fieldFDeriv P
          (pointField P (G.potentialPath I) (G.potentialPath_orbit I) t) (x,(θ : AddCircle P))).comp
          ((ContinuousLinearMap.inl ℝ Space ℝ).comp (D.FInv.field t x))) := by
  change EulerCylinderSlowCurl.field P D.FInv.field D.FInv.translation_contDiff
    (G.potentialPath I) (G.potentialPath_orbit I) (D.clamp t) (x,(θ : AddCircle P)) = _
  rw [Data.clamp_coe]
  exact EulerCylinderSlowCurl.field_formula P D.FInv.field D.FInv.translation_contDiff
    (G.potentialPath I) (G.potentialPath_orbit I) t (x,(θ : AddCircle P))

end Forcing
end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! Spatial support is preserved by the actual angular primitive, mixed derivative, and slow curl paths. -/

noncomputable section

namespace EulerCylinderLocalSupport

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerLiftedWeakDerivative EulerCylinderSmoothOrbit
  EulerLpSupportedSubspace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerLpCylinderRectangular EulerCylinderAnglePrimitive EulerCylinderPotential
open scoped ContDiff Topology BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] (S : Set Space) (hS : MeasurableSet S)

private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
private local instance : NormedAddCommGroup (Supported P Space S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported P Space S hS) := inferInstance

/-- Pure angular integration does not move the spatial support. -/
theorem primitive_supported (u : LiftL2 P) (hu : u ∈ Supported P Space S hS) :
    primitive P u ∈ Supported P Space S hS := by
  have hs (s : ℝ) : translate P (0,s) u ∈ Supported P Space S hS := by
    apply translate_mem P (0,s) S S hS hS _ ⟨u,hu⟩
    intro x hx
    change x+(0 : Space) ∈ S at hx
    simpa only [add_zero] using hx
  have hsk (s : ℝ) : kernelCurve P u s ∈ Supported P Space S hS :=
    (Supported P Space S hS).smul_mem s (hs s)
  let f : ℝ → Supported P Space S hS := fun s => ⟨kernelCurve P u s,hsk s⟩
  have hf : Continuous f := Continuous.subtype_mk (kernelCurve_continuous P u) _
  let v : Supported P Space S hS := P⁻¹ • (∫ s in (0 : ℝ)..P, f s)
  have he : (v : LiftL2 P) = primitive P u := by
    change (Supported P Space S hS).subtypeL (P⁻¹ • (∫ s in (0 : ℝ)..P, f s)) = _
    rw [map_smul, ← (Supported P Space S hS).subtypeL.intervalIntegral_comp_comm
      (hf.intervalIntegrable 0 P)]
    rfl
  rw [← he]
  exact v.property

omit hS [Fact (0 < P)] in
/-- Outside a closed spatial support, all local first derivatives vanish. -/
theorem fieldFDeriv_zero_outside (hSc : IsClosed S) (f : LiftDomain P → Space)
    (hf : ∀ x : LiftDomain P, x.1 ∉ S → f x = 0)
    (x : LiftDomain P) (hx : x.1 ∉ S) : fieldFDeriv P f x = 0 := by
  have hn : {a : LiftTangent | x.1+a.1 ∈ Sᶜ} ∈ 𝓝 (0 : LiftTangent) :=
    (hSc.isOpen_compl.preimage (continuous_const.add continuous_fst)).mem_nhds
      (by
        change x.1+(0 : LiftTangent).1 ∉ S
        simpa only [Prod.fst_zero, add_zero] using hx)
  have he : localFieldLift P f x =ᶠ[𝓝 (0 : LiftTangent)] (fun _ => (0 : Space)) := by
    filter_upwards [hn] with a ha
    exact hf (x.1+a.1,x.2+(a.2 : AddCircle P)) ha
  simpa only [fieldFDeriv, fderiv_const_apply] using he.fderiv_eq (𝕜 := ℝ)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p : C(K,LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

include hp in
theorem pointField_zero_outside (hSc : IsClosed S)
    (hs : ∀ t, p t ∈ Supported P Space S hS) (t : K) (x : LiftDomain P) (hx : x.1 ∉ S) :
    pointField P p hp t x = 0 := by
  rw [pointField_eq_representative]
  exact representative_zero_outside P S hS hSc (p t) _ (hs t) x hx

include hp in
theorem derivativePath_supported (hSc : IsClosed S)
    (hs : ∀ t, p t ∈ Supported P Space S hS) (i : Fin 4) (t : K) :
    derivativePath P p i t ∈ Supported P Space S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) _).mpr
  filter_upwards [pointField_ae P (derivativePath P p i) (derivativePath_orbit P p hp i) t]
    with x hx hnot
  rw [hx, pointField_derivativePath P p hp i t x,
    fieldFDeriv_zero_outside P S hSc (pointField P p hp t)
      (pointField_zero_outside P S hS p hp hSc hs t) x hnot, zero_apply]

theorem potentialPath_supported (B : C(K,Space →ᵇ Space →L[ℝ] Space))
    (hs : ∀ t, p t ∈ Supported P Space S hS) (t : K) :
    potentialPath P B p t ∈ Supported P Space S hS :=
  EulerLpOperatorField.full_mem (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS)
    (fieldLift P (B t)) ⟨primitive P (p t), primitive_supported P S hS (p t) (hs t)⟩

include hp in
theorem slowCurlPath_supported (G : C(K,Space →ᵇ Space →L[ℝ] Space)) (hSc : IsClosed S)
    (hs : ∀ t, p t ∈ Supported P Space S hS) (t : K) :
    EulerCylinderSlowCurl.path P G p t ∈ Supported P Space S hS := by
  change (∑ i : Fin 3, EulerCylinderSlowCurl.term P G p i) t ∈ Supported P Space S hS
  rw [ContinuousMap.sum_apply]
  apply (Supported P Space S hS).sum_mem
  intro i _
  exact EulerLpOperatorField.full_mem (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS)
    (fieldLift P (EulerPacketPiola.curlCoefficientPath i G t))
    ⟨derivativePath P p i.succ t, derivativePath_supported P S hS p hp hSc hs i.succ t⟩

end EulerCylinderLocalSupport
end
end EulerChunkUnit

section EulerChunkUnit

/-! Compact support of the actual transverse potential, corrector, and their time derivatives. -/

noncomputable section

namespace EulerTransversePacketProvider.Forcing

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerLpCylinderPaths EulerCylinderSmoothOrbit EulerCylinderLocalSupport EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

theorem potentialPath_supported (t : Icc (0 : ℝ) D.T) :
    G.potentialPath I t ∈ Supported P Space D.support D.support_measurable :=
  EulerCylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
    (G.fullVelocityPath I) D.potentialCoefficientPath (fun s => (G.velocityPath I s).property) t

theorem potentialTimePath_supported (t : Icc (0 : ℝ) D.T) :
    G.potentialTimePath I t ∈ Supported P Space D.support D.support_measurable := by
  apply (Supported P Space D.support D.support_measurable).add_mem
  · exact EulerCylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
      (G.fullVelocityPath I) D.potentialDerivative (fun s => (G.velocityPath I s).property) t
  · exact EulerCylinderLocalSupport.potentialPath_supported P D.support D.support_measurable
      (G.fullDerivativePath I) D.potentialCoefficientPath (fun s => (G.derivativePath I s).property) t

theorem correctorPath_supported (t : Icc (0 : ℝ) D.T) :
    G.correctorPath I t ∈ Supported P Space D.support D.support_measurable :=
  slowCurlPath_supported P D.support D.support_measurable (G.potentialPath I)
    (G.potentialPath_orbit I) D.FInv.field D.support_compact.isClosed (G.potentialPath_supported I) t

theorem correctorTimePath_supported (t : Icc (0 : ℝ) D.T) :
    G.correctorTimePath I t ∈ Supported P Space D.support D.support_measurable := by
  apply (Supported P Space D.support D.support_measurable).add_mem
  · exact slowCurlPath_supported P D.support D.support_measurable (G.potentialPath I)
      (G.potentialPath_orbit I) D.inverseDerivative D.support_compact.isClosed
      (G.potentialPath_supported I) t
  · exact slowCurlPath_supported P D.support D.support_measurable (G.potentialTimePath I)
      (G.potentialTimePath_orbit I) D.FInv.field D.support_compact.isClosed
      (G.potentialTimePath_supported I) t

theorem corrector_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    G.corrector I (t,(x,θ)) = 0 :=
  pointField_zero_outside P D.support D.support_measurable (G.correctorPath I) (G.correctorPath_orbit I)
    D.support_compact.isClosed (G.correctorPath_supported I) (D.clamp t) (x,(θ : AddCircle P)) hx

theorem correctorDerivative_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    G.correctorDerivative I (t,(x,θ)) = 0 :=
  pointField_zero_outside P D.support D.support_measurable (G.correctorTimePath I)
    (G.correctorTimePath_orbit I) D.support_compact.isClosed
    (G.correctorTimePath_supported I) (D.clamp t) (x,(θ : AddCircle P)) hx

theorem corrector_compact (t θ : ℝ) : HasCompactSupport (fun x => G.corrector I (t,(x,θ))) := by
  apply D.support_compact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ D.support_compact.isClosed
  intro x hx
  by_contra hn
  exact hx (G.corrector_zero_outside I t x hn θ)

theorem correctorDerivative_compact (t θ : ℝ) :
    HasCompactSupport (fun x => G.correctorDerivative I (t,(x,θ))) := by
  apply D.support_compact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ D.support_compact.isClosed
  intro x hx
  by_contra hn
  exact hx (G.correctorDerivative_zero_outside I t x hn θ)

end EulerTransversePacketProvider.Forcing
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual cylinder-path witnesses for the constructed transverse solution and corrector. -/

noncomputable section

namespace EulerTransversePacketProvider.Forcing

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketCylinderField
  EulerCylinderSmoothOrbit EulerLpCylinderPaths

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

def vectorField : Field P D.T (G.vector I) where
  path := G.fullVelocityPath I
  orbit := G.velocityPath_orbit I
  raw_eq t x θ := by
    change pointField P (G.fullVelocityPath I) (G.velocityPath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

def vectorDerivativeField : Field P D.T (G.vectorDerivative I) where
  path := G.fullDerivativePath I
  orbit := G.derivativePath_orbit I
  raw_eq t x θ := by
    change pointField P (G.fullDerivativePath I) (G.derivativePath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

theorem vectorField_time : TimeDerivative D.T_pos.le (G.vectorField I) (G.vectorDerivativeField I) :=
  G.fullVelocityPath_time I

def correctorField : Field P D.T (G.corrector I) where
  path := G.correctorPath I
  orbit := G.correctorPath_orbit I
  raw_eq t x θ := by
    change pointField P (G.correctorPath I) (G.correctorPath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

def correctorDerivativeField : Field P D.T (G.correctorDerivative I) where
  path := G.correctorTimePath I
  orbit := G.correctorTimePath_orbit I
  raw_eq t x θ := by
    change pointField P (G.correctorTimePath I) (G.correctorTimePath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

theorem correctorField_time :
    TimeDerivative D.T_pos.le (G.correctorField I) (G.correctorDerivativeField I) :=
  G.correctorPath_time I

theorem vectorField_supported (t : Icc (0 : ℝ) D.T) :
    (G.vectorField I).path t ∈ Supported P Space D.support D.support_measurable :=
  (G.velocityPath I t).property

theorem vectorDerivativeField_supported (t : Icc (0 : ℝ) D.T) :
    (G.vectorDerivativeField I).path t ∈ Supported P Space D.support D.support_measurable :=
  (G.derivativePath I t).property

theorem correctorField_supported (t : Icc (0 : ℝ) D.T) :
    (G.correctorField I).path t ∈ Supported P Space D.support D.support_measurable :=
  G.correctorPath_supported I t

theorem correctorDerivativeField_supported (t : Icc (0 : ℝ) D.T) :
    (G.correctorDerivativeField I).path t ∈ Supported P Space D.support D.support_measurable :=
  G.correctorTimePath_supported I t

end EulerTransversePacketProvider.Forcing
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The primary history has prescribed terminal displacement. Its actual
coordinate velocity at τ is the initial value of the homogeneous forward
solve. Both the physical velocity and its true derivative match at τ.
-/

noncomputable section

namespace EulerTransversePacketPrimary

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerCylinderSmoothOrbit EulerPacketProfileRecursion EulerTransversePacketProvider
  EulerVolterraConvolution
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

def zeroForcing (D : Data U) : Forcing P D (0 : VectorField) where
  path := 0
  path_orbit := by
    simpa only [map_zero] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : LiftTangent => (0 : C(Icc (0 : ℝ) D.T,LiftL2 P))))
  raw_eq t x θ := (pointField_zero_of_value_zero P _ _ t (by simp) (x,(θ : AddCircle P))).symm
  mean_zero _ := map_zero _

variable {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

def endpointData : InitialData P (D.initial τ hτ hτT.le) where
  value := Y.value
  orbit := Y.orbit
  mean_zero := Y.mean_zero

def forwardInitial : InitialData P (D.tail τ hτ.le hτT) where
  value := (EulerTransversePacketEndpoint.terminalInitial B (endpointData τ hτ hτT Y)).value
  orbit := (EulerTransversePacketEndpoint.terminalInitial B (endpointData τ hτ hτT Y)).orbit
  mean_zero := (EulerTransversePacketEndpoint.terminalInitial B (endpointData τ hτ hτT Y)).mean_zero

def pastVelocity : C(Icc (0 : ℝ) τ,LiftL2 P) :=
  EulerTransversePacketEndpoint.velocityPath B (endpointData τ hτ hτT Y)

def pastDerivative : C(Icc (0 : ℝ) τ,LiftL2 P) :=
  EulerTransversePacketEndpoint.derivativePath B (endpointData τ hτ hτT Y)

def futureVelocity : C(Icc (0 : ℝ) (D.T-τ),LiftL2 P) :=
  includePath P D.support D.support_measurable
    ((zeroForcing (D.tail τ hτ.le hτT)).velocityPath (forwardInitial τ hτ hτT B Y))

def futureDerivative : C(Icc (0 : ℝ) (D.T-τ),LiftL2 P) :=
  includePath P D.support D.support_measurable
    ((zeroForcing (D.tail τ hτ.le hτT)).derivativePath (forwardInitial τ hτ hτT B Y))

theorem pastVelocity_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (pastVelocity τ hτ hτT B Y)) :=
  EulerTransversePacketEndpoint.velocityPath_orbit B (endpointData τ hτ hτT Y)

theorem pastDerivative_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (pastDerivative τ hτ hτT B Y)) :=
  EulerTransversePacketEndpoint.derivativePath_orbit B (endpointData τ hτ hτT Y)

theorem futureVelocity_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (futureVelocity τ hτ hτT B Y)) :=
  (zeroForcing (D.tail τ hτ.le hτT)).velocityPath_orbit (forwardInitial τ hτ hτT B Y)

theorem futureDerivative_orbit : ContDiff ℝ ∞ (fun a => pathTranslate P a (futureDerivative τ hτ hτT B Y)) :=
  (zeroForcing (D.tail τ hτ.le hτT)).derivativePath_orbit (forwardInitial τ hτ hτT B Y)

theorem velocity_match : pastVelocity τ hτ hτT B Y ⟨τ,hτ.le,le_rfl⟩ =
    futureVelocity τ hτ hτT B Y ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  let th : Icc (0 : ℝ) τ := ⟨τ,hτ.le,le_rfl⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩
  have hQ : (D.initial τ hτ hτT.le).frame.field th = (D.tail τ hτ.le hτT).frame.field tf := by
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    change D.F.field ⟨τ,hτ.le,hτT.le⟩ x (D.R v : Space) =
      D.F.field ⟨τ+0,by linarith,by linarith⟩ x (D.R v : Space)
    simp only [add_zero]
  change fullOperatorMap P ((D.initial τ hτ hτT.le).frame.field th)
    (EulerTransversePacketEndpoint.coordinatePath B (endpointData τ hτ hτT Y) th) =
      fullOperatorMap P ((D.tail τ hτ.le hτT).frame.field tf)
        (((zeroForcing (D.tail τ hτ.le hτT)).coordinatePath (forwardInitial τ hτ hτT B Y) tf) :
          CylinderL2 P U)
  dsimp only [tf]
  erw [Forcing.coordinatePath_initial,hQ]
  rfl

theorem past_balance_ae (t : Icc (0 : ℝ) τ) :
    ∀ᵐ x ∂liftMeasure P,
      pastDerivative τ hτ hτT B Y t x+
        (D.initial τ hτ hτT.le).M.field t x.1 (pastVelocity τ hτ hτT B Y t x)+
        (-(2*⟪(D.initial τ hτ hτT.le).normal.field t x.1,
          (D.initial τ hτ hτT.le).M.field t x.1 (pastVelocity τ hτ hτT B Y t x)⟫_ℝ)/
          ‖(D.initial τ hτ hτT.le).normal.field t x.1‖^2) •
            (D.initial τ hτ hτT.le).normal.field t x.1 = 0 :=
  EulerTransversePacketEndpoint.balance_ae B (endpointData τ hτ hτT Y) t

theorem future_balance_ae (t : Icc (0 : ℝ) (D.T-τ)) :
    ∀ᵐ x ∂liftMeasure P,
      futureDerivative τ hτ hτT B Y t x+
        (D.tail τ hτ.le hτT).M.field t x.1 (futureVelocity τ hτ hτT B Y t x)+
        (-(2*⟪(D.tail τ hτ.le hτT).normal.field t x.1,
          (D.tail τ hτ.le hτT).M.field t x.1 (futureVelocity τ hτ hτT B Y t x)⟫_ℝ)/
          ‖(D.tail τ hτ.le hτT).normal.field t x.1‖^2) •
            (D.tail τ hτ.le hτT).normal.field t x.1 = 0 := by
  let Df := D.tail τ hτ.le hτT
  have hh := EulerSourceCylinderEquation.velocity_balance_ae P D.support D.support_measurable
    Df.T Df.T_pos.le Df.frame Df.frameDerivative Df.frameLower Df.frameLower_pos Df.frame_lower
    (zeroForcing Df).path (forwardInitial τ hτ hτT B Y).value
    (fun t x => Df.M.field t x) (fun t x => Df.normal.field t x)
    (HistoryData.normal_ne_zero (D := Df)) Df.frame_tangent Df.frame_range Df.frame_strain t
  filter_upwards [hh,Lp.coeFn_zero Space 2 (liftMeasure P)] with x hx hz
  change futureDerivative τ hτ hτT B Y t x+Df.M.field t x.1 (futureVelocity τ hτ hτT B Y t x)+
    ((⟪Df.normal.field t x.1,(0 : LiftL2 P) x⟫_ℝ-
      2*⟪Df.normal.field t x.1,Df.M.field t x.1 (futureVelocity τ hτ hτT B Y t x)⟫_ℝ)/
      ‖Df.normal.field t x.1‖^2) • Df.normal.field t x.1 = (0 : LiftL2 P) x at hx
  simpa only [hz,Pi.zero_apply,inner_zero_right,zero_sub] using hx

theorem derivative_match : pastDerivative τ hτ hτT B Y ⟨τ,hτ.le,le_rfl⟩ =
    futureDerivative τ hτ hτT B Y ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  let th : Icc (0 : ℝ) τ := ⟨τ,hτ.le,le_rfl⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩
  have hM : (D.initial τ hτ hτT.le).M.field th = (D.tail τ hτ.le hτT).M.field tf :=
    EulerTransversePacketJoin.source_coefficient_match τ hτ hτT D.M
  have hm : (D.initial τ hτ hτT.le).normal.field th = (D.tail τ hτ.le hτT).normal.field tf :=
    EulerTransversePacketJoin.normal_match τ hτ hτT
  have hh := past_balance_ae τ hτ hτT B Y th
  rw [hM,hm,velocity_match τ hτ hτT B Y] at hh
  apply Lp.ext
  filter_upwards [hh,future_balance_ae τ hτ hτT B Y tf] with x hx hy
  exact add_right_cancel (add_right_cancel (hx.trans hy.symm))

theorem pastVelocity_time (t : Icc (0 : ℝ) τ) :
    HasDerivWithinAt (extendPath τ hτ.le (pastVelocity τ hτ hτT B Y))
      (pastDerivative τ hτ hτT B Y t) (Icc (0 : ℝ) τ) t :=
  EulerTransversePacketEndpoint.velocityPath_time B (endpointData τ hτ hτT Y) t

theorem futureVelocity_time (t : Icc (0 : ℝ) (D.T-τ)) :
    HasDerivWithinAt (extendPath (D.T-τ) (sub_pos.mpr hτT).le (futureVelocity τ hτ hτT B Y))
      (futureDerivative τ hτ hτT B Y t) (Icc (0 : ℝ) (D.T-τ)) t :=
  (zeroForcing (D.tail τ hτ.le hτT)).vectorField_time (forwardInitial τ hτ hτT B Y) t

end EulerTransversePacketPrimary
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine first-order evolution paths glue through a matching interior trace. -/

noncomputable section

namespace EulerTimeIntervalGlue

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def glue (τ : ℝ) (f g : ℝ → E) (t : ℝ) : E := if t ≤ τ then f t else g t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glue_left (τ : ℝ) (f g : ℝ → E) (t : ℝ) (ht : t ≤ τ) : glue τ f g t=f t := by
  simp only [glue, ht, ite_true]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glue_right (τ : ℝ) (f g : ℝ → E) (hmatch : f τ=g τ) (t : ℝ) (ht : τ ≤ t) :
    glue τ f g t=g t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simpa only [glue, le_refl, ite_true] using hmatch
  · simp only [glue, not_le.mpr h, ite_false]

omit [NormedSpace ℝ E] in
theorem glue_continuous (τ : ℝ) (f g : ℝ → E) (hmatch : f τ=g τ)
    (hf : Continuous f) (hg : Continuous g) : Continuous (glue τ f g) := by
  apply Continuous.if_le hf hg continuous_id continuous_const
  intro t ht
  change t=τ at ht
  subst t
  exact hmatch

/-- Matching the value and derivative gives the genuine derivative even at the joining time. -/
theorem glue_hasDerivWithinAt (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (f g f' g' : ℝ → E) (hmatch : f τ=g τ) (hmatch' : f' τ=g' τ)
    (hf : ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (f' t) (Icc 0 τ) t)
    (hg : ∀ t ∈ Icc τ S, HasDerivWithinAt g (g' t) (Icc τ S) t)
    (t : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (glue τ f g) (glue τ f' g' t) (Icc 0 S) t := by
  rcases lt_trichotomy t τ with hlt | heq | hgt
  · have hlocal : Icc (0 : ℝ) τ ∈ 𝓝[Icc 0 S] t := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin]
        with x hx hxs
      exact ⟨hxs.1, hx.le⟩
    have he : glue τ f g =ᶠ[𝓝[Icc 0 S] t] f := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with x hx
      exact glue_left τ f g x hx.le
    rw [glue_left τ f' g' t hlt.le]
    exact ((hf t ⟨ht.1,hlt.le⟩).mono_of_mem_nhdsWithin hlocal).congr_of_eventuallyEq
      he (glue_left τ f g t hlt.le)
  · subst t
    have hl : HasDerivWithinAt (glue τ f g) (f' τ) (Icc 0 τ) τ :=
      (hf τ ⟨hτ0,le_rfl⟩).congr_of_mem
        (fun x hx => glue_left τ f g x hx.2) ⟨hτ0,le_rfl⟩
    have hr : HasDerivWithinAt (glue τ f g) (f' τ) (Icc τ S) τ := by
      rw [hmatch']
      exact (hg τ ⟨le_rfl,hτS⟩).congr_of_mem
        (fun x hx => glue_right τ f g hmatch x hx.1) ⟨le_rfl,hτS⟩
    have hunion : Icc (0 : ℝ) τ ∪ Icc τ S=Icc 0 S := by
      ext x
      simp only [mem_union, mem_Icc]
      constructor
      · rintro (h | h) <;> constructor <;> linarith
      · intro h
        by_cases hx : x ≤ τ
        · exact Or.inl ⟨h.1,hx⟩
        · exact Or.inr ⟨(not_le.mp hx).le,h.2⟩
    rw [glue_left τ f' g' τ le_rfl]
    simpa only [hunion] using hl.union hr
  · have hlocal : Icc τ S ∈ 𝓝[Icc 0 S] t := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin]
        with x hx hxs
      exact ⟨hx.le,hxs.2⟩
    have he : glue τ f g =ᶠ[𝓝[Icc 0 S] t] g := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)] with x hx
      exact glue_right τ f g hmatch x hx.le
    rw [glue_right τ f' g' hmatch' t hgt.le]
    exact ((hg t ⟨hgt.le,ht.2⟩).mono_of_mem_nhdsWithin hlocal).congr_of_eventuallyEq
      he (glue_right τ f g hmatch t hgt.le)

/-- For the same first-order equation the derivative matching follows from value matching. -/
theorem glue_evolution (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (f g : ℝ → E) (rhs : ℝ → E → E) (hmatch : f τ=g τ)
    (hf : ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (rhs t (f t)) (Icc 0 τ) t)
    (hg : ∀ t ∈ Icc τ S, HasDerivWithinAt g (rhs t (g t)) (Icc τ S) t)
    (t : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (glue τ f g) (rhs t (glue τ f g t)) (Icc 0 S) t := by
  have h := glue_hasDerivWithinAt S τ hτ0 hτS f g (fun s => rhs s (f s))
    (fun s => rhs s (g s)) hmatch (congrArg (rhs τ) hmatch) hf hg t ht
  have he : glue τ (fun s => rhs s (f s)) (fun s => rhs s (g s)) t=rhs t (glue τ f g t) := by
    by_cases hx : t ≤ τ <;> simp only [glue, hx, ite_true, ite_false]
  exact he ▸ h

omit [NormedSpace ℝ E] in
/-- Joining the intervals does not change a shared pointwise time-profile bound. -/
theorem glue_weighted_bound (S τ : ℝ) (f g : ℝ → E) (γ : ℝ → ℝ) (C : ℝ)
    (hf : ∀ t ∈ Icc 0 τ, ‖f t‖ ≤ C*γ t)
    (hg : ∀ t ∈ Icc τ S, ‖g t‖ ≤ C*γ t)
    (t : ℝ) (ht : t ∈ Icc 0 S) : ‖glue τ f g t‖ ≤ C*γ t := by
  by_cases h : t ≤ τ
  · rw [glue_left τ f g t h]
    exact hf t ⟨ht.1,h⟩
  · simp only [glue, h, ite_false]
    exact hg t ⟨(not_le.mp h).le,ht.2⟩

end EulerTimeIntervalGlue
end
end EulerChunkUnit


