-- Prove2me | Definitions.hex_a9.hex_af.Def_EulerChunk3641_013ba2
-- name    : EulerChunk3641_013ba2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:17:49.06825+00:00
-- url     : https://prove2.me/theorems/a9af7c8a-46a2-52f3-9ad1-fab538d43bfa
-- title:
--   EulerChunk3641_013ba2
-- statement:
--   EulerChunk3641_013ba2 is the next chunk in the Euler comparator development, following the published chunks 013a2 and 013bz2. It continues the analytic construction from the staged chunk 013ba apart from the updated predecessor imports to 013a2 and 013bz2.
-- source:
--   Local v4.33.1 port; see handoffs/euler/013ba2/chunk_013ba2.lean (gate run179).

import Definitions.hex_ba.hex_f4.Def_EulerChunk3641_013a2
import Definitions.hex_00.hex_be.Def_EulerChunk3641_013bz2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

section EulerChunkUnit

/-!
# Nonlinear closure of actual admissible mean forcing

Sobolev evaluation supplies bounded coefficients from one actual smooth L²
factor. Consequently finite-dimensional bilinear products preserve the
literal spatial L² jets and their time continuity without an extra product
regularity assumption.
-/

noncomputable section

namespace EulerMeanPacketProvider

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerMeanSobolevBoundedField EulerPacketPointJets EulerPacketProfileRecursion

namespace Forcing

variable {D : Data} {raw raw' : VectorField}

/-- Admissibility depends only on the raw field on the actual time interval. -/
def congr (G : Forcing D raw)
    (heq : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw' (t,(x,θ)) = raw (t,(x,θ))) : Forcing D raw' where
  slices := G.slices
  jets_continuous := G.jets_continuous
  path := G.path
  path_eq := G.path_eq
  raw_eq t x θ := (heq t x θ).trans (G.raw_eq t x θ)

/-- A literal bilinear product of two admissible fields is admissible. -/
def bilinear (G : Forcing D raw) (H : Forcing D raw')
    (B : Space →L[ℝ] Space →L[ℝ] Space) : Forcing D (fun z => B (raw z) (raw' z)) := by
  let A := SmoothCoefficientPath.map B
    (coefficientPath (fun t : Icc (0 : ℝ) D.T => G.slices t) G.jets_continuous)
  apply (H.multiply A).congr
  intro t x θ
  simp only [A, Data.clamp_coe, SmoothCoefficientPath.map_apply, coefficientPath_apply,
    G.raw_eq t x θ]

end Forcing

theorem admissible_bilinear (D : Data) (raw raw' : VectorField)
    (h : Nonempty (Forcing D raw)) (h' : Nonempty (Forcing D raw'))
    (B : Space →L[ℝ] Space →L[ℝ] Space) :
    Nonempty (Forcing D (fun z => B (raw z) (raw' z))) :=
  ⟨(Classical.choice h).bilinear (Classical.choice h') B⟩

end EulerMeanPacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Solved mean fields are actual admissible forcing fields

The genuine continuous L² solution path and its solved spatial translation
orbit produce the literal smooth L² slices required by the forcing interface.
The same construction applies to its actual time derivative and pressure force.
-/

noncomputable section

namespace EulerMeanPacketProvider

open Set MeasureTheory EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanSmoothRepresentative EulerMeanTimeContinuousTranslation
  EulerMeanPathTimeDerivative EulerMeanScalarPressure EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

namespace Forcing

variable {D : Data} {raw : VectorField}

/-- Actual path-orbit regularity is converted into literal spatial derivative data. -/
def ofOrbitPath (p : C(Icc (0 : ℝ) D.T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation D.T a p))
    (heq : ∀ (t : Icc (0 : ℝ) D.T) x θ,
      raw (t,(x,θ)) = representative (p t) (pathTranslation_evaluation_contDiff D.T p hp t) x) :
    Forcing D raw where
  slices t := smoothL2Field (p (D.clamp t)) (pathTranslation_evaluation_contDiff D.T p hp (D.clamp t))
  jets_continuous n := by
    simpa only [Data.clamp_coe] using smoothL2Field_path_jet_continuous D.T p hp n
  path := p
  path_eq t := by
    rw [Data.clamp_coe, smoothL2Field_toLp]
  raw_eq t x θ := by
    simpa only [Data.clamp_coe, smoothL2Field_field] using heq t x θ

/-- The output velocity of the genuine source mean solve can be used as the next forcing input. -/
def vectorForcing (G : Forcing D raw) : Forcing D G.vector :=
  ofOrbitPath G.velocityPath G.velocityPath_orbit (fun t x θ => by
    simp only [vector, pathRepresentative, Data.clamp_coe])

/-- Its true continuous time derivative has the same literal spatial admissibility. -/
def vectorDerivativeForcing (G : Forcing D raw) : Forcing D G.vectorDerivative :=
  ofOrbitPath G.derivativePath G.derivativePath_orbit (fun t x θ => by
    simp only [vectorDerivative, pathRepresentative, Data.clamp_coe])

def pressureForce (G : Forcing D raw) : VectorField := fun z =>
  pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit (D.clamp z.1) z.2.1

/-- The physical pressure gradient, rather than the unneeded scalar pressure value, is spatially L². -/
def pressureForceForcing (G : Forcing D raw) : Forcing D G.pressureForce :=
  ofOrbitPath G.pressureForcePath G.pressureForcePath_orbit (fun t x θ => by
    simp only [pressureForce, pathRepresentative, Data.clamp_coe])

end Forcing

theorem meanSolve_admissible (D : Data) (raw : VectorField) (h : Nonempty (Forcing D raw)) :
    Nonempty (Forcing D (meanSolve D raw).1) := by
  rw [meanSolve_of_admissible D raw h]
  exact ⟨(Classical.choice h).vectorForcing⟩

end EulerMeanPacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual scalar pressure gradient is an admissible smooth L² field. -/

noncomputable section

namespace EulerMeanPacketProvider.Forcing

open Set EulerSmoothLimit EulerMeanCoefficients EulerMeanScalarPressure
  EulerPacketPointJets EulerPacketProfileRecursion

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

def scalarGradient : VectorField := fun z =>
  gradient (fun x => G.scalar (z.1,(x,z.2.2))) z.2.1

theorem scalarGradient_eq (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.scalarGradient (t,(x,θ)) = (D.F.field t x).adjoint (G.pressureForce (t,(x,θ))) := by
  have h := (pressureScalar_spec D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit t).2.2 x
  simpa only [scalarGradient, scalar, pressureForce, Data.clamp_coe] using h

/-- All actual pressure-gradient jets are square-integrable and continuous in time. -/
def scalarGradientForcing : Forcing D G.scalarGradient := by
  let A := SmoothCoefficientPath.map (EulerTransverseGramInverse.realAdjoint (U := Space) (E := Space)) D.F
  have hAdj (M : Space →L[ℝ] Space) :
      EulerTransverseGramInverse.realAdjoint M = M.adjoint := rfl
  apply (G.pressureForceForcing.multiply A).congr
  intro t x θ
  simpa only [A, SmoothCoefficientPath.map_apply, Data.clamp_coe,
    hAdj] using G.scalarGradient_eq t x θ

theorem physicalGradient_eq (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    (D.inverseFrame (t,(x,θ))).adjoint (G.scalarGradient (t,(x,θ))) =
      G.pressureForce (t,(x,θ)) := by
  have h := pressureScalar_physicalGradient D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit
    D.FInv D.inverse_right t x
  simpa only [Data.inverseFrame, scalarGradient, scalar, pressureForce, Data.clamp_coe] using h

end EulerMeanPacketProvider.Forcing
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine bounded cylinder-to-spatial mean, defined by the adjoint of constant extension. -/

noncomputable section

namespace EulerCylinderSpatialMean

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderSpatialEmbedding EulerCylinderAngleAverage

variable (P : ℝ) [Fact (0 < P)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem embedding_translate (a : LiftTangent) (u : SpatialL2 V) :
    translate P a (embedding P u) = embedding P (EulerLpTranslation.translation a.1 u) := by
  apply Lp.ext
  filter_upwards [translate_ae P a (embedding P u),
    (measurePreserving_translation P (coveringMap P a)).quasiMeasurePreserving.ae (lift_ae P u),
    lift_ae P (EulerLpTranslation.translation a.1 u),
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
      (ν := (volume : Measure (AddCircle P)))).ae (EulerLpTranslation.translation_ae a.1 u)]
      with z ht hu he hs
  change (translate P a (embedding P u)) z = (embedding P (EulerLpTranslation.translation a.1 u)) z
  rw [ht]
  simp only [embedding_apply]
  rw [hu, he, hs]
  rfl

def mean : CylinderL2 P V →L[ℝ] SpatialL2 V := P⁻¹ • (embedding P).adjoint

@[simp] theorem mean_apply (u : CylinderL2 P V) :
    mean P u = P⁻¹ • (embedding P).adjoint u := rfl

theorem mean_norm : ‖mean (V := V) P‖ ≤ P⁻¹*Real.sqrt P := by
  change ‖P⁻¹ • (embedding (V := V) P).adjoint‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Fact.out : 0 < P)),
    LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (embedding_norm P) (inv_nonneg.mpr (le_of_lt (Fact.out : 0 < P)))

theorem mean_embedding (u : SpatialL2 V) : mean P (embedding P u) = u := by
  apply ext_inner_right ℝ
  intro v
  rw [mean_apply, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, embedding_inner,
    ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Fact.out : 0 < P)), one_mul]

omit [CompleteSpace V] in
theorem cylinder_translation_inner (a : LiftTangent) (u v : CylinderL2 P V) :
    inner ℝ (translate P a u) v = inner ℝ u (translate P (-a) v) := by
  have h := (translate P a).inner_map_map u (translate P (-a) v)
  rw [translate_add, add_neg_cancel, translate_zero] at h
  exact h

omit [Fact (0 < P)] [CompleteSpace V] in
theorem spatial_translation_inner (a : Space) (u v : SpatialL2 V) :
    inner ℝ (EulerLpTranslation.translation a u) v =
      inner ℝ u (EulerLpTranslation.translation (-a) v) := by
  have h := (EulerLpTranslation.translation a).inner_map_map u (EulerLpTranslation.translation (-a) v)
  rw [EulerLpTranslation.translation_add, add_neg_cancel, EulerLpTranslation.translation_zero] at h
  exact h

/-- The bounded mean commutes with actual spatial translations and removes angular translations. -/
theorem mean_translate (a : LiftTangent) (u : CylinderL2 P V) :
    mean P (translate P a u) = EulerLpTranslation.translation a.1 (mean P u) := by
  apply ext_inner_right ℝ
  intro v
  rw [mean_apply, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    cylinder_translation_inner, embedding_translate, spatial_translation_inner]
  change P⁻¹*inner ℝ u (embedding P (EulerLpTranslation.translation (-a.1) v)) =
    inner ℝ (P⁻¹ • (embedding P).adjoint u) (EulerLpTranslation.translation (-a.1) v)
  rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

/-- Averaging over the angular translations does not change the actual spatial mean. -/
theorem mean_average (u : CylinderL2 P V) : mean P (average P u) = mean P u := by
  change mean P (P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P u s)) = _
  rw [map_smul, ← (mean (V := V) P).intervalIntegral_comp_comm
    ((angleCurve_continuous P u).intervalIntegrable 0 P)]
  have he : (fun s : ℝ => mean P (angleCurve P u s)) = fun _ : ℝ => mean P u := by
    funext s
    change mean P (translate P (0,s) u) = _
    rw [mean_translate, EulerLpTranslation.translation_zero]
  rw [he, intervalIntegral.integral_const]
  simp only [sub_zero, smul_smul, inv_mul_cancel₀ (ne_of_gt (Fact.out : 0 < P)), one_smul]

end EulerCylinderSpatialMean
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual mean outputs as constant-angle cylinder paths

The ordinary spatial L² field is embedded in the product measure. Its genuine
translation orbit, literal raw representative and true time derivative are
preserved by the same bounded linear embedding.
-/

noncomputable section

namespace EulerMeanPacketProvider

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerCylinderSpatialEmbedding
  EulerMeanTimeContinuousTranslation EulerPacketProfileRecursion EulerPacketCylinderField
  EulerCylinderSmoothOrbit EulerVolterraConvolution
open scoped ContDiff

variable (P T : ℝ) [Fact (0 < P)]

private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,L2) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,L2) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,LiftL2 P) := inferInstance

def spatialEmbeddingPath : C(Icc (0 : ℝ) T,L2) →L[ℝ] C(Icc (0 : ℝ) T,LiftL2 P) :=
  (embedding (V := Space) P).compLeftContinuous ℝ (Icc (0 : ℝ) T)

@[simp] theorem spatialEmbeddingPath_apply (p : C(Icc (0 : ℝ) T,L2))
    (t : Icc (0 : ℝ) T) : spatialEmbeddingPath P T p t = embedding P (p t) := rfl

theorem spatialEmbeddingPath_translation (p : C(Icc (0 : ℝ) T,L2)) (a : LiftTangent) :
    pathTranslate P a (spatialEmbeddingPath P T p) =
      spatialEmbeddingPath P T (pathTranslation T a.1 p) := by
  apply ContinuousMap.ext
  intro t
  exact EulerCylinderSpatialMean.embedding_translate P a (p t)

theorem spatialEmbeddingPath_orbit (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (spatialEmbeddingPath P T p)) := by
  have h := (spatialEmbeddingPath P T).contDiff.comp
    (hp.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : LiftTangent → Space)))
  simpa only [Function.comp_def,spatialEmbeddingPath_translation] using h

theorem spatialEmbeddingPath_time (hT : 0 ≤ T) (p q : C(Icc (0 : ℝ) T,L2))
    (h : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (spatialEmbeddingPath P T p))
      (spatialEmbeddingPath P T q t) (Icc (0 : ℝ) T) t :=
  (embedding (V := Space) P).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (h t)

namespace Forcing

variable {T} {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- Literal smooth mean forcing becomes an actual cylinder witness with no angular dependence. -/
def toCylinderField : Field P D.T raw :=
  Field.ofLifted (spatialEmbeddingPath P D.T G.path)
    (spatialEmbeddingPath_orbit P D.T G.path G.path_orbit)
    (fun t z => (G.slices t).field z.1)
    (fun t => (G.slices t).smooth.continuous.comp continuous_fst)
    (fun t => by
      have hg : (G.path t : Space → Space) =ᵐ[volume] (G.slices t).field := by
        rw [G.path_eq]
        exact (G.slices t).toLp_ae
      filter_upwards [lift_ae P (G.path t),
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
          (ν := (volume : Measure (AddCircle P)))).ae hg] with z hl hz
      exact hl.trans hz)
    G.raw_eq

@[simp] theorem toCylinderField_path :
    (G.toCylinderField P).path = spatialEmbeddingPath P D.T G.path := rfl

def vectorCylinderField : Field P D.T G.vector := G.vectorForcing.toCylinderField P

def vectorDerivativeCylinderField : Field P D.T G.vectorDerivative :=
  G.vectorDerivativeForcing.toCylinderField P

theorem vectorCylinderField_time :
    TimeDerivative D.T_pos.le (G.vectorCylinderField P) (G.vectorDerivativeCylinderField P) :=
  spatialEmbeddingPath_time P D.T D.T_pos.le G.velocityPath G.derivativePath G.velocityPath_time

end Forcing

def meanSolveCylinderField (D : Data) (raw : VectorField) (h : Nonempty (Forcing D raw)) :
    Field P D.T (meanSolve D raw).1 :=
  ((Classical.choice h).vectorCylinderField P).congr (fun _ _ _ => by
    rw [meanSolve_of_admissible D raw h])

end EulerMeanPacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Classical constraints of the actual mean packet provider

The inverse-frame velocity is the smooth representative of the constructed
ordinary solenoidal coordinate velocity. Its divergence therefore vanishes
pointwise. The actual initial boundary condition supplies compact support.
-/

noncomputable section

namespace EulerMeanPacketProvider.Forcing

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanCoefficients EulerMeanBoundary EulerMeanVariationalInverse EulerMeanScalarPressure
  EulerMeanSmoothRepresentative EulerMeanTimeContinuousTranslation EulerMeanCoordinatePath
  EulerMeanTimeTranslation EulerMeanClassical EulerVolterraConvolution EulerPacketPointJets
  EulerPacketProfileRecursion
open scoped ContDiff

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- The actual solenoidal coordinate velocity, regarded in ordinary L². -/
def coordinateOrdinaryPath : C(Icc (0 : ℝ) D.T,L2) :=
  (solenoidalSpace.subtypeL.compLeftContinuous ℝ (Icc (0 : ℝ) D.T))
    G.solution.coordinateVelocityPath

@[simp] theorem coordinateOrdinaryPath_apply (t : Icc (0 : ℝ) D.T) :
    G.coordinateOrdinaryPath t = (G.solution.velocity t : L2) := rfl

theorem coordinateOrdinaryPath_orbit :
    ContDiff ℝ ∞ (fun a : Space => pathTranslation D.T a G.coordinateOrdinaryPath) := by
  let J : C(Icc (0 : ℝ) D.T,solenoidalSpace) →L[ℝ] C(Icc (0 : ℝ) D.T,L2) :=
    solenoidalSpace.subtypeL.compLeftContinuous ℝ (Icc (0 : ℝ) D.T)
  have hJ := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) D.T,solenoidalSpace)) (F := C(Icc (0 : ℝ) D.T,L2)) J
  exact hJ.comp G.coordinatePath_orbit

/-- The inverse-frame field is the actual solenoidal coordinate class. -/
theorem inverse_velocityPath (t : Icc (0 : ℝ) D.T) :
    D.opInv t (G.velocityPath t) = G.coordinateOrdinaryPath t := by
  exact (congrArg (D.opInv t)
    (G.solution.continuousVelocity_eq_physicalPath D.T_pos D.opF_time t)).trans
      ((congrArg (fun r : Icc (0 : ℝ) D.T =>
        D.opInv t (D.opF r (G.solution.velocity t : L2)))
        (projIcc_of_mem D.T_pos.le t.property)).trans
          (D.opInv_left t (G.solution.velocity t : L2)))

/-- This equality identifies the raw inverse-frame velocity pointwise. -/
theorem inverse_vector_eq_coordinate (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    D.inverseFrame (t,(x,θ)) (G.vector (t,(x,θ))) =
      pathRepresentative D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit t x := by
  have hae : (fun y => D.FInv t y (pathRepresentative D.T G.velocityPath G.velocityPath_orbit t y))
      =ᵐ[volume] pathRepresentative D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit t := by
    filter_upwards [pathRepresentative_ae D.T G.velocityPath G.velocityPath_orbit t,
      pathRepresentative_ae D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit t,
      multiplier_ae (D.FInv t) (G.velocityPath t)] with y hB hv hM
    have he := congrArg (fun z : L2 => z y) (G.inverse_velocityPath t)
    change multiplier (D.FInv t) (G.velocityPath t) y = G.coordinateOrdinaryPath t y at he
    rw [hM, hB, hv] at he
    exact he
  have he := congrFun (Measure.eq_of_ae_eq hae
    ((D.FInv t).continuous.clm_apply
      (pathRepresentative_smooth D.T G.velocityPath G.velocityPath_orbit t).continuous)
    (pathRepresentative_smooth D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit t).continuous) x
  simpa only [Data.inverseFrame, vector, Data.clamp_coe] using he

/-- The source's divergence constraint holds as an ordinary pointwise derivative. -/
theorem inverse_vector_divergence (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    divergence
      (fun y => D.inverseFrame (t,(y,θ)) (G.vector (t,(y,θ)))) x = 0 := by
  have he : (fun y => D.inverseFrame (t,(y,θ)) (G.vector (t,(y,θ)))) =
      pathRepresentative D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit t :=
    funext (fun y => G.inverse_vector_eq_coordinate t y θ)
  rw [he]
  exact representative_divergence (G.coordinateOrdinaryPath t) (G.solution.velocity t).property
    (pathTranslation_evaluation_contDiff D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit t) x

theorem inverse_vector_smooth (t : Icc (0 : ℝ) D.T) (θ : ℝ) :
    ContDiff ℝ ∞ (fun y => D.inverseFrame (t,(y,θ)) (G.vector (t,(y,θ)))) := by
  have he : (fun y => D.inverseFrame (t,(y,θ)) (G.vector (t,(y,θ)))) =
      pathRepresentative D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit t :=
    funext (fun y => G.inverse_vector_eq_coordinate t y θ)
  rw [he]
  exact pathRepresentative_smooth D.T G.coordinateOrdinaryPath G.coordinateOrdinaryPath_orbit t

/-- The initial raw velocity is the actual localized boundary value. -/
theorem initial_vector_ae (θ : ℝ) :
    (fun x => G.vector (0,(x,θ))) =ᵐ[volume]
      (D.L • boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos) (G.solution.label 0 : L2) : L2) := by
  let t₀ : Icc (0 : ℝ) D.T := ⟨0, le_rfl, D.T_pos.le⟩
  have hr := (pathRepresentative_ae D.T G.velocityPath G.velocityPath_orbit t₀).symm
  have hi : G.velocityPath t₀ =
      D.L • boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos) (G.solution.label 0 : L2) :=
    (G.solution.continuousVelocity_eq_physicalPath D.T_pos D.opF_time t₀).trans
      (G.solution.physicalPath_initial D.opF_initial)
  rw [hi] at hr
  simpa only [vector, Data.clamp, projIcc_of_mem D.T_pos.le (show (0 : ℝ) ∈ Icc 0 D.T from
    ⟨le_rfl, D.T_pos.le⟩), t₀] using hr

/-- The initial support is contained in the source's scaled radius-two ball. -/
theorem initial_vector_support (θ : ℝ) :
    tsupport (fun x => G.vector (0,(x,θ))) ⊆ {x : Space | ‖D.ℓ • x‖ ≤ 2} :=
  scaledBoundary_continuous_support D.ℓ D.ℓ_pos D.L (G.solution.label 0 : L2)
    (fun x => G.vector (0,(x,θ)))
    ((G.vector_spatial_smooth 0).continuous.comp (continuous_id.prodMk continuous_const))
    (G.initial_vector_ae θ)

theorem initial_vector_compact (θ : ℝ) : HasCompactSupport (fun x => G.vector (0,(x,θ))) :=
  scaledBoundary_continuous_compact D.ℓ D.ℓ_pos D.L (G.solution.label 0 : L2)
    (fun x => G.vector (0,(x,θ)))
    ((G.vector_spatial_smooth 0).continuous.comp (continuous_id.prodMk continuous_const))
    (G.initial_vector_ae θ)

/-- The time-space representative is jointly continuous on the actual interval. -/
theorem vector_joint_continuous :
    Continuous (fun z : Icc (0 : ℝ) D.T × (Space × ℝ) => G.vector (z.1,z.2)) := by
  have hmap : Continuous (fun z : Icc (0 : ℝ) D.T × (Space × ℝ) => (z.1,z.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hc := (pathRepresentative_continuous D.T G.velocityPath G.velocityPath_orbit).comp hmap
  simpa only [vector, Data.clamp_coe, Function.comp_def] using hc

end EulerMeanPacketProvider.Forcing
end
end EulerChunkUnit


