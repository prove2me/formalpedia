-- Prove2me | Definitions.hex_fd.hex_3f.Def_EulerChunk3641_010ea
-- name    : EulerChunk3641_010ea
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:15:59.174527+00:00
-- url     : https://prove2.me/theorems/fd3f2975-7ff5-5c32-b51f-34529454ea82
-- title:
--   Euler chunk 010ea
-- statement:
--   Chunk 010ea seq6 after 010db per POST-SEQUENCE.md. Predecessor Euler010db job ada69af9 PUBLISHED theorem eb73a96c-e6d8-55fa-82f7-bef8667e8d5b this run (harvest-run108-job-ada69af9.json asserted; COMPILING run107); metadata STAGED-VERIFIED-NARROWED-REPOINTED-010bb_f2 sandbox lake build OK wall 33.6s; L1 import Definitions.Def_EulerChunk3641_010db; 0 bans incl comments; stripped name EulerChunk3641_010ea.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/010ea/chunk_010ea.lean (gate run108).

import Definitions.hex_eb.hex_73.Def_EulerChunk3641_010db
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate

section EulerChunkUnit

/-! The actual scalar average-zero condition gives literal pointwise zero angular mean. -/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderConstantMap EulerCylinderSmoothOrbit EulerCylinderSobolevSpace
  EulerCylinderAngleAverage
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

/-- No pointwise mean-zero condition is assumed for the representative: it
follows from the zero average of the actual scalar L² class. -/
theorem scalar_mean_zero (u : CylinderL2 P ℝ)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a u))
    (f : LiftDomain P → ℝ) (hf : Continuous f)
    (hrep : (u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f)
    (hz : average P u = 0) (y : Space) :
    (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0 := by
  let J := EulerCylinderSmoothOrbit.sobolev P 3 (embed P u) (embed_smooth P u hu)
  have hval : value P J = embed P u :=
    EulerCylinderSmoothOrbit.sobolev_value P 3 (embed P u) (embed_smooth P u hu)
  have hrepE : (value P J : LiftDomain P → Space) =ᵐ[liftMeasure P] fun x => scalarEmbed (f x) := by
    rw [hval]
    filter_upwards [map_ae P scalarEmbed u,hrep] with x he hx
    exact he.trans (congrArg scalarEmbed hx)
  have havg : average P (value P J) = 0 := by
    rw [hval,average_intertwines P (embed P)
      (fun s v => map_translation P scalarEmbed (0,s) v),hz,map_zero]
  have hmean := (average_eq_zero_iff P J (fun x => scalarEmbed (f x))
    (scalarEmbed.continuous.comp hf) hrepE).1 havg y
  have hcont : Continuous (fun s : ℝ => f (y,(s : AddCircle P))) :=
    hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))
  rw [scalarEmbed.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 P)] at hmean
  have h := congrArg scalarProject hmean
  simpa only [project_embed,map_zero] using h

end EulerCylinderScalarPrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The solved normal pressure source has zero angular mean

The zero mode is proved for the actual Duhamel solution and then transferred
to its continuous scalar representative. No zero-mean condition on the
solution or on its pressure residual is assumed.
-/

noncomputable section

namespace EulerSourceCylinderEquation

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerLpCylinderRectangular EulerSourceNormalCoefficient EulerCylinderAngleAverage
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] Space))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported P Space S hS)) (a₀ : Supported P U S hS)
  (M : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (m : SmoothCoefficientPath (Icc (0 : ℝ) T) Space)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖^2)

theorem pressureSource_average_zero
    (hf₀ : ∀ t, average P (f t : CylinderL2 P Space) = 0)
    (ha₀ : average P (a₀ : CylinderL2 P U) = 0) (t : Icc (0 : ℝ) T) :
    average P (pressureSource P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t :
      CylinderL2 P ℝ) = 0 := by
  change average P (fullOperatorMap P (normalFunctional m cm hcm hm t)
    ((f t : CylinderL2 P Space) - (2 : ℝ) • fullOperatorMap P (M.field t)
      (velocity P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P Space))) = 0
  rw [average_fullOperator, map_sub, map_smul, average_fullOperator,
    velocity_average_zero P S hS T hT Q Q₁ c hc hQ f a₀ hf₀ ha₀ t,
    hf₀ t, map_zero, smul_zero, sub_self, map_zero]

theorem pressureSource_slice_contDiff (hSc : IsCompact S)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (includePath P S hS f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a (a₀ : CylinderL2 P U)))
    (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (fun a : LiftTangent => translate P a
      (pressureSource P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t : CylinderL2 P ℝ)) := by
  exact (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ) T,CylinderL2 P ℝ) →L[ℝ]
    CylinderL2 P ℝ).contDiff.comp
      (pressureSource_contDiff P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hSc hf ha₀)

end EulerSourceCylinderEquation

namespace EulerSourceCylinderClassical

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerSourceCylinderEquation EulerCylinderSmoothOrbit EulerCylinderAngleAverage
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set Space) (hS : MeasurableSet S) (hSc : IsCompact S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] Space))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported P Space S hS)) (a₀ : Supported P U S hS)
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (includePath P S hS f)))
  (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a (a₀ : CylinderL2 P U)))
  (M : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (m : SmoothCoefficientPath (Icc (0 : ℝ) T) Space)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖^2)

omit [Fact (0 < P)] in
include hcm hm in
theorem normal_ne_zero_of_lower (t : Icc (0 : ℝ) T) (x : Space) :
    m.field t x ≠ 0 := by
  intro he
  have h := hm t x
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  exact (not_le_of_gt hcm) h

/-- The actual scalar L² class represents the literal normal quotient. -/
theorem pressureSource_ae_normalResidual (t : Icc (0 : ℝ) T) :
    (pressureSource P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t : CylinderL2 P ℝ) =ᵐ[liftMeasure P]
      normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t := by
  filter_upwards [pressureSource_ae P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t,
    field_ae P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t,
    pointField_ae P (includePath P S hS f) hf t] with x hs hv hforce
  change (f t : CylinderL2 P Space) x = pointField P (includePath P S hS f) hf t x at hforce
  rw [hs, hv, hforce]
  rfl

include hcm hm in
/-- Zero mean of the forcing and initial coordinate implies zero mean of the
literal pressure source of the constructed solution. -/
theorem normalResidual_mean_zero
    (hf₀ : ∀ t, average P (f t : CylinderL2 P Space) = 0)
    (ha₀zero : average P (a₀ : CylinderL2 P U) = 0)
    (t : Icc (0 : ℝ) T) (y : Space) :
    (∫ s in (0 : ℝ)..P,
      normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t (y,(s : AddCircle P))) = 0 := by
  exact EulerCylinderScalarPrimitive.scalar_mean_zero P
    (pressureSource P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t)
    (pressureSource_slice_contDiff P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hSc hf ha₀ t)
    (normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t)
    (normalResidual_continuous P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m
      (normal_ne_zero_of_lower T m cm hcm hm) t)
    (pressureSource_ae_normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm t)
    (pressureSource_average_zero P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hf₀ ha₀zero t) y

end EulerSourceCylinderClassical
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual normalized pressure in the transverse forward equation

The scalar L² primitive and the literal periodic integral are identified.
Its angular derivative closes equation (11) for the constructed physical
field. The pressure is smooth in the cylinder variables, has zero angular
mean, and retains the same spatial support.
-/

noncomputable section

namespace EulerSourceCylinderEquation

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerCylinderScalarPrimitive
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] Space))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported P Space S hS)) (a₀ : Supported P U S hS)
  (M : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (m : SmoothCoefficientPath (Icc (0 : ℝ) T) Space)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖^2)

/-- The actual bounded angular inverse applied to the solved scalar source. -/
def pressurePath : C(Icc (0 : ℝ) T,CylinderL2 P ℝ) :=
  pathPrimitive P (includePath P S hS
    (pressureSource P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm))

theorem pressurePath_contDiff (hSc : IsCompact S)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (includePath P S hS f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a (a₀ : CylinderL2 P U))) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a
      (pressurePath P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm)) :=
  pathPrimitive_orbit_contDiff P _
    (pressureSource_contDiff P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hSc hf ha₀)

end EulerSourceCylinderEquation

namespace EulerSourceCylinderClassical

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerSourceCylinderEquation EulerCylinderSmoothOrbit EulerCylinderAngleAverage
  EulerCylinderScalarPrimitive EulerMetricTransport
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set Space) (hS : MeasurableSet S) (hSc : IsCompact S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] Space))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported P Space S hS)) (a₀ : Supported P U S hS)
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (includePath P S hS f)))
  (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a (a₀ : CylinderL2 P U)))
  (M : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (m : SmoothCoefficientPath (Icc (0 : ℝ) T) Space)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖^2)
  (hf₀ : ∀ t, average P (f t : CylinderL2 P Space) = 0)
  (ha₀zero : average P (a₀ : CylinderL2 P U) = 0)

/-- The literal normalized periodic pressure for the actual forward solution. -/
def pressureField (t : Icc (0 : ℝ) T) : LiftDomain P → ℝ :=
  classicalPrimitive P
    (normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t)
    (normalResidual_continuous P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m
      (normal_ne_zero_of_lower T m cm hcm hm) t)
    (normalResidual_mean_zero P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t)

theorem pressureField_ae (t : Icc (0 : ℝ) T) :
    (pressurePath P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm t : LiftDomain P → ℝ) =ᵐ[liftMeasure P]
      pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t :=
  primitive_ae_constructed P _
    (pressureSource_slice_contDiff P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hSc hf ha₀ t)
    _ (normalResidual_continuous P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m
      (normal_ne_zero_of_lower T m cm hcm hm) t)
    (pressureSource_ae_normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm t)
    (normalResidual_mean_zero P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t)

/-- The derivative is genuine at every real angle, including period endpoints. -/
theorem pressureField_angle (t : Icc (0 : ℝ) T) (y : Space) (θ : ℝ) :
    HasDerivAt (fun s : ℝ =>
      pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t (y,(s : AddCircle P)))
      (normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t (y,(θ : AddCircle P))) θ :=
  classicalPrimitive_angle P _ _ _ y θ

theorem pressureField_mean_zero (t : Icc (0 : ℝ) T) (y : Space) :
    (∫ θ in (0 : ℝ)..P,
      pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t (y,(θ : AddCircle P))) = 0 :=
  classicalPrimitive_mean_zero P _ _ _ y

theorem pressureField_smooth (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P
      (pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t) x) :=
  classicalPrimitive_smooth P _ _ _
    (normalResidual_smooth P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m
      (normal_ne_zero_of_lower T m cm hcm hm) t) x

theorem pressureField_continuous (t : Icc (0 : ℝ) T) :
    Continuous (pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t) :=
  smoothField_continuous P _
    (pressureField_smooth P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t)

theorem normalResidual_zero_outside (t : Icc (0 : ℝ) T) (y : Space) (hy : y ∉ S)
    (θ : AddCircle P) :
    normalResidual P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t (y,θ) = 0 := by
  have hforce : pointField P (includePath P S hS f) hf t (y,θ) = 0 := by
    rw [pointField_eq_representative]
    exact representative_zero_outside P S hS hSc.isClosed _ _ (f t).property (y,θ) hy
  have hv : field P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t (y,θ) = 0 := by
    by_contra h
    exact hy (field_tsupport_subset P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t (subset_closure h))
  simp only [normalResidual, hforce, hv, map_zero, inner_zero_right, mul_zero, sub_self, zero_div]

theorem pressureField_zero_outside (t : Icc (0 : ℝ) T) (y : Space) (hy : y ∉ S)
    (θ : AddCircle P) :
    pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t (y,θ) = 0 :=
  classicalPrimitive_zero P _ _ _ y
    (normalResidual_zero_outside P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m t y hy) θ

theorem pressureField_tsupport_subset (t : Icc (0 : ℝ) T) :
    tsupport (pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t) ⊆
      spatialSet P S := by
  apply closure_minimal _ (hSc.isClosed.preimage continuous_fst)
  intro x hx
  by_contra hn
  exact hx (pressureField_zero_outside P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm
    hf₀ ha₀zero t x.1 hn x.2)

theorem pressureField_hasCompactSupport (t : Icc (0 : ℝ) T) :
    HasCompactSupport (pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t) := by
  have hcompact : IsCompact (spatialSet P S) := by
    have he : spatialSet P S = S ×ˢ (univ : Set (AddCircle P)) := by
      ext x
      simp only [spatialSet,mem_preimage,mem_prod,mem_univ,and_true]
    rw [he]
    exact hSc.prod isCompact_univ
  exact hcompact.of_isClosed_subset (isClosed_tsupport _)
    (pressureField_tsupport_subset P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t)

/-- Equation (11) with the actual angular derivative of the normalized pressure. -/
theorem field_pressure_equation
    (hTangent : ∀ t x v, ⟪m.field t x,Q.field t x v⟫_ℝ = 0)
    (hRange : ∀ t x η, ⟪m.field t x,η⟫_ℝ = 0 → ∃ v, Q.field t x v = η)
    (hFlow : ∀ t x, Q₁.field t x = (M.field t x).comp (Q.field t x))
    (t : Icc (0 : ℝ) T) (y : Space) (θ : ℝ) :
    derivativeField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t (y,(θ : AddCircle P)) +
      M.field t y (field P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ t (y,(θ : AddCircle P))) +
      deriv (fun s : ℝ => pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm
        hf₀ ha₀zero t (y,(s : AddCircle P))) θ • m.field t y =
      pointField P (includePath P S hS f) hf t (y,(θ : AddCircle P)) := by
  rw [(pressureField_angle P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t y θ).deriv]
  exact field_balance P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m
    (normal_ne_zero_of_lower T m cm hcm hm) hTangent hRange hFlow t (y,(θ : AddCircle P))

end EulerSourceCylinderClassical
end
end EulerChunkUnit

section EulerChunkUnit

/-! Jointly continuous scalar representatives of actual smooth cylinder L² paths. -/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderConstantMap EulerCylinderSmoothOrbit EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p : C(K,CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

/-- A fixed norm-one embedding lets the existing bounded H3 evaluation recover
the genuine scalar field without making a new representative choice. -/
def scalarPointField (t : K) (x : LiftDomain P) : ℝ :=
  scalarProject (pointField P (pathMap P scalarEmbed p)
    (pathMap_orbit_contDiff P scalarEmbed p hp) t x)

theorem scalarPointField_joint_continuous :
    Continuous (fun z : K × LiftDomain P => scalarPointField P p hp z.1 z.2) :=
  scalarProject.continuous.comp
    (pointField_joint_continuous P (pathMap P scalarEmbed p)
      (pathMap_orbit_contDiff P scalarEmbed p hp))

theorem scalarPointField_smooth (t : K) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (scalarPointField P p hp t) x) :=
  scalarProject.contDiff.comp
    (pointField_smooth P (pathMap P scalarEmbed p)
      (pathMap_orbit_contDiff P scalarEmbed p hp) t x)

theorem scalarPointField_continuous (t : K) :
    Continuous (scalarPointField P p hp t) :=
  smoothField_continuous P _ (scalarPointField_smooth P p hp t)

theorem scalarPointField_ae (t : K) :
    (p t : LiftDomain P → ℝ) =ᵐ[liftMeasure P] scalarPointField P p hp t := by
  filter_upwards [map_ae P scalarEmbed (p t),
    pointField_ae P (pathMap P scalarEmbed p)
      (pathMap_orbit_contDiff P scalarEmbed p hp) t] with x he hr
  change (map P scalarEmbed (p t)) x = _ at hr
  have h := congrArg scalarProject (he.symm.trans hr)
  simpa only [project_embed, scalarPointField] using h

/-- Any continuous scalar representative is this same jointly continuous field. -/
theorem scalarPointField_eq (t : K) (f : LiftDomain P → ℝ) (hf : Continuous f)
    (hrep : (p t : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f) :
    scalarPointField P p hp t = f :=
  Measure.eq_of_ae_eq ((scalarPointField_ae P p hp t).symm.trans hrep)
    (scalarPointField_continuous P p hp t) hf

end EulerCylinderScalarPrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal pressure integral is the genuine jointly continuous scalar path representative. -/

noncomputable section

namespace EulerSourceCylinderClassical

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerSourceCylinderEquation EulerCylinderScalarPrimitive EulerCylinderAngleAverage
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (S : Set Space) (hS : MeasurableSet S) (hSc : IsCompact S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] Space))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported P Space S hS)) (a₀ : Supported P U S hS)
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (includePath P S hS f)))
  (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a (a₀ : CylinderL2 P U)))
  (M : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (m : SmoothCoefficientPath (Icc (0 : ℝ) T) Space)
  (cm : ℝ) (hcm : 0 < cm) (hm : ∀ t x, cm ≤ ‖m.field t x‖^2)
  (hf₀ : ∀ t, average P (f t : CylinderL2 P Space) = 0)
  (ha₀zero : average P (a₀ : CylinderL2 P U) = 0)

theorem pressureField_eq_pointField (t : Icc (0 : ℝ) T) :
    pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t =
      scalarPointField P (pressurePath P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm)
        (pressurePath_contDiff P S hS T hT Q Q₁ c hc hQ f a₀ M m cm hcm hm hSc hf ha₀) t :=
  (scalarPointField_eq P _ _ t _
    (pressureField_continuous P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t)
    (pressureField_ae P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero t)).symm

theorem pressureField_joint_continuous :
    Continuous (fun z : Icc (0 : ℝ) T × LiftDomain P =>
      pressureField P S hS hSc T hT Q Q₁ c hc hQ f a₀ hf ha₀ M m cm hcm hm hf₀ ha₀zero z.1 z.2) := by
  simp_rw [pressureField_eq_pointField]
  exact scalarPointField_joint_continuous P _ _

end EulerSourceCylinderClassical
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual forcing and initial data for the transverse forward provider

Admissibility identifies the prescribed raw forcing with a genuine supported
continuous cylinder L² path whose mixed translation orbit is smooth. No
regularity or equation for an output field is assumed.
-/

noncomputable section

namespace EulerTransversePacketProvider

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerCylinderSmoothOrbit EulerCylinderAngleAverage EulerPacketProfileRecursion
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

structure Forcing (D : Data U) (raw : VectorField) where
  path : C(Icc (0 : ℝ) D.T,Supported P Space D.support D.support_measurable)
  path_orbit : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a
    (includePath P D.support D.support_measurable path))
  raw_eq : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(x,θ)) =
    pointField P (includePath P D.support D.support_measurable path) path_orbit t (x,(θ : AddCircle P))
  mean_zero : ∀ t, average P (path t : CylinderL2 P Space) = 0

structure InitialData (D : Data U) where
  value : Supported P U D.support D.support_measurable
  orbit : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a (value : CylinderL2 P U))
  mean_zero : average P (value : CylinderL2 P U) = 0

def InitialData.zero (D : Data U) : InitialData P D where
  value := 0
  orbit := by
    simpa only [Submodule.coe_zero, map_zero] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : LiftTangent => (0 : CylinderL2 P U)))
  mean_zero := map_zero _

namespace Data

def clamp (D : Data U) (t : ℝ) : Icc (0 : ℝ) D.T := projIcc 0 D.T D.T_pos.le t

omit [CompleteSpace U] in
@[simp] theorem clamp_coe (D : Data U) (t : Icc (0 : ℝ) D.T) : D.clamp t = t :=
  projIcc_of_mem D.T_pos.le t.property

def strain (D : Data U) (z : EulerPacketPointJets.Domain) : Space →L[ℝ] Space :=
  D.M.field (D.clamp z.1) z.2.1

def normalField (D : Data U) (z : EulerPacketPointJets.Domain) : Space :=
  D.normal.field (D.clamp z.1) z.2.1

end Data

namespace Forcing

variable {P} {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

abbrev coordinatePath := EulerSourceCylinderEquation.coordinates P D.support D.support_measurable
  D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value

abbrev velocityPath := EulerSourceCylinderEquation.velocity P D.support D.support_measurable
  D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value

abbrev derivativePath := EulerSourceCylinderEquation.velocityDerivative P D.support D.support_measurable
  D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value

abbrev pressurePath := EulerSourceCylinderEquation.pressurePath P D.support D.support_measurable
  D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
  D.M D.normal D.normalLower D.normalLower_pos D.normal_lower

theorem velocityPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a
      (includePath P D.support D.support_measurable (G.velocityPath I))) :=
  EulerSourceCylinderEquation.velocity_contDiff P D.support D.support_measurable D.support_compact
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value G.path_orbit I.orbit

theorem derivativePath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a
      (includePath P D.support D.support_measurable (G.derivativePath I))) :=
  EulerSourceCylinderEquation.velocityDerivative_contDiff P D.support D.support_measurable D.support_compact
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value G.path_orbit I.orbit

theorem pressurePath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (G.pressurePath I)) :=
  EulerSourceCylinderEquation.pressurePath_contDiff P D.support D.support_measurable
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    D.support_compact G.path_orbit I.orbit

theorem velocityPath_time (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (EulerVolterraConvolution.extendPath D.T D.T_pos.le (G.velocityPath I))
      (G.derivativePath I t) (Icc (0 : ℝ) D.T) t :=
  EulerSourceCylinderEquation.velocity_hasDerivWithinAt P D.support D.support_measurable
    D.T D.T_pos.le D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower
    G.path I.value D.frame_derivative t

end Forcing

end EulerTransversePacketProvider
end
end EulerChunkUnit


