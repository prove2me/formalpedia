-- Prove2me | Definitions.hex_eb.hex_73.Def_EulerChunk3641_010db
-- name    : EulerChunk3641_010db
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:11:13.947689+00:00
-- url     : https://prove2.me/theorems/eb73a96c-e6d8-55fa-82f7-bef8667e8d5b
-- title:
--   Euler chunk 010db
-- statement:
--   Euler 010db (seq5 after 010da). Predecessor EulerChunk3641_010da job d8ee678d PUBLISHED theorem 9f0fae62-b6d6-58d7-a304-d1b611fca2df this run (harvest-run106-job-d8ee678d.json asserted; COMPILING run105); metadata STAGED-VERIFIED-NARROWED-REPOINTED-010bb_f2 sandbox lake build OK (no top-level sha field, gate FULL64 computed); L1 import Definitions.Def_EulerChunk3641_010da verified; 0 bans incl comments; stripped name EulerChunk3641_010db.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/010db/chunk_010db.lean (gate run106).

import Definitions.hex_9f.hex_0f.Def_EulerChunk3641_010da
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

/-! The normalized periodic angular primitive commutes with actual angular translation. -/

noncomputable section

namespace EulerAngleMeanZeroPrimitive

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem primitive_translate (P : ℝ) (hP : P ≠ 0) (f : ℝ → E) (hf : Continuous f)
    (hper : Function.Periodic f P) (hmean : ∫ θ in 0..P, f θ=0) (a : ℝ) :
    primitive P (fun θ => f (θ+a))=fun θ => primitive P f (θ+a) := by
  symm
  apply primitive_unique P hP (fun θ => f (θ+a)) (hf.comp (continuous_id.add continuous_const))
  · intro θ
    simpa only [one_smul, Function.comp_def, id_eq] using
      (primitive_hasDerivAt P f hf (θ+a)).scomp θ ((hasDerivAt_id θ).add_const a)
  · rw [intervalIntegral.integral_comp_add_right]
    have h := (primitive_periodic P f hf hper hmean).intervalIntegral_add_eq a 0
    rw [zero_add] at h
    rw [zero_add, add_comm P a, h, primitive_mean_zero P hP f hf]

end EulerAngleMeanZeroPrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-! A translation-kernel formula for the literal normalized periodic primitive. -/

noncomputable section

namespace EulerAngleMeanZeroPrimitive

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- This formula realizes the angular primitive as an integral of translations. -/
theorem primitive_eq_translation_kernel (P : ℝ) (hP : P ≠ 0) (f : ℝ → E)
    (hf : Continuous f) (hper : Function.Periodic f P)
    (hmean : (∫ s in (0 : ℝ)..P, f s)=0) (θ : ℝ) :
    primitive P f θ = P⁻¹ • (∫ s in (0 : ℝ)..P, s • f (θ+s)) := by
  let q := primitive P f
  have hq : Continuous q := primitive_continuous P f hf
  have hqp : Function.Periodic q P := primitive_periodic P f hf hper hmean
  have hd (s : ℝ) : HasDerivAt (fun r => r • q (θ+r))
      (q (θ+s)+s • f (θ+s)) s := by
    have hq' := (primitive_hasDerivAt P f hf (θ+s)).scomp s ((hasDerivAt_id s).const_add θ)
    simpa only [Function.comp_def, id_eq, one_smul, Pi.smul_def', q, add_comm] using
      (hasDerivAt_id s).smul hq'
  have hqc : Continuous (fun s => q (θ+s)) := hq.comp (continuous_const.add continuous_id)
  have hfc : Continuous (fun s => s • f (θ+s)) :=
    continuous_id.smul (hf.comp (continuous_const.add continuous_id))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((hqc.add hfc).intervalIntegrable 0 P)
  rw [intervalIntegral.integral_add (hqc.intervalIntegrable 0 P) (hfc.intervalIntegrable 0 P)] at hi
  have hzero : (∫ s in (0 : ℝ)..P, q (θ+s))=0 := by
    rw [intervalIntegral.integral_comp_add_left]
    have hp := hqp.intervalIntegral_add_eq θ 0
    rw [zero_add] at hp
    rw [add_zero, hp]
    exact primitive_mean_zero P hP f hf
  rw [hzero, zero_add, hqp θ, zero_smul, sub_zero] at hi
  change q θ = _
  rw [hi, smul_smul, inv_mul_cancel₀ hP, one_smul]

end EulerAngleMeanZeroPrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine cylinder L² angular operator represents the literal classical primitive. -/

noncomputable section

namespace EulerCylinderAnglePrimitive

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSobolevPointEvaluation EulerSpatialSobolevInverse EulerPressureSpatialRegularity

variable (P : ℝ) [Fact (0 < P)]

theorem sobolevKernel_continuous {q : ℕ} (u : SobolevSpace P q) :
    Continuous (fun s : ℝ => s • sobolevTranslation P q (angleShift P s) u) :=
  continuous_id.smul ((sobolevTranslation_continuous P u).comp (angleShift_continuous P))

/-- The lifted operator is also the actual Bochner integral in the Sobolev space. -/
theorem sobolevPrimitive_eq_integral {q : ℕ} (u : SobolevSpace P q) :
    sobolevPrimitive P q u = P⁻¹ • (∫ s in (0 : ℝ)..P, s • sobolevTranslation P q (angleShift P s) u) := by
  apply value_injective P
  change primitive P (value P u) = (valueOperator P q)
    (P⁻¹ • (∫ s in (0 : ℝ)..P, s • sobolevTranslation P q (angleShift P s) u))
  rw [map_smul, ← (valueOperator P q).intervalIntegral_comp_comm
    ((sobolevKernel_continuous P u).intervalIntegrable 0 P)]
  change P⁻¹ • (∫ s in (0 : ℝ)..P, kernelCurve P (value P u) s) = _
  congr 1

theorem pointEvaluation_translation (u : SobolevSpace P 3) (a x : LiftDomain P) :
    pointEvaluation P x (sobolevTranslation P 3 a u) = representative P u (x+a) := by
  apply pointEvaluation_eq P x (sobolevTranslation P 3 a u)
    (fun y => representative P u (y+a))
    ((representative_continuous P u).comp (continuous_id.add continuous_const))
  filter_upwards [translation_ae P a (value P u),
    (measurePreserving_translation P a).quasiMeasurePreserving.ae (representative_ae P u)] with y hy hr
  change translation P a (value P u) y = _
  exact hy.trans hr

theorem pointEvaluation_primitive_kernel (u : SobolevSpace P 3) (x : LiftDomain P) :
    pointEvaluation P x (sobolevPrimitive P 3 u) =
      P⁻¹ • (∫ s in (0 : ℝ)..P, s • representative P u (x+angleShift P s)) := by
  rw [sobolevPrimitive_eq_integral, map_smul,
    ← (pointEvaluation P x).intervalIntegral_comp_comm
      ((sobolevKernel_continuous P u).intervalIntegrable 0 P)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change pointEvaluation P x (s • sobolevTranslation P 3 (angleShift P s) u) =
    s • representative P u (x+angleShift P s)
  rw [map_smul, pointEvaluation_translation]

/-- Evaluation of the constructed L² operator gives the actual normalized integral. -/
theorem pointEvaluation_primitive_classical (u : SobolevSpace P 3)
    (f : LiftDomain P → Vector3) (hf : Continuous f)
    (hrep : (value P u : LiftDomain P → Vector3)=ᵐ[liftMeasure P] f)
    (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P)))=0)
    (y : Vector3) (θ : ℝ) :
    pointEvaluation P (y,(θ : AddCircle P)) (sobolevPrimitive P 3 u) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => f (y,(s : AddCircle P))) θ := by
  rw [pointEvaluation_primitive_kernel, representative_eq P u f hf hrep]
  have hp : Function.Periodic (fun s : ℝ => f (y,(s : AddCircle P))) P := by
    intro s
    change f (y,((s+P : ℝ) : AddCircle P)) = f (y,(s : AddCircle P))
    rw [AddCircle.coe_add_period]
  have h := EulerAngleMeanZeroPrimitive.primitive_eq_translation_kernel P
    (ne_of_gt (Fact.out : 0 < P)) (fun s => f (y,(s : AddCircle P)))
    (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))) hp (hmean y) θ
  simpa only [angleShift, Prod.mk_add_mk, add_zero, AddCircle.coe_add] using h.symm

/-- Classical identification holds as equality of actual L² representatives. -/
theorem primitive_ae_classical (u : SobolevSpace P 3)
    (f q : LiftDomain P → Vector3) (hf : Continuous f)
    (hrep : (value P u : LiftDomain P → Vector3)=ᵐ[liftMeasure P] f)
    (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P)))=0)
    (hq : ∀ (y : Vector3) (θ : ℝ), q (y,(θ : AddCircle P)) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => f (y,(s : AddCircle P))) θ) :
    (primitive P (value P u) : LiftDomain P → Vector3)=ᵐ[liftMeasure P] q := by
  have he (x : LiftDomain P) : representative P (sobolevPrimitive P 3 u) x = q x := by
    obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective x.2
    have hx : x=(x.1,(θ : AddCircle P)) := by
      apply Prod.ext
      · rfl
      · exact hθ.symm
    rw [hx]
    exact (pointEvaluation_primitive_classical P u f hf hrep hmean x.1 θ).trans (hq x.1 θ).symm
  filter_upwards [representative_ae P (sobolevPrimitive P 3 u)] with x hx
  exact hx.trans (he x)

end EulerCylinderAnglePrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-! Bounded linear maps commute with the literal normalized angular integral. -/

noncomputable section

namespace EulerAngleMeanZeroPrimitive

open MeasureTheory ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem rawPrimitive_map (L : E →L[ℝ] F) (f : ℝ → E) (hf : Continuous f) (θ : ℝ) :
    L (rawPrimitive f θ) = rawPrimitive (fun s => L (f s)) θ :=
  (L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 θ)).symm

theorem primitive_map (L : E →L[ℝ] F) (P : ℝ) (f : ℝ → E) (hf : Continuous f) (θ : ℝ) :
    L (primitive P f θ) = primitive P (fun s => L (f s)) θ := by
  unfold primitive
  rw [map_sub,map_smul,← L.intervalIntegral_comp_comm
    ((rawPrimitive_continuous f hf).intervalIntegrable 0 P),rawPrimitive_map L f hf θ]
  simp only [rawPrimitive_map L f hf]

end EulerAngleMeanZeroPrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual scalar L² primitive represents the classical pressure integral

The fixed scalar embedding has a norm-one left inverse. Applying the already
proved vector H3 evaluation theorem to this embedding identifies the actual
scalar L² primitive with the literal normalized periodic integral.
-/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderConstantMap EulerCylinderSmoothOrbit EulerCylinderSobolevSpace
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

theorem embed_smooth (u : CylinderL2 P ℝ)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a u)) : SmoothOrbit P (embed P u) := by
  have he : (fun a : LiftTangent => translate P a (embed P u)) =
      (fun a => embed P (translate P a u)) :=
    funext (fun a => (map_translation P scalarEmbed a u).symm)
  change ContDiff ℝ ∞ _
  rw [he]
  exact (embed P).contDiff.comp hu

/-- The vector H3 reconstruction theorem transfers to the actual scalar primitive. -/
theorem primitive_ae_classical (u : CylinderL2 P ℝ)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a u))
    (f q : LiftDomain P → ℝ) (hf : Continuous f)
    (hrep : (u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f)
    (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0)
    (hq : ∀ (y : Space) (θ : ℝ), q (y,(θ : AddCircle P)) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => f (y,(s : AddCircle P))) θ) :
    (primitive P u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] q := by
  let J := EulerCylinderSmoothOrbit.sobolev P 3 (embed P u) (embed_smooth P u hu)
  have hval : value P J = embed P u :=
    EulerCylinderSmoothOrbit.sobolev_value P 3 (embed P u) (embed_smooth P u hu)
  have hrepE : (value P J : LiftDomain P → Space) =ᵐ[liftMeasure P] fun x => scalarEmbed (f x) := by
    rw [hval]
    filter_upwards [map_ae P scalarEmbed u,hrep] with x he hx
    exact he.trans (congrArg scalarEmbed hx)
  have hmeanE (y : Space) : (∫ s in (0 : ℝ)..P, scalarEmbed (f (y,(s : AddCircle P)))) = 0 := by
    have hcont : Continuous (fun s : ℝ => f (y,(s : AddCircle P))) :=
      hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))
    rw [scalarEmbed.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 P),hmean,map_zero]
  have hqE (y : Space) (θ : ℝ) : scalarEmbed (q (y,(θ : AddCircle P))) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => scalarEmbed (f (y,(s : AddCircle P)))) θ := by
    rw [hq]
    exact EulerAngleMeanZeroPrimitive.primitive_map scalarEmbed P _
      (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))) θ
  have hr := EulerCylinderAnglePrimitive.primitive_ae_classical P J
    (fun x => scalarEmbed (f x)) (fun x => scalarEmbed (q x)) (scalarEmbed.continuous.comp hf)
    hrepE hmeanE hqE
  rw [hval] at hr
  filter_upwards [hr,map_ae P scalarProject (EulerCylinderAnglePrimitive.primitive P (embed P u))]
    with x hq' hp
  exact hp.trans ((congrArg scalarProject hq').trans (project_embed (q x)))

/-- The actual scalar primitive is exactly the descended normalized integral. -/
theorem primitive_ae_constructed (u : CylinderL2 P ℝ)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a u))
    (f : LiftDomain P → ℝ) (hf : Continuous f)
    (hrep : (u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f)
    (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0) :
    (primitive P u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] classicalPrimitive P f hf hmean :=
  primitive_ae_classical P u hu f (classicalPrimitive P f hf hmean) hf hrep hmean
    (classicalPrimitive_cover P f hf hmean)

end EulerCylinderScalarPrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual L² angular average equals the literal mean of every continuous H³ representative. -/

noncomputable section

namespace EulerCylinderAngleAverage

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSobolevPointEvaluation EulerSpatialSobolevInverse EulerPressureSpatialRegularity
  EulerLpCylinderTranslation

variable (P : ℝ) [Fact (0 < P)]

theorem average_full_translation (a : LiftDomain P) (u : LiftL2 P) :
    average P (translation P a u) = translation P a (average P u) := by
  apply average_intertwines P (translation P a).toContinuousLinearMap
  intro s v
  exact translations_commute P a (coveringMap P (0,s)) v

def sobolevAverage (q : ℕ) : SobolevSpace P q →L[ℝ] SobolevSpace P q :=
  liftOperator P q (average P) (average_full_translation P)

theorem sobolevAverage_norm (q : ℕ) : ‖sobolevAverage P q‖ ≤ 1 :=
  (norm_liftOperator_le P q (average P) (average_full_translation P)).trans (average_norm P)

theorem sobolevAngleCurve_continuous {q : ℕ} (u : SobolevSpace P q) :
    Continuous (fun s : ℝ => sobolevTranslation P q (EulerCylinderAnglePrimitive.angleShift P s) u) :=
  (sobolevTranslation_continuous P u).comp (EulerCylinderAnglePrimitive.angleShift_continuous P)

theorem sobolevAverage_eq_integral {q : ℕ} (u : SobolevSpace P q) :
    sobolevAverage P q u = P⁻¹ • (∫ s in (0 : ℝ)..P,
      sobolevTranslation P q (EulerCylinderAnglePrimitive.angleShift P s) u) := by
  apply value_injective P
  change average P (value P u) = (valueOperator P q)
    (P⁻¹ • (∫ s in (0 : ℝ)..P,
      sobolevTranslation P q (EulerCylinderAnglePrimitive.angleShift P s) u))
  rw [map_smul, ← (valueOperator P q).intervalIntegral_comp_comm
    ((sobolevAngleCurve_continuous P u).intervalIntegrable 0 P)]
  rfl

theorem pointEvaluation_average_kernel (u : SobolevSpace P 3) (x : LiftDomain P) :
    pointEvaluation P x (sobolevAverage P 3 u) = P⁻¹ • (∫ s in (0 : ℝ)..P,
      representative P u (x+EulerCylinderAnglePrimitive.angleShift P s)) := by
  rw [sobolevAverage_eq_integral, map_smul,
    ← (pointEvaluation P x).intervalIntegral_comp_comm
      ((sobolevAngleCurve_continuous P u).intervalIntegrable 0 P)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact EulerCylinderAnglePrimitive.pointEvaluation_translation P u _ x

/-- Pointwise identification with the actual normalized angular integral, at every angle. -/
theorem pointEvaluation_average_mean (u : SobolevSpace P 3)
    (f : LiftDomain P → Vector3) (hf : Continuous f)
    (hrep : (value P u : LiftDomain P → Vector3)=ᵐ[liftMeasure P] f)
    (y : Vector3) (θ : ℝ) :
    pointEvaluation P (y,(θ : AddCircle P)) (sobolevAverage P 3 u) =
      P⁻¹ • (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) := by
  rw [pointEvaluation_average_kernel, representative_eq P u f hf hrep]
  congr 1
  simp only [EulerCylinderAnglePrimitive.angleShift, Prod.mk_add_mk, add_zero, ← AddCircle.coe_add]
  rw [intervalIntegral.integral_comp_add_left (fun s : ℝ => f (y,(s : AddCircle P))) θ]
  have hp : Function.Periodic (fun s : ℝ => f (y,(s : AddCircle P))) P := by
    intro s
    change f (y,((s+P : ℝ) : AddCircle P)) = f (y,(s : AddCircle P))
    rw [AddCircle.coe_add_period]
  simpa only [add_zero, zero_add] using hp.intervalIntegral_add_eq θ 0

/-- The operator's zero kernel is precisely the classical zero-mean condition. -/
theorem average_eq_zero_iff (u : SobolevSpace P 3)
    (f : LiftDomain P → Vector3) (hf : Continuous f)
    (hrep : (value P u : LiftDomain P → Vector3)=ᵐ[liftMeasure P] f) :
    average P (value P u) = 0 ↔ ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0 := by
  constructor
  · intro h y
    have hz : sobolevAverage P 3 u = 0 := by
      apply value_injective P
      change average P (value P u) = (valueOperator P 3) 0
      simpa only [map_zero] using h
    have he := pointEvaluation_average_mean P u f hf hrep y 0
    rw [hz, map_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (inv_ne_zero (ne_of_gt (Fact.out : 0 < P)))
  · intro h
    have he (x : LiftDomain P) : representative P (sobolevAverage P 3 u) x = 0 := by
      obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective x.2
      have hx : x=(x.1,(θ : AddCircle P)) := by
        apply Prod.ext
        · rfl
        · exact hθ.symm
      rw [hx]
      change pointEvaluation P (x.1,(θ : AddCircle P)) (sobolevAverage P 3 u) = 0
      rw [pointEvaluation_average_mean P u f hf hrep, h, smul_zero]
    apply Lp.ext
    filter_upwards [representative_ae P (sobolevAverage P 3 u),
      Lp.coeFn_zero Vector3 2 (liftMeasure P)] with x hx hzero
    exact hx.trans ((he x).trans hzero.symm)

end EulerCylinderAngleAverage
end
end EulerChunkUnit


