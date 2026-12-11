-- Prove2me | Definitions.hex_36.hex_c7.Def_EulerChunk3641_010g
-- name    : EulerChunk3641_010g
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:27:13.869342+00:00
-- url     : https://prove2.me/theorems/36c7e014-5df7-52ee-82e1-c336776d434e
-- title:
--   Euler chunk 010g (seq10)
-- statement:
--   Euler chunk 010g, the tenth step in the Euler comparator chunk sequence: the next block of Euler-chunk definitions building on chunk 010fb, following the staged handoff under handoffs/euler/010g and the POST-SEQUENCE ordering (seq10 after 010fb). Formalization note: staged handoff, sandbox lake build OK wall 27.4s narrowed / 54s repointed; imports Def_EulerChunk3641_010fb plus nine Mathlib modules.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/010g/chunk_010g.lean (gate run116).

import Definitions.hex_36.hex_3a.Def_EulerChunk3641_010fb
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

/-! The literal angular vector potential on the periodic cylinder. -/

noncomputable section

namespace EulerPacketPeriodicPotential

open EulerSmoothLimit EulerPacketPiola EulerPacketAngularPotential EulerPacketCrossProduct
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  Set MeasureTheory
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

theorem liftIco_eq_periodicLift {E : Type*} (f : ℝ → E) (hf : Function.Periodic f P) :
    AddCircle.liftIco P 0 f = hf.lift := by
  funext θ
  change f (AddCircle.equivIco P 0 θ) = hf.lift θ
  exact (hf.lift_coe (AddCircle.equivIco P 0 θ)).symm.trans
    (congrArg hf.lift (AddCircle.coe_equivIco (p := P) (a := 0) (y := θ)))

def field (m : Space → Space) (A : LiftDomain P → Space) (x : LiftDomain P) : Space :=
  AddCircle.liftIco P 0 (potential P (m x.1) (fun θ => A (x.1,(θ : AddCircle P)))) x.2

omit [Fact (0 < P)] in
theorem angle_periodic (A : LiftDomain P → Space) (y : Space) :
    Function.Periodic (fun θ : ℝ => A (y,(θ : AddCircle P))) P := by
  intro θ
  change A (y,((θ+P : ℝ) : AddCircle P)) = A (y,(θ : AddCircle P))
  rw [AddCircle.coe_add_period]

theorem field_cover (m : Space → Space) (A : LiftDomain P → Space)
    (hA : Continuous A)
    (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y,(θ : AddCircle P))) = 0)
    (z : LiftTangent) :
    field P m A (coveringMap P z) =
      coveringPotential P m (localFieldLift P A 0) z := by
  have hAc : Continuous (fun θ : ℝ => A (z.1,(θ : AddCircle P))) :=
    hA.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))
  have hper := potential_periodic P (m z.1) _ hAc (angle_periodic P A z.1) (hmean z.1)
  change AddCircle.liftIco P 0 (potential P (m z.1) (fun θ => A (z.1,(θ : AddCircle P))))
    (z.2 : AddCircle P) = _
  rw [liftIco_eq_periodicLift P _ hper, Function.Periodic.lift_coe]
  simp only [coveringPotential, localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add]

theorem field_smooth (m : Space → Space) (A : LiftDomain P → Space)
    (hm : ContDiff ℝ ∞ m) (hnz : ∀ y, m y ≠ 0)
    (hA : ∀ x, ContDiff ℝ ∞ (localFieldLift P A x))
    (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y,(θ : AddCircle P))) = 0)
    (x : LiftDomain P) : ContDiff ℝ ∞ (localFieldLift P (field P m A) x) := by
  have hAc := smoothField_continuous P A hA
  have hQ := coveringPotential_contDiff P (le_of_lt (Fact.out : 0 < P)) m _ hm hnz (hA 0)
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
  have hx : x = coveringMap P (x.1,θ) := by
    apply Prod.ext
    · rfl
    · exact hθ.symm
  rw [hx, localFieldLift_cover]
  have he : localFieldLift P (field P m A) 0 = coveringPotential P m (localFieldLift P A 0) := by
    funext z
    simpa only [localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add, coveringMap] using
      field_cover P m A hAc hmean z
  rw [he]
  exact hQ.comp (contDiff_const.add contDiff_id)

theorem field_continuous (m : Space → Space) (A : LiftDomain P → Space)
    (hm : ContDiff ℝ ∞ m) (hnz : ∀ y, m y ≠ 0)
    (hA : ∀ x, ContDiff ℝ ∞ (localFieldLift P A x))
    (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y,(θ : AddCircle P))) = 0) :
    Continuous (field P m A) :=
  smoothField_continuous P _ (field_smooth P m A hm hnz hA hmean)

theorem field_vanishes (m : Space → Space) (A : LiftDomain P → Space)
    (y : Space) (hy : ∀ θ : AddCircle P, A (y,θ)=0) (θ : AddCircle P) :
    field P m A (y,θ)=0 := by
  unfold field
  have hzero : (fun s : ℝ => A (y,(s : AddCircle P))) = fun _ => 0 := funext fun s => hy s
  rw [hzero, potential_zero]
  rfl

/-- Angular integration preserves the compact spatial support of the input. -/
theorem field_compact (m : Space → Space) (A : LiftDomain P → Space)
    (hA : HasCompactSupport A) : HasCompactSupport (field P m A) := by
  let K : Set Space := Prod.fst '' tsupport A
  have hK : IsCompact K := hA.image continuous_fst
  apply HasCompactSupport.intro (hK.prod (isCompact_univ : IsCompact (univ : Set (AddCircle P))))
  intro x hx
  have hy : x.1 ∉ K := fun h => hx ⟨h,mem_univ _⟩
  apply field_vanishes P m A x.1 _ x.2
  intro θ
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  exact hy ⟨(x.1,θ),hs,rfl⟩

/-- The actual angular derivative of the genuine periodic potential. -/
theorem field_angle_derivative (m : Space → Space) (A : LiftDomain P → Space)
    (hm : ContDiff ℝ ∞ m) (hnz : ∀ y, m y ≠ 0)
    (hA : ∀ x, ContDiff ℝ ∞ (localFieldLift P A x))
    (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y,(θ : AddCircle P))) = 0)
    (x : LiftDomain P) :
    fieldDerivative P (0,1) (field P m A) x = potentialMultiplier (m x.1) (A x) := by
  have hAc := smoothField_continuous P A hA
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective x.2
  have hx : x = coveringMap P (x.1,θ) := by
    apply Prod.ext
    · rfl
    · exact hθ.symm
  rw [hx]
  unfold fieldDerivative
  rw [fderiv_localFieldLift_cover]
  have he : localFieldLift P (field P m A) 0 = coveringPotential P m (localFieldLift P A 0) := by
    funext z
    simpa only [localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add, coveringMap] using
      field_cover P m A hAc hmean z
  rw [he]
  simpa only [localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add, coveringMap] using
    coveringPotential_angle_derivative P m _ (x.1,θ)
    ((hA 0).continuous.comp (continuous_const.prodMk continuous_id))
    ((coveringPotential_contDiff P (le_of_lt (Fact.out : 0 < P)) m _ hm hnz (hA 0)).differentiable
      (by simp) _)

end EulerPacketPeriodicPotential
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal periodic vector potential as an actual continuous cylinder L² path. -/

noncomputable section

namespace EulerCylinderPotential

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerCylinderSmoothOrbit EulerLpCylinderTranslation
  EulerLpCylinderRectangular EulerCylinderAnglePrimitive EulerMeanCoefficients
  EulerPacketCrossProduct EulerParameterWordGevrey EulerGevrey
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (B : C(K,Space →ᵇ Space →L[ℝ] Space))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
  (p : C(K,LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

def potentialPath : C(K,LiftL2 P) := fullMultiplierMap P B (pathPrimitive P p)

include hB hp in
theorem potentialPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (potentialPath P B p)) :=
  product_orbit_contDiff P B hB (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp)

def potentialField (t : K) : LiftDomain P → Space :=
  pointField P (potentialPath P B p) (potentialPath_orbit P B hB p hp) t

theorem potentialPath_ae (t : K) :
    (potentialPath P B p t : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => B t x.1 (pointField P (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp) t x) := by
  filter_upwards [EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (B t))
      (pathPrimitive P p t),
    pointField_ae P (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp) t] with x hB hp
  exact hB.trans (congrArg (B t x.1) hp)

/-- The canonical representative is the coefficient times the literal angular primitive. -/
theorem potentialField_formula
    (hmean : ∀ t y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y,(s : AddCircle P))) = 0)
    (t : K) (y : Space) (θ : ℝ) :
    potentialField P B hB p hp t (y,(θ : AddCircle P)) =
      B t y (EulerAngleMeanZeroPrimitive.primitive P
        (fun s => pointField P p hp t (y,(s : AddCircle P))) θ) := by
  have he : potentialField P B hB p hp t = fun x =>
      B t x.1 (pointField P (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp) t x) := by
    apply Measure.eq_of_ae_eq
      ((pointField_ae P (potentialPath P B p) (potentialPath_orbit P B hB p hp) t).symm.trans
        (potentialPath_ae P B p hp t))
    · exact smoothField_continuous P _ (pointField_smooth P _ _ t)
    · exact ((B t).continuous.comp continuous_fst).clm_apply
        (smoothField_continuous P _ (pointField_smooth P _ _ t))
  rw [he]
  change B t y (pointField P (pathPrimitive P p)
    (pathPrimitive_orbit_contDiff P p hp) t (y,(θ : AddCircle P))) = _
  rw [pointField_primitive_formula P p hp hmean t y θ]

theorem potentialField_source_formula
    (hmean : ∀ t y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y,(s : AddCircle P))) = 0)
    (m : K → Space → Space) (hBm : ∀ t y, B t y = potentialMultiplier (m t y))
    (t : K) (y : Space) (θ : ℝ) :
    potentialField P B hB p hp t (y,(θ : AddCircle P)) =
      EulerPacketAngularPotential.potential P (m t y)
        (fun s => pointField P p hp t (y,(s : AddCircle P))) θ := by
  rw [potentialField_formula P B hB p hp hmean t y θ, hBm]
  exact EulerAngleMeanZeroPrimitive.primitive_map _ P _
    ((smoothField_continuous P _ (pointField_smooth P p hp t)).comp
      (continuous_const.prodMk (AddCircle.continuous_mk' P))) θ

/-- The L² construction is the same actual field used in the compact Piola construction. -/
theorem potentialField_eq_periodic
    (hmean : ∀ t y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y,(s : AddCircle P))) = 0)
    (m : K → Space → Space) (hBm : ∀ t y, B t y = potentialMultiplier (m t y))
    (t : K) :
    potentialField P B hB p hp t = EulerPacketPeriodicPotential.field P (m t) (pointField P p hp t) := by
  funext x
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective x.2
  have hx : x=(x.1,(θ : AddCircle P)) := by
    apply Prod.ext
    · rfl
    · exact hθ.symm
  rw [hx, potentialField_source_formula P B hB p hp hmean m hBm t x.1 θ]
  have h := EulerPacketPeriodicPotential.field_cover P (m t) (pointField P p hp t)
    (smoothField_continuous P _ (pointField_smooth P p hp t)) (hmean t) (x.1,θ)
  simpa only [coveringMap, EulerPacketPiola.coveringPotential, localFieldLift,
    Prod.fst_zero, Prod.snd_zero, zero_add] using h.symm

include hB hp in
/-- Angular integration and multiplication retain the input radius and external shift. -/
theorem potentialPath_block_bound {ι : Type*} [Fintype ι]
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbB : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) a‖ ≤ C*majorant Rc 0 n)
    (d : ℕ) (hbp : ∀ n, block directions q (fun a : LiftTangent => pathTranslate P a p) n 0 ≤
      D*majorant R d n) (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (potentialPath P B p)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C*(P*D))*majorant R d n := by
  apply product_orbit_block_bound P B hB directions hd q (pathPrimitive P p)
    (pathPrimitive_orbit_contDiff P p hp) Rc C R (P*D) hRc hC
    (mul_nonneg (le_of_lt (Fact.out : 0 < P)) hD) hR hbB d _ n
  intro j
  have h := pathPrimitive_block_bound P directions q
    (fun a : LiftTangent => pathTranslate P a p) hp j 0
  simp only [pathPrimitive_translation] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (hbp j) (le_of_lt (Fact.out : 0 < P))).trans_eq
    (mul_assoc P D _).symm)

end EulerCylinderPotential
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine time derivatives for the full-cylinder rectangular products. -/

noncomputable section

namespace EulerLpCylinderRectangular

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerVolterraConvolution
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (T : ℝ) (hT : 0 ≤ T)
  (A A₁ : C(Icc (0 : ℝ) T,Space →ᵇ E →L[ℝ] F))

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P F) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P F) := inferInstance

variable
  (hA : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
    HasDerivWithinAt (fun s => extendPath T hT A s x)
      (extendPath T hT A₁ t x) (Icc (0 : ℝ) T) t)

include hA

theorem fullPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (fullPathMap P A))
      (fullPathMap P A₁ t) (Icc (0 : ℝ) T) t := by
  have hfield := EulerBoundedFieldTimeDerivative.hasDerivWithinAt T hT A A₁ hA t t.property
  have hlinear : HasFDerivAt
      (fun B : Space →ᵇ E →L[ℝ] F => fullOperatorMap P B)
      (fullOperatorMap P) (extendPath T hT A t) :=
    (fullOperatorMap P).hasFDerivAt
  have hd := hlinear.comp_hasDerivWithinAt (t : ℝ) hfield
  change HasDerivWithinAt (fun s => fullOperatorMap P (A (projIcc 0 T hT s)))
    (fullOperatorMap P (A₁ t)) (Icc (0 : ℝ) T) t
  change HasDerivWithinAt (fun s => fullOperatorMap P (A (projIcc 0 T hT s)))
    (fullOperatorMap P (A₁ (projIcc 0 T hT t))) (Icc (0 : ℝ) T) t at hd
  rwa [projIcc_of_mem hT t.property] at hd

theorem fullProduct_hasDerivWithinAt
    (u u₁ : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hu : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT u) (u₁ t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (fullMultiplierMap P A u))
      (fullMultiplierMap P A₁ u t + fullMultiplierMap P A u₁ t)
      (Icc (0 : ℝ) T) t := by
  have hd := (fullPath_hasDerivWithinAt P T hT A A₁ hA t).clm_apply (hu t)
  change HasDerivWithinAt
    (fun s => fullOperatorMap P (A (projIcc 0 T hT s)) (u (projIcc 0 T hT s)))
    (fullOperatorMap P (A₁ t) (u t) + fullOperatorMap P (A t) (u₁ t))
    (Icc (0 : ℝ) T) t
  change HasDerivWithinAt
    (fun s => fullOperatorMap P (A (projIcc 0 T hT s)) (u (projIcc 0 T hT s)))
    (fullOperatorMap P (A₁ t) (u (projIcc 0 T hT t)) +
      fullOperatorMap P (A (projIcc 0 T hT t)) (u₁ t))
    (Icc (0 : ℝ) T) t at hd
  rwa [projIcc_of_mem hT t.property] at hd

end EulerLpCylinderRectangular
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual one-sided time differentiation of the packet's spatial curl corrector. -/

noncomputable section

namespace EulerPacketPiola

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerTransportDerivatives EulerCylinderSmoothOrbit
  EulerLpCylinderTranslation EulerVolterraConvolution EulerLiftedWeakDerivative EulerMeanBoundary
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  (T : ℝ) (hT : 0 ≤ T) (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hd

/-- The two product-rule terms are derived from the genuine L² evolution and actual inverse frame derivative. -/
theorem matrixSlowCurl_hasDerivWithinAt (t : Icc (0 : ℝ) T) (x : LiftDomain P)
    (G : ℝ → Space →L[ℝ] Space) (G₁ : Space →L[ℝ] Space)
    (hG : HasDerivWithinAt G G₁ (Icc (0 : ℝ) T) t) :
    HasDerivWithinAt
      (fun r => curlMatrix ((fieldFDeriv P (pointField P p hp (projIcc 0 T hT r)) x).comp
        ((ContinuousLinearMap.inl ℝ Space ℝ).comp (G r))))
      (curlMatrix ((fieldFDeriv P (pointField P f hf t) x).comp
          ((ContinuousLinearMap.inl ℝ Space ℝ).comp (G t))) +
        curlMatrix ((fieldFDeriv P (pointField P p hp t) x).comp
          ((ContinuousLinearMap.inl ℝ Space ℝ).comp G₁)))
      (Icc (0 : ℝ) T) t := by
  have hL : HasDerivWithinAt (fun r => (ContinuousLinearMap.inl ℝ Space ℝ).comp (G r))
      ((ContinuousLinearMap.inl ℝ Space ℝ).comp G₁) (Icc (0 : ℝ) T) t := by
    have h := ((hasDerivAt_const (t : ℝ) (ContinuousLinearMap.inl ℝ Space ℝ)).hasDerivWithinAt).clm_comp hG
    simpa only [ContinuousLinearMap.zero_comp, zero_add] using h
  have hD := pointField_fderiv_hasDerivWithinAt P T hT p f hp hf hd t x
  have h := curlOperator.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (hD.clm_comp hL)
  simpa only [Function.comp_def, map_add, curlOperator_apply, projIcc_of_mem hT t.property] using h

/-- This is the literal lifted curl in the Piola packet construction, including both time endpoints. -/
theorem liftedSlowCurl_hasDerivWithinAt (t : Icc (0 : ℝ) T) (x : LiftDomain P)
    (F : ℝ → Space → Space ≃L[ℝ] Space) (G₁ : Space →L[ℝ] Space)
    (hG : HasDerivWithinAt (fun r => (F r x.1).symm.toContinuousLinearMap) G₁
      (Icc (0 : ℝ) T) t) :
    HasDerivWithinAt
      (fun r => liftedSlowCurl P (F r) (pointField P p hp (projIcc 0 T hT r)) x)
      (liftedSlowCurl P (F t) (pointField P f hf t) x +
        curlMatrix ((fieldFDeriv P (pointField P p hp t) x).comp
          ((ContinuousLinearMap.inl ℝ Space ℝ).comp G₁)))
      (Icc (0 : ℝ) T) t :=
  matrixSlowCurl_hasDerivWithinAt P T hT p f hp hf hd t x
    (fun r => (F r x.1).symm.toContinuousLinearMap) G₁ hG

end EulerPacketPiola
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine time derivatives of the constructed vector potential and its slow curl. -/

noncomputable section

namespace EulerCylinderPotential

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerLiftedWeakDerivative EulerCylinderSmoothOrbit
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerCylinderAnglePrimitive
  EulerMeanCoefficients EulerVolterraConvolution EulerMeanBoundary EulerPacketPiola
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] (T : ℝ) (hT : 0 ≤ T)
  (B B₁ : C(Icc (0 : ℝ) T,Space →ᵇ Space →L[ℝ] Space))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
  (hB₁ : ContDiff ℝ ∞ (translateCoefficientPath B₁))
  (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))

def potentialDerivative : C(Icc (0 : ℝ) T,LiftL2 P) :=
  potentialPath P B₁ p + potentialPath P B f

include hB hB₁ hp hf in
theorem potentialDerivative_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (potentialDerivative P T B B₁ p f)) := by
  simp only [potentialDerivative, map_add]
  exact (potentialPath_orbit P B₁ hB₁ p hp).add (potentialPath_orbit P B hB f hf)

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

variable
  (hBt : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
    HasDerivWithinAt (fun s => extendPath T hT B s x)
      (extendPath T hT B₁ t x) (Icc (0 : ℝ) T) t)
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hBt hd

theorem potentialPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (potentialPath P B p))
      (potentialDerivative P T B B₁ p f t) (Icc (0 : ℝ) T) t :=
  fullProduct_hasDerivWithinAt P T hT B B₁ hBt (pathPrimitive P p) (pathPrimitive P f)
    (pathPrimitive_time_derivative P T hT p f hd) t

theorem potentialField_hasDerivWithinAt (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    HasDerivWithinAt (fun r => potentialField P B hB p hp (projIcc 0 T hT r) x)
      (pointField P (potentialDerivative P T B B₁ p f)
        (potentialDerivative_orbit P T B B₁ hB hB₁ p f hp hf) t x) (Icc (0 : ℝ) T) t :=
  pointField_hasDerivWithinAt P T hT (potentialPath P B p) (potentialDerivative P T B B₁ p f)
    (potentialPath_orbit P B hB p hp) (potentialDerivative_orbit P T B B₁ hB hB₁ p f hp hf)
    (potentialPath_hasDerivWithinAt P T hT B B₁ p f hBt hd) t x

/-- The actual curl derivative is obtained from the constructed potential, not assumed as a profile jet. -/
theorem potentialCurl_hasDerivWithinAt (t : Icc (0 : ℝ) T) (x : LiftDomain P)
    (F : ℝ → Space → Space ≃L[ℝ] Space) (G₁ : Space →L[ℝ] Space)
    (hG : HasDerivWithinAt (fun r => (F r x.1).symm.toContinuousLinearMap) G₁
      (Icc (0 : ℝ) T) t) :
    HasDerivWithinAt
      (fun r => liftedSlowCurl P (F r) (potentialField P B hB p hp (projIcc 0 T hT r)) x)
      (liftedSlowCurl P (F t)
          (pointField P (potentialDerivative P T B B₁ p f)
            (potentialDerivative_orbit P T B B₁ hB hB₁ p f hp hf) t) x +
        curlMatrix ((fieldFDeriv P (potentialField P B hB p hp t) x).comp
          ((ContinuousLinearMap.inl ℝ Space ℝ).comp G₁)))
      (Icc (0 : ℝ) T) t :=
  liftedSlowCurl_hasDerivWithinAt P T hT (potentialPath P B p) (potentialDerivative P T B B₁ p f)
    (potentialPath_orbit P B hB p hp) (potentialDerivative_orbit P T B B₁ hB hB₁ p f hp hf)
    (potentialPath_hasDerivWithinAt P T hT B B₁ p f hBt hd) t x F G₁ hG

end EulerCylinderPotential
end
end EulerChunkUnit

section EulerChunkUnit

/-! The source vector potential has its genuine, explicitly constructed time derivative. -/

noncomputable section

namespace EulerSourcePotentialCoefficient

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerPacketCrossProduct
  EulerVolterraConvolution EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerCylinderPotential
open scoped ContDiff BoundedContinuousFunction

variable (T : ℝ) (hT : 0 ≤ T)
  (m m₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) Space)
  (c : ℝ) (hc : 0 < c) (hm : ∀ t y, c ≤ ‖m.field t y‖^2)

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

variable (hmt : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Space,
  HasDerivWithinAt (fun r => extendPath T hT m.field r y)
    (extendPath T hT m₁.field t y) (Icc (0 : ℝ) T) t)

include hmt in
/-- The polynomial coefficient really differentiates the actual source multiplier. -/
theorem potentialCoefficient_hasDerivWithinAt (t : Icc (0 : ℝ) T) (y : Space) :
    HasDerivWithinAt (fun r => extendPath T hT (potentialCoefficient m c hc hm) r y)
      (potentialTimeCoefficient m m₁ c hc hm t y) (Icc (0 : ℝ) T) t := by
  have hn : extendPath T hT m.field t y ≠ 0 := by
    change m.field (projIcc 0 T hT t) y ≠ 0
    rw [projIcc_of_mem hT t.property]
    intro hz
    have h := hm t y
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    linarith
  have h := potentialMultiplier_hasDerivWithinAt (Icc (0 : ℝ) T) t
    (fun r => extendPath T hT m.field r y) (extendPath T hT m₁.field t y)
    (hmt t t.property y) hn
  convert h using 1 <;> try rfl
  · funext r
    exact potentialCoefficient_apply m c hc hm (projIcc 0 T hT r) y
  · rw [potentialTimeCoefficient_apply]
    change potentialMultiplierDerivative (m.field t y) (m₁.field t y) =
      potentialMultiplierDerivative (m.field (projIcc 0 T hT t) y) (m₁.field (projIcc 0 T hT t) y)
    rw [projIcc_of_mem hT t.property]

variable (P : ℝ) [Fact (0 < P)]
  (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hmt hd in
/-- Q_t is constructed from m, m_t, A and A_t; no regularity of Q is assumed. -/
theorem sourcePotentialPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (potentialPath P (potentialCoefficient m c hc hm) p))
      (potentialDerivative P T (potentialCoefficient m c hc hm)
        (potentialTimeCoefficient m m₁ c hc hm) p f t) (Icc (0 : ℝ) T) t := by
  have hcoeff : ∀ r ∈ Icc (0 : ℝ) T, ∀ y : Space,
      HasDerivWithinAt (fun s => extendPath T hT (potentialCoefficient m c hc hm) s y)
        (extendPath T hT (potentialTimeCoefficient m m₁ c hc hm) r y) (Icc (0 : ℝ) T) r := by
    intro r hr y
    have h := potentialCoefficient_hasDerivWithinAt T hT m m₁ c hc hm hmt ⟨r,hr⟩ y
    exact h.congr_deriv (congrArg (fun z : Icc (0 : ℝ) T =>
      potentialTimeCoefficient m m₁ c hc hm z y) (projIcc_of_mem hT hr).symm)
  have h := potentialPath_hasDerivWithinAt P T hT (potentialCoefficient m c hc hm)
    (potentialTimeCoefficient m m₁ c hc hm) p f hcoeff hd t
  exact h

end EulerSourcePotentialCoefficient
end
end EulerChunkUnit


