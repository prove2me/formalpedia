-- Prove2me | Definitions.hex_82.hex_44.Def_EulerChunk3641_014ga2u
-- name    : EulerChunk3641_014ga2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:14:25.041692+00:00
-- url     : https://prove2.me/theorems/82449c82-c3df-5794-affd-713b5c9e8e0a
-- title:
--   EulerChunk3641_014ga2u
-- statement:
--   EulerChunk3641_014ga2u is a chunk in the Euler 3641 development, following the published EulerChunk3641_014fb2u chunk. It continues the Euler argument, importing only that published predecessor chunk.

import Definitions.hex_5f.hex_7b.Def_EulerChunk3641_014fb2u

section EulerChunkUnit

/-!
# Literal recursive forcing is an actual smooth cylinder L² path

Only the already constructed prefix fields, the true time derivative of the
previous corrector, its scalar-pressure gradient, and the actual coefficient
paths enter. No equation or cancellation for the new profile is assumed.
-/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion EulerFiniteGrades

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- Both finite nonlinear convolutions are formed from the actual earlier fields. -/
def PrefixFields.nonlinear (F : PrefixFields P T p a) (C : CoefficientData P T O) (hp : 1 ≤ p) :
    Field P T (fun z => nonlinearGrade (p+1) p (O.inverseFrame z) (O.normal z) (knownJets O p a z)) := by
  let J := F.knownJet O hp
  let S := Field.convolution (p+1) p
    (fun i j z => slowAdvection (O.inverseFrame z) (knownJets O p a z i) (knownJets O p a z j))
    (fun i j => SpatialJetField.slowAdvection C.inverse (J i) (J j))
  let A := Field.convolution (p+1) (p+1)
    (fun i j z => fastAdvection (O.normal z) (knownJets O p a z i) (knownJets O p a z j))
    (fun i j => SpatialJetField.fastAdvection C.normal (J i) (J j))
  exact (S.add A).congr (fun _ _ _ => rfl)

/-- The manuscript's exact knownForce expression has a genuine path and all spatial derivatives. -/
def PrefixFields.knownForce (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hp : 1 ≤ p) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure)) :
    Field P T (EulerPacketProfileRecursion.knownForce O p a) := by
  let L := Field.linearPart C.strain (F.corrector (p-1) (by omega)) Ct hT hCt O.interval C.interval_eq
  let Q := Field.slowPressure C.inverse (a (p-1)).highPressure pressure
  exact (((L.add Q).add (F.nonlinear C hp)).neg).congr (fun _ _ _ => rfl)

/-- The actual mean-force raw field is also represented in cylinder L². -/
def PrefixFields.meanForce (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hp : 1 ≤ p) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure)) :
    Field P T (EulerPacketProfileRecursion.meanForce O p a) :=
  ((F.knownForce C hp hT Ct hCt pressure).angleMean).congr (fun _ _ _ => by
    rw [EulerPacketProfileRecursion.meanForce,C.period_eq])

/-- Once the actual new mean has been supplied, the exact high-force expression is admissible as a path. -/
def PrefixFields.highForce (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hp : 2 ≤ p) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure))
    (newMean : Field P T (meanResult O p a).1) :
    Field P T (EulerPacketProfileRecursion.highForce O p a) := by
  let K := F.knownForce C (by omega) hT Ct hCt pressure
  let M := F.meanForce C (by omega) hT Ct hCt pressure
  let A := SpatialJetField.fastAdvection C.normal
    (SpatialJetField.ofField O.interval newMean)
    (SpatialJetField.ofField O.interval (F.high 1 (by omega)))
  exact ((K.sub M).sub A).congr (fun _ _ _ => rfl)

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine periodicity and zero-mean identities for raw cylinder-path witnesses. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerPacketPointJets
  EulerPacketProfileRecursion EulerPeriodicDerivativeMean
open scoped ContDiff

namespace Field

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

include G in
theorem raw_periodic (t : Icc (0 : ℝ) T) (x : Space) :
    Function.Periodic (fun θ => raw (t,(x,θ))) P := by
  intro θ
  change raw (t,(x,θ+P)) = raw (t,(x,θ))
  rw [G.raw_eq,G.raw_eq,AddCircle.coe_add_period]

include G in
theorem raw_angle_continuous (t : Icc (0 : ℝ) T) (x : Space) :
    Continuous (fun θ : ℝ => raw (t,(x,θ))) :=
  (G.raw_smooth t).continuous.comp (continuous_const.prodMk continuous_id)

include G in
theorem raw_angle_hasDerivAt (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    HasDerivAt (fun s => raw (t,(x,s)))
      (fderiv ℝ (fun y => raw (t,y)) (x,θ) (0,1)) θ := by
  have h := ((G.raw_smooth t).differentiable (by simp) (x,θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ x).prodMk (hasDerivAt_id θ))
  exact h

include G in
theorem raw_angle_derivative_continuous (t : Icc (0 : ℝ) T) (x : Space) :
    Continuous (fun θ => fderiv ℝ (fun y => raw (t,y)) (x,θ) (0,1)) :=
  (((G.raw_smooth t).fderiv_right (m := ∞) (by simp)).continuous.comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

include G in
theorem raw_angle_derivative_integral (t : Icc (0 : ℝ) T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, fderiv ℝ (fun y => raw (t,y)) (x,θ) (0,1)) = 0 :=
  integral_derivative_eq_zero P _ _ (G.raw_angle_hasDerivAt t x)
    (G.raw_angle_derivative_continuous t x) (G.raw_periodic t x)

include G in
theorem subtract_mean_integral (t : Icc (0 : ℝ) T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, (raw-EulerPacketProfileRecursion.angleMean P raw) (t,(x,θ))) = 0 := by
  have hP : P ≠ 0 := ne_of_gt (Fact.out : 0 < P)
  change (∫ θ in (0 : ℝ)..P, raw (t,(x,θ))-
    P⁻¹ • (∫ s in (0 : ℝ)..P, raw (t,(x,s)))) = 0
  rw [intervalIntegral.integral_sub ((G.raw_angle_continuous t x).intervalIntegrable 0 P)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_smul,
    mul_inv_cancel₀ hP,one_smul,sub_self]

end Field

variable {P T : ℝ} [Fact (0 < P)] {rawB rawA normal : VectorField}

/-- A new angle-independent mean cannot contribute angular mean to its primary interaction. -/
theorem mean_primary_integral_zero (N : VectorCoefficient T normal)
    (A : Field P T rawA) (s : Set ℝ)
    (hB : ∀ (t : Icc (0 : ℝ) T) x θ, rawB (t,(x,θ)) = rawB (t,(x,0)))
    (t : Icc (0 : ℝ) T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, fastAdvection (normal (t,(x,θ)))
      (slicedJet s rawB (t,(x,θ))) (slicedJet s rawA (t,(x,θ)))) = 0 := by
  have he : (fun θ => fastAdvection (normal (t,(x,θ)))
      (slicedJet s rawB (t,(x,θ))) (slicedJet s rawA (t,(x,θ)))) =
      fun θ => inner ℝ (N.path t x) (rawB (t,(x,0))) •
        fderiv ℝ (fun y => rawA (t,y)) (x,θ) (0,1) := by
    funext θ
    change inner ℝ (normal (t,(x,θ))) (rawB (t,(x,θ))) •
      (slicedJet s rawA (t,(x,θ))).2 angleDirection = _
    rw [N.raw_eq,hB,slicedJet_angle]
  rw [he]
  exact integral_constant_smul_derivative_eq_zero P _ _ _ (A.raw_angle_hasDerivAt t x)
    (A.raw_angle_derivative_continuous t x) (A.raw_periodic t x)

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal recursively constructed high forcing has zero angular mean. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerCylinderAngleAverage EulerCylinderSmoothOrbit

variable {P T : ℝ} [Fact (0 < P)]

theorem Field.average_zero_of_raw_integral {raw : VectorField} (G : Field P T raw)
    (h : ∀ (t : Icc (0 : ℝ) T) x, (∫ θ in (0 : ℝ)..P, raw (t,(x,θ))) = 0)
    (t : Icc (0 : ℝ) T) : average P (G.path t) = 0 := by
  apply (pointField_mean_zero_iff P G.path G.orbit t).mpr
  intro x
  convert h t x using 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact (G.raw_eq t x θ).symm

variable {O : Operators} {p : ℕ} {a : ℕ → Profile}

theorem PrefixFields.highForce_mean_zero (F : PrefixFields P T p a)
    (C : CoefficientData P T O) (hp : 2 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure))
    (newMean : Field P T (meanResult O p a).1)
    (hB : ∀ (t : Icc (0 : ℝ) T) x θ,
      (meanResult O p a).1 (t,(x,θ)) = (meanResult O p a).1 (t,(x,0)))
    (t : Icc (0 : ℝ) T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, EulerPacketProfileRecursion.highForce O p a (t,(x,θ))) = 0 := by
  let K := F.knownForce C (by omega) hT Ct hCt pressure
  let A := SpatialJetField.fastAdvection C.normal
    (SpatialJetField.ofField O.interval newMean)
    (SpatialJetField.ofField O.interval (F.high 1 (by omega)))
  have hK : IntervalIntegrable (fun θ => EulerPacketProfileRecursion.knownForce O p a (t,(x,θ)) -
      EulerPacketProfileRecursion.meanForce O p a (t,(x,θ))) volume 0 P := by
    simpa only [EulerPacketProfileRecursion.meanForce,C.period_eq,Pi.sub_apply] using
      ((K.sub K.angleMean).raw_angle_continuous t x).intervalIntegrable 0 P
  have hA : IntervalIntegrable (fun θ => fastAdvection (O.normal (t,(x,θ)))
      (slicedJet O.interval (meanResult O p a).1 (t,(x,θ)))
      (slicedJet O.interval (a 1).high (t,(x,θ)))) volume 0 P :=
    (A.raw_angle_continuous t x).intervalIntegrable 0 P
  change (∫ θ in (0 : ℝ)..P, (EulerPacketProfileRecursion.knownForce O p a (t,(x,θ)) -
    EulerPacketProfileRecursion.meanForce O p a (t,(x,θ))) -
      fastAdvection (O.normal (t,(x,θ)))
        (slicedJet O.interval (meanResult O p a).1 (t,(x,θ)))
        (slicedJet O.interval (a 1).high (t,(x,θ)))) = 0
  rw [intervalIntegral.integral_sub hK hA]
  have hm : (∫ θ in (0 : ℝ)..P, EulerPacketProfileRecursion.knownForce O p a (t,(x,θ)) -
      EulerPacketProfileRecursion.meanForce O p a (t,(x,θ))) = 0 := by
    simpa only [EulerPacketProfileRecursion.meanForce,C.period_eq,Pi.sub_apply] using
      K.subtract_mean_integral t x
  rw [hm,mean_primary_integral_zero C.normal (F.high 1 (by omega)) O.interval hB t x,sub_self]

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Actual spatial reflection on ordinary R³ L².  Reflection preserves the
closed gradient and solenoidal spaces and commutes with the genuine Helmholtz
projection.  The scalar test is reflected with a minus sign so its gradient
has the same pullback as an ordinary vector field.
-/

noncomputable section

namespace EulerMeanSolenoidal

open MeasureTheory InnerProductSpace EulerSmoothLimit
open scoped ContDiff

theorem measurePreserving_reflection :
    MeasurePreserving (fun x : Space => -x) (volume : Measure Space) volume :=
  Measure.measurePreserving_neg volume

def reflection : L2 →ₗᵢ[ℝ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : Space => -x) measurePreserving_reflection

theorem reflection_ae (u : L2) : reflection u =ᵐ[volume] fun x => u (-x) :=
  Lp.coeFn_compMeasurePreserving u measurePreserving_reflection

@[simp] theorem reflection_involutive (u : L2) : reflection (reflection u) = u := by
  apply Lp.ext
  filter_upwards [reflection_ae (reflection u),
    measurePreserving_reflection.quasiMeasurePreserving.ae (reflection_ae u)] with x hx hy
  rw [hx, hy, neg_neg]

theorem reflection_norm (u : L2) : ‖reflection u‖ = ‖u‖ := reflection.norm_map u

theorem reflection_inner_shift (u v : L2) : ⟪reflection u, v⟫_ℝ = ⟪u, reflection v⟫_ℝ := by
  calc
    _ = ⟪reflection u, reflection (reflection v)⟫_ℝ := by rw [reflection_involutive]
    _ = _ := reflection.inner_map_map u (reflection v)

/-- The two signs in the derivative of `-f(-x)` cancel. -/
theorem fderiv_neg_reflect {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space → F) (hf : Differentiable ℝ f) (x : Space) :
    fderiv ℝ (fun y => -f (-y)) x = fderiv ℝ f (-x) := by
  have hd : HasFDerivAt f (fderiv ℝ f (-x)) ((-id) x) := (hf (-x)).hasFDerivAt
  have hh := (hd.comp x (hasFDerivAt_id (𝕜 := ℝ) x).neg).neg
  have he : -((fderiv ℝ f (-x)).comp (-(ContinuousLinearMap.id ℝ Space))) =
      fderiv ℝ f (-x) := by
    ext v
    simp
  rw [he] at hh
  exact hh.fderiv

theorem gradient_neg_reflect (φ : Space → ℝ) (hφ : Differentiable ℝ φ) (x : Space) :
    gradient (fun y => -φ (-y)) x = gradient φ (-x) := by
  simp only [gradient, fderiv_neg_reflect φ hφ]

theorem reflected_generator {g : L2} (hg : g ∈ gradientGenerators) :
    reflection g ∈ gradientGenerators := by
  obtain ⟨φ, hc, hs, hg⟩ := hg
  refine ⟨fun x => -φ (-x), (hc.comp_homeomorph (Homeomorph.neg Space)).neg,
    (hs.comp contDiff_id.neg).neg, ?_⟩
  filter_upwards [reflection_ae g,
    measurePreserving_reflection.quasiMeasurePreserving.ae hg] with x hx hy
  rw [hx, hy, gradient_neg_reflect φ (hs.differentiable (by simp))]

theorem reflection_gradient_mem {g : L2} (hg : g ∈ gradientSpace) :
    reflection g ∈ gradientSpace := by
  let ρ := reflection.toContinuousLinearMap
  have hspan : Submodule.span ℝ gradientGenerators ≤ gradientSpace.comap ρ.toLinearMap := by
    apply Submodule.span_le.2
    intro f hf
    exact (Submodule.span ℝ gradientGenerators).le_topologicalClosure
      (Submodule.subset_span (reflected_generator hf))
  exact (Submodule.span ℝ gradientGenerators).topologicalClosure_minimal hspan
    (gradientSpace_closed.preimage ρ.continuous) hg

theorem reflection_solenoidal_mem {u : L2} (hu : u ∈ solenoidalSpace) :
    reflection u ∈ solenoidalSpace := by
  intro g hg
  calc
    ⟪g, reflection u⟫_ℝ = ⟪reflection (reflection g), reflection u⟫_ℝ := by
      rw [reflection_involutive]
    _ = ⟪reflection g, u⟫_ℝ := reflection.inner_map_map _ _
    _ = 0 := hu _ (reflection_gradient_mem hg)

theorem solenoidalSpace_map_reflection :
    solenoidalSpace.map reflection.toLinearMap = solenoidalSpace := by
  apply le_antisymm
  · rintro u ⟨v, hv, rfl⟩
    exact reflection_solenoidal_mem hv
  · intro u hu
    exact ⟨reflection u, reflection_solenoidal_mem hu, reflection_involutive u⟩

/-- The actual ordinary Helmholtz projection commutes with reflection. -/
theorem solenoidalProjection_reflection (u : L2) :
    reflection (solenoidalProjection u) = solenoidalProjection (reflection u) := by
  have hmap := solenoidalSpace_map_reflection
  let : (solenoidalSpace.map reflection.toLinearMap).HasOrthogonalProjection := by
    rw [hmap]
    infer_instance
  simpa only [solenoidalProjection, hmap] using reflection.map_starProjection solenoidalSpace u

theorem reflection_translation (a : Space) (u : L2) :
    reflection (translation a u) = translation (-a) (reflection u) := by
  apply Lp.ext
  filter_upwards [reflection_ae (translation a u),
    measurePreserving_reflection.quasiMeasurePreserving.ae (translation_ae a u),
    translation_ae (-a) (reflection u),
    (measurePreserving_add_right (volume : Measure Space) (-a)).quasiMeasurePreserving.ae
      (reflection_ae u)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  congr 1
  abel

end EulerMeanSolenoidal
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine spatial reflection on the mean time Hilbert spaces. -/

noncomputable section

namespace EulerMeanTimeReflection

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  EulerTimeLp EulerTerminalTimePrimitive EulerTimeLpBoundedMap EulerTimeH1Reconstruction

/-- Reflection restricted to the actual ordinary solenoidal subspace. -/
def solenoidalReflection : solenoidalSpace →ₗᵢ[ℝ] solenoidalSpace where
  toLinearMap := (reflection.toLinearMap.comp solenoidalSpace.subtype).codRestrict
    solenoidalSpace (fun u => reflection_solenoidal_mem u.property)
  norm_map' := fun u => reflection.norm_map (u : L2)

@[simp] theorem solenoidalReflection_coe (u : solenoidalSpace) :
    (solenoidalReflection u : L2) = reflection (u : L2) := rfl

@[simp] theorem solenoidalReflection_involutive (u : solenoidalSpace) :
    solenoidalReflection (solenoidalReflection u) = u :=
  Subtype.ext (reflection_involutive (u : L2))

def timeReflection (T : ℝ) : TimeLp T L2 →ₗᵢ[ℝ] TimeLp T L2 :=
  timeLiftIsometry T reflection

def timeSolenoidalReflection (T : ℝ) :
    TimeLp T solenoidalSpace →ₗᵢ[ℝ] TimeLp T solenoidalSpace :=
  timeLiftIsometry T solenoidalReflection

theorem timeReflection_ae (T : ℝ) (u : TimeLp T L2) :
    timeReflection T u =ᵐ[timeMeasure T] fun t => reflection (u t) :=
  timeLift_ae T reflection.toContinuousLinearMap u

theorem timeSolenoidalReflection_ae (T : ℝ) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalReflection T u =ᵐ[timeMeasure T] fun t => solenoidalReflection (u t) :=
  timeLift_ae T solenoidalReflection.toContinuousLinearMap u

@[simp] theorem timeReflection_involutive (T : ℝ) (u : TimeLp T L2) :
    timeReflection T (timeReflection T u) = u := by
  apply Lp.ext
  filter_upwards [timeReflection_ae T (timeReflection T u), timeReflection_ae T u] with t h₁ h₂
  exact h₁.trans ((congrArg reflection h₂).trans (reflection_involutive (u t)))

@[simp] theorem timeSolenoidalReflection_involutive (T : ℝ) (u : TimeLp T solenoidalSpace) :
    timeSolenoidalReflection T (timeSolenoidalReflection T u) = u := by
  apply Lp.ext
  filter_upwards [timeSolenoidalReflection_ae T (timeSolenoidalReflection T u),
    timeSolenoidalReflection_ae T u] with t h₁ h₂
  exact h₁.trans ((congrArg solenoidalReflection h₂).trans (solenoidalReflection_involutive (u t)))

theorem timeReflection_inner_shift (T : ℝ) (u v : TimeLp T L2) :
    ⟪timeReflection T u,v⟫_ℝ = ⟪u,timeReflection T v⟫_ℝ :=
  (congrArg (fun z : TimeLp T L2 => ⟪timeReflection T u,z⟫_ℝ)
    (timeReflection_involutive T v)).symm.trans
      ((timeReflection T).inner_map_map u (timeReflection T v))

theorem timeSolenoidalReflection_inner_shift (T : ℝ) (u v : TimeLp T solenoidalSpace) :
    ⟪timeSolenoidalReflection T u,v⟫_ℝ = ⟪u,timeSolenoidalReflection T v⟫_ℝ := by
  have h := LinearIsometry.inner_map_map (𝕜 := ℝ)
    (E := TimeLp T solenoidalSpace) (E' := TimeLp T solenoidalSpace)
    (timeSolenoidalReflection T) u (timeSolenoidalReflection T v)
  simpa only [timeSolenoidalReflection_involutive] using h

theorem timeReflection_realPrimitive (T : ℝ) (u : TimeLp T L2) (t : ℝ) :
    realPrimitive T (timeReflection T u) t = reflection (realPrimitive T u t) :=
  realPrimitive_timeLift T reflection.toContinuousLinearMap u t

theorem timeSolenoidalReflection_realPrimitive (T : ℝ) (u : TimeLp T solenoidalSpace) (t : ℝ) :
    realPrimitive T (timeSolenoidalReflection T u) t = solenoidalReflection (realPrimitive T u t) :=
  realPrimitive_timeLift T solenoidalReflection.toContinuousLinearMap u t

theorem timeReflection_initialTrace (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T L2) :
    initialTrace T hT (timeReflection T u) = reflection (initialTrace T hT u) :=
  initialTrace_timeLift T hT reflection.toContinuousLinearMap u

theorem timeReflection_primitiveTimeLp (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T L2) :
    primitiveTimeLp T hT (timeReflection T u) = timeReflection T (primitiveTimeLp T hT u) :=
  primitiveTimeLp_timeLift T hT reflection.toContinuousLinearMap u

theorem timeSolenoidalReflection_primitiveTimeLp (T : ℝ) (hT : 0 ≤ T)
    (u : TimeLp T solenoidalSpace) :
    primitiveTimeLp T hT (timeSolenoidalReflection T u) =
      timeSolenoidalReflection T (primitiveTimeLp T hT u) :=
  primitiveTimeLp_timeLift T hT solenoidalReflection.toContinuousLinearMap u

end EulerMeanTimeReflection
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Reflection covariance of the full mean variational inverse

Every identity concerns the real time derivative, terminal primitive, initial
trace, and nonlocal boundary form. Uniqueness of the actual coercive inverse
then transports reflection without an assumed symmetry of a solution.
-/

noncomputable section

namespace EulerMeanFixedReflection

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  EulerTimeLp EulerTerminalTimePrimitive EulerMeanTimeReflection EulerVolterraConvolution
  EulerMeanVariationalInverse EulerMeanFixedSpaceInverse EulerTimeH1OperatorProduct
  EulerCoerciveProjection

private local instance : NormedAddCommGroup L2 := inferInstance
private local instance : InnerProductSpace ℝ L2 := inferInstance
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

def ReflectionInvariant (A : L2 →L[ℝ] L2) : Prop :=
  ∀ u, A (reflection u) = reflection (A u)

theorem timeMultiplier_reflection (T : ℝ) (hT : 0 ≤ T)
    (F : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2)) (hF : ∀ t, ReflectionInvariant (F t))
    (u : TimeLp T L2) :
    timeMultiplier T hT F (timeReflection T u) = timeReflection T (timeMultiplier T hT F u) := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT F (timeReflection T u), timeReflection_ae T u,
    timeReflection_ae T (timeMultiplier T hT F u), timeMultiplier_ae T hT F u]
    with t h₁ h₂ h₃ h₄
  exact (h₁.trans (congrArg (F (projIcc 0 T hT t)) h₂)).trans
    ((hF (projIcc 0 T hT t) (u t)).trans ((congrArg reflection h₄).symm.trans h₃.symm))

theorem frameMultiplier_reflection (T : ℝ) (hT : 0 ≤ T)
    (F : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2)) (hF : ∀ t, ReflectionInvariant (F t))
    (u : TimeLp T solenoidalSpace) :
    timeMultiplier T hT (solenoidalFrame T F) (timeSolenoidalReflection T u) =
      timeReflection T (timeMultiplier T hT (solenoidalFrame T F) u) := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT (solenoidalFrame T F) (timeSolenoidalReflection T u),
    timeSolenoidalReflection_ae T u,
    timeReflection_ae T (timeMultiplier T hT (solenoidalFrame T F) u),
    timeMultiplier_ae T hT (solenoidalFrame T F) u] with t h₁ h₂ h₃ h₄
  have h₂' := congrArg (fun z : solenoidalSpace => (z : L2)) h₂
  change (timeSolenoidalReflection T u t : L2) = reflection (u t : L2) at h₂'
  exact (h₁.trans (congrArg (F (projIcc 0 T hT t)) h₂')).trans
    ((hF (projIcc 0 T hT t) (u t : L2)).trans ((congrArg reflection h₄).symm.trans h₃.symm))


end EulerMeanFixedReflection
end
end EulerChunkUnit


