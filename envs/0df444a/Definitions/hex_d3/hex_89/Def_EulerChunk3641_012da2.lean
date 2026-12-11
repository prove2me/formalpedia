-- Prove2me | Definitions.hex_d3.hex_89.Def_EulerChunk3641_012da2
-- name    : EulerChunk3641_012da2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:19:47.776899+00:00
-- url     : https://prove2.me/theorems/d38904bb-0c61-574c-98de-af14c8658d7c
-- title:
--   EulerChunk3641_012da2
-- statement:
--   EulerChunk3641_012da2 following gate161 restage off staged handoffs/euler/012da/chunk_012da.lean. Euler chunk 012da successor in topo order after 012cb; predecessor EulerChunk3641_012cb2 is now published (job 142f3aca PUBLISHED tid 540356f7-7470-5589-8845-34ee3fed5a59, run161 GET-once). L1 import swapped Def_EulerChunk3641_012cb -> Def_EulerChunk3641_012cb2, remaining imports and body byte-identical. Sandbox-validated under Lean v4.33.1 (lake build EXIT0 run161).
-- source:
--   Local v4.33.1 port; see handoffs/euler/012da2/chunk_012da2.lean (gate run161).

import Definitions.hex_54.hex_03.Def_EulerChunk3641_012cb2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Calculus.MeanValue

section EulerChunkUnit

/-!
# Continuous derivatives upgrade genuine time-H¹ paths to classical paths

If the actual L² derivative has a continuous representative, terminal
integration constructs a C¹ extension agreeing with the original AC path.
Thus the time derivative holds at every interior time and within the closed
interval at both endpoints.
-/

noncomputable section

namespace EulerTimeH1ContinuousDerivative

open Set MeasureTheory EulerTimeLp EulerTerminalTimePrimitive EulerTimeH1PointwiseBounds
  EulerVolterraConvolution
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrating the genuine continuous derivative after clamping time. -/
def continuousIntegral (T : ℝ) (hT : 0 ≤ T) (q : C(Icc (0 : ℝ) T, E)) (t : ℝ) : E :=
  ∫ r in T..t, extendPath T hT q r

/-- This concrete integral has the prescribed derivative everywhere. -/
theorem continuousIntegral_hasDerivAt (T : ℝ) (hT : 0 ≤ T)
    (q : C(Icc (0 : ℝ) T, E)) (t : ℝ) :
    HasDerivAt (continuousIntegral T hT q) (extendPath T hT q t) t := by
  have hq := extendPath_continuous T hT q
  exact intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable T t)
    hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt

/-- The concrete integral is C¹ as a map on the real line. -/
theorem continuousIntegral_contDiff (T : ℝ) (hT : 0 ≤ T) (q : C(Icc (0 : ℝ) T, E)) :
    ContDiff ℝ 1 (continuousIntegral T hT q) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (continuousIntegral_hasDerivAt T hT q t).differentiableAt, ?_⟩
  have heq : deriv (continuousIntegral T hT q) = extendPath T hT q :=
    funext (fun t => (continuousIntegral_hasDerivAt T hT q t).deriv)
  exact heq.symm ▸ extendPath_continuous T hT q

/-- The continuous integral is the actual terminal primitive of its L² representative. -/
theorem continuousIntegral_eq_realPrimitive (T : ℝ) (hT : 0 ≤ T)
    (q : TimeLp T E) (qC : C(Icc (0 : ℝ) T, E))
    (hq : (q : ℝ → E) =ᵐ[timeMeasure T] extendPath T hT qC)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    continuousIntegral T hT qC t = realPrimitive T q t := by
  have hac : AbsolutelyContinuousOnInterval (continuousIntegral T hT qC) 0 T :=
    (continuousIntegral_contDiff T hT qC).contDiffOn.absolutelyContinuousOnInterval
  have hd : ∀ᵐ r ∂timeMeasure T, HasDerivAt (continuousIntegral T hT qC) (q r) r := by
    filter_upwards [hq] with r hr
    exact (continuousIntegral_hasDerivAt T hT qC r).congr_deriv hr.symm
  exact eq_realPrimitive_of_ac_hasDerivAt_ae T hT q (continuousIntegral T hT qC) hac hd
    (by simp only [continuousIntegral, intervalIntegral.integral_same]) t ht

/-- A genuine H¹ path agrees with a concrete C¹ extension when its actual
L² derivative has a continuous representative. -/
theorem eq_continuousIntegral_add_terminal (T : ℝ) (hT : 0 ≤ T)
    (q : TimeLp T E) (qC : C(Icc (0 : ℝ) T, E))
    (hq : (q : ℝ → E) =ᵐ[timeMeasure T] extendPath T hT qC)
    (η : ℝ → E) (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ r ∂timeMeasure T, HasDerivAt η (q r) r)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    η t = continuousIntegral T hT qC t + η T :=
  (eq_primitive_add_terminal T hT q η hη hder t ht).trans
    (congrArg (fun z : E => z+η T) (continuousIntegral_eq_realPrimitive T hT q qC hq t ht).symm)

/-- The actual derivative is classical throughout the closed time interval,
interpreting endpoint derivatives within that interval. -/
theorem hasDerivWithinAt_of_continuous_representative (T : ℝ) (hT : 0 ≤ T)
    (q : TimeLp T E) (qC : C(Icc (0 : ℝ) T, E))
    (hq : (q : ℝ → E) =ᵐ[timeMeasure T] extendPath T hT qC)
    (η : ℝ → E) (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ r ∂timeMeasure T, HasDerivAt η (q r) r)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt η (qC t) (Icc (0 : ℝ) T) t := by
  have h : HasDerivWithinAt (fun r => continuousIntegral T hT qC r+η T)
      (extendPath T hT qC t) (Icc (0 : ℝ) T) t :=
    ((continuousIntegral_hasDerivAt T hT qC t).add_const (η T)).hasDerivWithinAt
  have h' := h.congr_of_mem
    (fun r hr => eq_continuousIntegral_add_terminal T hT q qC hq η hη hder r hr) t.property
  simpa only [extendPath, projIcc_of_mem hT t.property] using h'

/-- At every interior time the actual AC path has an ordinary two-sided derivative. -/
theorem hasDerivAt_of_continuous_representative (T : ℝ) (hT : 0 ≤ T)
    (q : TimeLp T E) (qC : C(Icc (0 : ℝ) T, E))
    (hq : (q : ℝ → E) =ᵐ[timeMeasure T] extendPath T hT qC)
    (η : ℝ → E) (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ r ∂timeMeasure T, HasDerivAt η (q r) r)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt η (qC ⟨t, ht.1.le, ht.2.le⟩) t :=
  (hasDerivWithinAt_of_continuous_representative T hT q qC hq η hη hder
    ⟨t, ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end EulerTimeH1ContinuousDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Continuous acceleration and classical time derivatives for the mean inverse

With a continuous representative of the prescribed forcing, the actual
strong equation constructs continuous coordinate acceleration and physical
time derivative. The original AC paths have these derivatives at every
interior time, and within the interval at both endpoints.
-/

noncomputable section

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerTimeLp
  EulerMeanSolenoidal EulerVolterraConvolution EulerTransverseGramInverse
  EulerTimeH1FieldProduct EulerTimeH1ContinuousDerivative EulerTimeH1Reconstruction
  EulerContinuousGramAcceleration

-- Fix the Hilbert-space instances before forming continuous operator paths.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The original coordinate velocity is continuous on the closed time interval. -/
def coordinateVelocityPath : C(Icc (0 : ℝ) T, solenoidalSpace) :=
  ⟨fun t => s.velocity t, by
    have hc : ContinuousOn s.velocity (Icc (0 : ℝ) T) := by
      simpa only [uIcc_of_le hT] using s.velocity_ac.continuousOn
    exact hc.domRestrict⟩

@[simp] theorem coordinateVelocityPath_apply (t : Icc (0 : ℝ) T) :
    s.coordinateVelocityPath t = s.velocity t := rfl

/-- This is a continuous representative of the actual L² coordinate velocity. -/
theorem coordinateVelocityPath_ae :
    (s.velocityLp : ℝ → solenoidalSpace) =ᵐ[timeMeasure T] extendPath T hT s.coordinateVelocityPath := by
  filter_upwards [s.velocity_ae, ae_restrict_mem measurableSet_Icc] with t hv ht
  change s.velocityLp t = s.velocity (projIcc 0 T hT t)
  rw [projIcc_of_mem hT ht]
  exact hv

/-- The coordinate path has the actual H¹ trace bound. -/
theorem coordinateVelocityPath_norm (hTpos : 0 < T) :
    ‖s.coordinateVelocityPath‖ ≤
      (T⁻¹*Real.sqrt T)*‖s.velocityLp‖+(2*Real.sqrt T)*‖s.acceleration‖ := by
  have heq : s.coordinateVelocityPath = reconstruction T hT (s.velocityLp, s.acceleration) := by
    apply ContinuousMap.ext
    intro t
    exact (reconstruction_eq_path T hTpos s.velocityLp s.acceleration s.velocity
      s.velocity_ac s.velocity_ae s.velocity_derivative t).symm
  exact (congrArg norm heq).trans_le (reconstruction_norm_le T hTpos s.velocityLp s.acceleration)

/-- The already proved projected equation is the ordinary solenoidal Gram equation. -/
theorem gram_equation_ae :
    ∀ᵐ t ∂timeMeasure T,
      gram (extendPath T hT (solenoidalFrame T F) t) (s.acceleration t) =
      (solenoidalFrame T F (projIcc 0 T hT t)).adjoint
        (f t-(2 : ℝ) • solenoidalFrame T F₁ (projIcc 0 T hT t) (s.velocityLp t)) := by
  filter_upwards [s.equation, s.velocity_ae] with t ht hv
  have hh := congrArg (fun v : solenoidalSpace =>
    solenoidalProjection ((F (projIcc 0 T hT t)).adjoint
      (f t-(2 : ℝ) • F₁ (projIcc 0 T hT t) (v : L2)))) hv
  exact gram_equation_of_ordinary (F (projIcc 0 T hT t)) (F₁ (projIcc 0 T hT t))
    (f t) (s.acceleration t) (s.velocityLp t) (ht.trans hh.symm)

variable (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
  (fC : C(Icc (0 : ℝ) T, L2))

/-- Continuous coordinate acceleration constructed by the actual Gram inverse. -/
def classicalAcceleration : C(Icc (0 : ℝ) T, solenoidalSpace) :=
  accelerationPath T (solenoidalFrame T F) (solenoidalFrame T F₁) c hc hLower
    s.coordinateVelocityPath fC

/-- Its norm is the source's ordinary inverse-Gram estimate for time suprema. -/
theorem classicalAcceleration_norm :
    ‖s.classicalAcceleration c hc hLower fC‖ ≤
      c⁻¹*‖F‖*(‖fC‖+2*‖F₁‖*‖s.coordinateVelocityPath‖) := by
  apply (accelerationPath_norm T (solenoidalFrame T F) (solenoidalFrame T F₁)
    c hc hLower s.coordinateVelocityPath fC).trans
  have hF := mul_le_mul_of_nonneg_left (solenoidalFrame_norm_le T F) (inv_nonneg.mpr hc.le)
  have hF₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (solenoidalFrame_norm_le T F₁) (by norm_num : (0 : ℝ) ≤ 2))
    (norm_nonneg s.coordinateVelocityPath)
  exact mul_le_mul hF (add_le_add le_rfl hF₁)
    (add_nonneg (norm_nonneg fC)
      (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg (solenoidalFrame T F₁)))
        (norm_nonneg s.coordinateVelocityPath)))
    (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg F))

/-- The L² acceleration is genuinely represented by this continuous path. -/
theorem classicalAcceleration_ae
    (hf : (f : ℝ → L2) =ᵐ[timeMeasure T] extendPath T hT fC) :
    (s.acceleration : ℝ → solenoidalSpace) =ᵐ[timeMeasure T]
      extendPath T hT (s.classicalAcceleration c hc hLower fC) :=
  accelerationPath_ae T (solenoidalFrame T F) (solenoidalFrame T F₁) c hc hLower hT
    s.velocityLp s.acceleration f s.coordinateVelocityPath fC s.coordinateVelocityPath_ae hf s.gram_equation_ae

/-- Coordinate velocity has the classical acceleration at every time within the interval. -/
theorem velocity_hasDerivWithinAt
    (hf : (f : ℝ → L2) =ᵐ[timeMeasure T] extendPath T hT fC)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt s.velocity (s.classicalAcceleration c hc hLower fC t) (Icc (0 : ℝ) T) t :=
  hasDerivWithinAt_of_continuous_representative T hT s.acceleration
    (s.classicalAcceleration c hc hLower fC) (s.classicalAcceleration_ae c hc hLower fC hf)
    s.velocity s.velocity_ac s.velocity_derivative t

/-- The physical derivative path is the actual continuous product-rule expression. -/
def classicalPhysicalDerivative : C(Icc (0 : ℝ) T, L2) :=
  ⟨fun t => F₁ t (s.coordinateVelocityPath t : L2) +
      F t (s.classicalAcceleration c hc hLower fC t : L2),
    (F₁.continuous.clm_apply (solenoidalSpace.subtypeL.continuous.comp s.coordinateVelocityPath.continuous)).add
      (F.continuous.clm_apply (solenoidalSpace.subtypeL.continuous.comp
        (s.classicalAcceleration c hc hLower fC).continuous))⟩

/-- This continuous path is the already constructed physical derivative B_t. -/
theorem classicalPhysicalDerivative_ae
    (hf : (f : ℝ → L2) =ᵐ[timeMeasure T] extendPath T hT fC) :
    (s.velocityDerivative : ℝ → L2) =ᵐ[timeMeasure T]
      extendPath T hT (s.classicalPhysicalDerivative c hc hLower fC) := by
  filter_upwards [fieldProductDerivative_ae T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
      s.velocityLp s.acceleration, s.coordinateVelocityPath_ae,
    s.classicalAcceleration_ae c hc hLower fC hf] with t ht hv ha
  exact ht.trans (congrArg₂ (fun v a : solenoidalSpace =>
    F₁ (projIcc 0 T hT t) (v : L2)+F (projIcc 0 T hT t) (a : L2)) hv ha)

/-- The original physical mean velocity now has a classical time derivative
at every time, including the endpoint derivatives within the interval. -/
theorem physical_hasDerivWithinAt
    (hf : (f : ℝ → L2) =ᵐ[timeMeasure T] extendPath T hT fC)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt s.physicalPath (s.classicalPhysicalDerivative c hc hLower fC t)
      (Icc (0 : ℝ) T) t := by
  have hp := s.physical_h1 hF
  exact hasDerivWithinAt_of_continuous_representative T hT s.velocityDerivative
    (s.classicalPhysicalDerivative c hc hLower fC) (s.classicalPhysicalDerivative_ae c hc hLower fC hf)
    s.physicalPath hp.1 hp.2.2 t

/-- The physical time-derivative supremum pays only the two coefficient factors. -/
theorem classicalPhysicalDerivative_norm :
    ‖s.classicalPhysicalDerivative c hc hLower fC‖ ≤
      ‖F₁‖*‖s.coordinateVelocityPath‖+‖F‖*‖s.classicalAcceleration c hc hLower fC‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  apply (norm_add_le _ _).trans
  exact add_le_add
    (((F₁ t).le_opNorm _).trans (mul_le_mul (F₁.norm_coe_le_norm t)
      (s.coordinateVelocityPath.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg F₁)))
    (((F t).le_opNorm _).trans (mul_le_mul (F.norm_coe_le_norm t)
      ((s.classicalAcceleration c hc hLower fC).norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg F)))

end EulerMeanVariationalInverse.StrongMeanEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# All-order estimates for the genuine strong mean fields

The actual coordinate velocity estimate supplied by the weak inverse gives
the next-shift acceleration estimate and the physical B, B_t estimates.
The constants are fixed polynomials in the coefficient amplitudes and the
proved inverse bound; none depends on the derivative order.
-/

noncomputable section

namespace EulerMeanStrongGevrey

open EulerGevrey

/-- Enlarging the integer shift preserves a factorial bound when the radius is at least one. -/
theorem majorant_shift_mono (R : ℝ) (hR : 1 ≤ R) (d n : ℕ) :
    majorant R d n ≤ majorant R (d+1) n := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h : majorant R d n ≤ R*majorant R d n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (majorant_nonneg R hR0 d n)
  exact h.trans (majorant_shift_le R hR0 d n)

end EulerMeanStrongGevrey

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanTimeContinuousTranslation
  EulerMeanGramTranslation EulerMeanAccelerationGevrey EulerMeanStrongGevrey
  EulerTimeLp EulerVolterraConvolution EulerTimeLpGramGevrey EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The genuine acceleration is spatially smooth once the solved coordinate
velocity and prescribed coefficients and forcing are. -/
theorem acceleration_orbit_contDiff
    (c : ℝ) (hc : 0 < c)
    (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.velocityLp))
    (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.acceleration) := by
  have heq := congrArg (fun v : TimeLp T solenoidalSpace =>
    fun a : Space => timeSolenoidalTranslation T a v) (s.acceleration_eq_meanAcceleration c hc hLower)
  exact Eq.mpr (congrArg (fun g : Space → TimeLp T solenoidalSpace => ContDiff ℝ ∞ g) heq)
    (meanAcceleration_translation_contDiff T hT F F₁ c hc hLower s.velocityLp f hF hF₁ hv hf)

variable (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
  (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
  (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
  (hv : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.velocityLp))
  (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f))
  (Rc R CF CF₁ Cf : ℝ) (hRc : 0 ≤ Rc) (hR : 1 ≤ R) (hRcR : Rc ≤ R)
  (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf)
  (hstrong : 2*gramCost c CF (3*CF*(Cf+6*CF₁))*(Rc+1) ≤ R)
  (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
  (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
  (d : ℕ)
  (hfb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b f) a‖ ≤ Cf*majorant R d n)
  (hvb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b s.velocityLp) a‖ ≤ majorant R (d+1) n)

include hc hLower hF hF₁ hv hf hRc hR hRcR hCF hCF₁ hCf hstrong hFb hF₁b hfb hvb in
/-- The actual strong fields have the source's successive factorial shifts. -/
theorem spatial_gevrey_bounds :
    (∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b s.acceleration) a‖ ≤
      majorant R (d+2) n) ∧
    (∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b s.velocityField) a‖ ≤
      (3*CF)*majorant R (d+1) n) ∧
    (∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b s.velocityDerivative) a‖ ≤
      (3*(CF₁+CF))*majorant R (d+2) n) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hfb' (n a) : ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b f) a‖ ≤
      Cf*majorant R (d+1) n :=
    (hfb n a).trans (mul_le_mul_of_nonneg_left (majorant_shift_mono R hR d n) hCf)
  have hva (n a) := meanAcceleration_translation_gevrey T hT F F₁ c hc hLower s.velocityLp f
    hF hF₁ hv hf Rc R CF CF₁ Cf 1 hRc hR0 hRcR hCF hCF₁ hCf zero_le_one
    (by simpa only [mul_one] using hstrong) hFb hF₁b (d+1) hfb'
    (by simpa only [one_mul] using hvb) n a
  have heq := congrArg (fun v : TimeLp T solenoidalSpace =>
    fun a : Space => timeSolenoidalTranslation T a v) (s.acceleration_eq_meanAcceleration c hc hLower)
  have hab (n a) : ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b s.acceleration) a‖ ≤
      majorant R (d+2) n := by
    have h := (congrArg (fun g : Space → TimeLp T solenoidalSpace => ‖iteratedFDeriv ℝ n g a‖) heq).trans_le (hva n a)
    simpa only [Nat.add_assoc] using h
  have hFR (n a) : ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant R 0 n :=
    (hFb n a).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc R hRc hRcR 0 n) hCF)
  have hF₁R (n a) : ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant R 0 n :=
    (hF₁b n a).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc R hRc hRcR 0 n) hCF₁)
  have hBb (n a) : ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b s.velocityField) a‖ ≤
      (3*CF)*majorant R (d+1) n := by
    simpa only [mul_one] using s.velocityField_translation_gevrey hF hv R CF 1 hR0 hCF zero_le_one
      (d+1) hFR (by simpa only [one_mul] using hvb) n a
  have hvb' (n a) : ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b s.velocityLp) a‖ ≤
      1*majorant R (d+2) n := by
    simpa only [one_mul, Nat.add_assoc] using (hvb n a).trans (majorant_shift_mono R hR (d+1) n)
  have ha := s.acceleration_orbit_contDiff c hc hLower hF hF₁ hv hf
  refine ⟨hab, hBb, ?_⟩
  intro n a
  simpa only [mul_one] using s.velocityDerivative_translation_gevrey hF hF₁ hv ha
    R CF CF₁ 1 1 hR0 hCF hCF₁ zero_le_one zero_le_one (d+2) hFR hF₁R hvb'
    (by simpa only [one_mul] using hab) n a

include hc hLower hF hF₁ hv hf hRc hR hRcR hCF hCF₁ hCf hstrong hFb hF₁b hfb hvb in
/-- The actual continuous-time velocity has the same fixed factorial radius. -/
theorem continuousVelocity_spatial_gevrey (hTpos : 0 < T) (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => pathTranslation T b s.continuousVelocity) a‖ ≤
      ((T⁻¹*Real.sqrt T)*(3*CF)+(2*Real.sqrt T)*(3*(CF₁+CF)))*majorant R (d+2) n := by
  have hb := s.spatial_gevrey_bounds c hc hLower hF hF₁ hv hf Rc R CF CF₁ Cf hRc hR hRcR
    hCF hCF₁ hCf hstrong hFb hF₁b d hfb hvb
  have hBb (k b) : ‖iteratedFDeriv ℝ k (fun x : Space => timeTranslation T x s.velocityField) b‖ ≤
      (3*CF)*majorant R (d+2) k := by
    have h := (hb.2.1 k b).trans (mul_le_mul_of_nonneg_left (majorant_shift_mono R hR (d+1) k) (by positivity))
    simpa only [Nat.add_assoc] using h
  have ha := s.acceleration_orbit_contDiff c hc hLower hF hF₁ hv hf
  exact s.continuousVelocity_translation_gevrey hTpos (s.velocityField_translation_contDiff hF hv)
    (s.velocityDerivative_translation_contDiff hF hF₁ hv ha)
    R (3*CF) (3*(CF₁+CF)) (zero_le_one.trans hR) (by positivity) (by positivity) (d+2)
    hBb hb.2.2 n a

end EulerMeanVariationalInverse.StrongMeanEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual continuous coordinate-velocity spatial orbits

The coordinate velocity is reconstructed from its genuine L² value and
acceleration. Consequently its uniform-time spatial derivatives have the
same fixed H¹ trace bound as the physical velocity.
-/

noncomputable section

namespace EulerMeanCoordinatePath

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerMeanTimeTranslation
  EulerTimeLp EulerTimeH1Reconstruction EulerGevrey
open scoped ContDiff

/-- Spatial translation of continuous solenoidal coordinate paths. -/
def coordinatePathTranslation (T : ℝ) (a : Space) :
    C(Icc (0 : ℝ) T,solenoidalSpace) →L[ℝ] C(Icc (0 : ℝ) T,solenoidalSpace) :=
  (solenoidalTranslation a).toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)

@[simp] theorem coordinatePathTranslation_apply (T : ℝ) (a : Space)
    (p : C(Icc (0 : ℝ) T,solenoidalSpace)) (t : Icc (0 : ℝ) T) :
    coordinatePathTranslation T a p t = solenoidalTranslation a (p t) := rfl

theorem reconstruction_translation (T : ℝ) (hT : 0 ≤ T) (a : Space)
    (p q : TimeLp T solenoidalSpace) :
    coordinatePathTranslation T a (reconstruction T hT (p,q)) =
      reconstruction T hT (timeSolenoidalTranslation T a p, timeSolenoidalTranslation T a q) := by
  apply ContinuousMap.ext
  intro t
  exact (reconstruction_timeLift T hT (solenoidalTranslation a).toContinuousLinearMap p q t).symm

end EulerMeanCoordinatePath

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerMeanTimeTranslation
  EulerMeanCoordinatePath EulerTimeLp EulerTimeH1Reconstruction EulerGevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

theorem coordinateVelocityPath_eq_reconstruction (hTpos : 0 < T) :
    s.coordinateVelocityPath = reconstruction T hT (s.velocityLp,s.acceleration) := by
  apply ContinuousMap.ext
  intro t
  exact (reconstruction_eq_path T hTpos s.velocityLp s.acceleration s.velocity
    s.velocity_ac s.velocity_ae s.velocity_derivative t).symm

theorem coordinateVelocityPath_orbit_eq (hTpos : 0 < T) :
    (fun a : Space => coordinatePathTranslation T a s.coordinateVelocityPath) =
      fun a : Space => reconstruction T hT
        (timeSolenoidalTranslation T a s.velocityLp, timeSolenoidalTranslation T a s.acceleration) := by
  funext a
  exact (congrArg (coordinatePathTranslation T a) (s.coordinateVelocityPath_eq_reconstruction hTpos)).trans
    (reconstruction_translation T hT a s.velocityLp s.acceleration)

/-- Uniform-time coordinate orbit regularity comes from the actual H¹ data. -/
theorem coordinateVelocityPath_translation_contDiff (hTpos : 0 < T) {n : ℕ∞ω}
    (hv : ContDiff ℝ n (fun a : Space => timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ n (fun a : Space => timeSolenoidalTranslation T a s.acceleration)) :
    ContDiff ℝ n (fun a : Space => coordinatePathTranslation T a s.coordinateVelocityPath) :=
  Eq.mpr (congrArg (fun g : Space → C(Icc (0 : ℝ) T,solenoidalSpace) => ContDiff ℝ n g)
    (s.coordinateVelocityPath_orbit_eq hTpos))
    (reconstruction_contDiff T hT (fun a : Space => timeSolenoidalTranslation T a s.velocityLp)
      (fun a : Space => timeSolenoidalTranslation T a s.acceleration) hv ha)

/-- Every spatial coordinate-velocity derivative has the same uniform-time trace cost. -/
theorem coordinateVelocityPath_translation_gevrey (hTpos : 0 < T)
    (hv : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.acceleration))
    (R Cv Ca : ℝ) (hR : 0 ≤ R) (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) (d : ℕ)
    (hvb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b s.velocityLp) a‖ ≤ Cv*majorant R d n)
    (hab : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b s.acceleration) a‖ ≤ Ca*majorant R d n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => coordinatePathTranslation T b s.coordinateVelocityPath) a‖ ≤
      ((T⁻¹*Real.sqrt T)*Cv+(2*Real.sqrt T)*Ca)*majorant R d n :=
  (congrArg (fun g : Space → C(Icc (0 : ℝ) T,solenoidalSpace) => ‖iteratedFDeriv ℝ n g a‖)
    (s.coordinateVelocityPath_orbit_eq hTpos)).trans_le
      (reconstruction_gevrey T hTpos (fun b : Space => timeSolenoidalTranslation T b s.velocityLp)
        (fun b : Space => timeSolenoidalTranslation T b s.acceleration)
        hv ha R Cv Ca hR hCv hCa d hvb hab n a)

end EulerMeanVariationalInverse.StrongMeanEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual continuous-time acceleration forcing

The expression `Q*(f-2 Q₁v)` is a genuine continuous path. Its smoothness and
factorial bound are proved in the uniform time norm and are shared by the
mean and transverse strong equations.
-/

noncomputable section


namespace EulerContinuousAccelerationForcing

open ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousPathCalculus
  EulerContinuousPathComposition EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

variable {K P U E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The literal continuous forcing in the projected acceleration equation. -/
def forcing (Q Q₁ : P → C(K,U →L[ℝ] E)) (f : P → C(K,E)) (v : P → C(K,U)) (x : P) : C(K,U) :=
  multiplier (adjointMap (Q x)) (f x - (2 : ℝ) • multiplier (Q₁ x) (v x))

/-- Actual uniform-time regularity of the acceleration forcing. -/
theorem forcing_contDiff (Q Q₁ : P → C(K,U →L[ℝ] E)) (f : P → C(K,E)) (v : P → C(K,U))
    {n : ℕ∞ω} (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hf : ContDiff ℝ n f) (hv : ContDiff ℝ n v) : ContDiff ℝ n (forcing Q Q₁ f v) :=
  contDiff_apply (fun x => adjointMap (Q x)) _ (contDiff_adjoint Q hQ)
    (hf.sub ((contDiff_apply Q₁ v hQ₁ hv).const_smul (2 : ℝ)))

/-- One fixed amplitude controls the genuine derivatives at every order. -/
theorem forcing_bound (Q Q₁ : P → C(K,U →L[ℝ] E)) (f : P → C(K,E)) (v : P → C(K,U))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (R C₀ C₁ F V : ℝ) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hF : 0 ≤ F) (hV : 0 ≤ V) (d : ℕ)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant R 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant R 0 n)
    (hbf : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ F*majorant R d n)
    (hbv : ∀ n x, ‖iteratedFDeriv ℝ n v x‖ ≤ V*majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (forcing Q Q₁ f v) x‖ ≤ (3*C₀*(F+6*C₁*V))*majorant R d n := by
  let w := fun y => multiplier (Q₁ y) (v y)
  have hw : ContDiff ℝ ∞ w := contDiff_apply Q₁ v hQ₁ hv
  have hbw (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j w y‖ ≤ (3*C₁*V)*majorant R d j := by
    simpa only [Nat.zero_add] using apply_bound Q₁ v hQ₁ hv R C₁ V hR hC₁ hV 0 d hbQ₁ hbv j y
  have hb2w (j : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ j (fun z => (2 : ℝ) • w z) y‖ ≤ (6*C₁*V)*majorant R d j := by
    rw [iteratedFDeriv_const_smul_apply' (hw.contDiffAt.of_le ENat.LEInfty.out), norm_smul]
    norm_num only [Real.norm_ofNat]
    nlinarith [hbw j y]
  let r := fun y => f y - (2 : ℝ) • w y
  have hr : ContDiff ℝ ∞ r := hf.sub (hw.const_smul (2 : ℝ))
  have hbr := sub_bound f (fun y => (2 : ℝ) • w y) hf (hw.const_smul (2 : ℝ))
    R F (6*C₁*V) d hbf hb2w
  have h := apply_bound (fun y => adjointMap (Q y)) r (contDiff_adjoint Q hQ) hr
    R C₀ (F+6*C₁*V) hR hC₀ (by positivity) 0 d
    (EulerContinuousPathComposition.adjoint_bound Q hQ R C₀ hR hC₀ 0 hbQ) hbr n x
  simp only [Nat.zero_add] at h
  convert h using 1
  rfl

end EulerContinuousAccelerationForcing
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Uniform-time regularity of actual acceleration

The continuous acceleration is the already constructed Gram inverse applied
to its literal forcing. Smoothness and factorial estimates therefore apply
to the actual continuous path, including its endpoint values.
-/

noncomputable section

namespace EulerContinuousAccelerationGevrey

open Set ContinuousLinearMap EulerContinuousGramAcceleration
  EulerContinuousGramPath EulerContinuousGramGevrey EulerContinuousAccelerationForcing
  EulerOperatorGevreyCalculus EulerTimeLpGramGevrey EulerGevrey
open scoped ContDiff

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (Q Q₁ : P → C(Icc (0 : ℝ) T,U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
  (v : P → C(Icc (0 : ℝ) T,U)) (f : P → C(Icc (0 : ℝ) T,E))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The continuous acceleration is the genuine continuous Gram solve. -/
theorem acceleration_eq_solve :
    (fun x => accelerationPath T (Q x) (Q₁ x) c hc (hLower x) (v x) (f x)) =
      fun x => solve T (Q x) c hc (hLower x) (forcing Q Q₁ f v x) := by
  funext x
  apply ContinuousMap.ext
  intro t
  rfl

/-- Actual uniform-time acceleration depends smoothly on the actual coefficients and data. -/
theorem acceleration_contDiff {n : ℕ∞ω}
    (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hv : ContDiff ℝ n v) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => accelerationPath T (Q x) (Q₁ x) c hc (hLower x) (v x) (f x)) :=
  Eq.mpr (congrArg (fun g : P → C(Icc (0 : ℝ) T,U) => ContDiff ℝ n g)
    (acceleration_eq_solve T Q Q₁ c hc hLower v f))
    (solve_contDiff T c hc Q hLower (forcing Q Q₁ f v) hQ
      (forcing_contDiff Q Q₁ f v hQ hQ₁ hf hv))

/-- The actual continuous acceleration has one factorial shift relative to
its velocity and forcing data, with a polynomial radius condition. -/
theorem acceleration_gevrey
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f)
    (Rc R C₀ C₁ Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hR : 0 ≤ R) (hRcR : Rc ≤ R)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hstrong : 2*gramCost c C₀ (3*C₀*(Cf+6*C₁*Cv))*(Rc+1) ≤ R)
    (hQb : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant Rc 0 n)
    (hQ₁b : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant Rc 0 n)
    (d : ℕ)
    (hfb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ Cf*majorant R d n)
    (hvb : ∀ n x, ‖iteratedFDeriv ℝ n v x‖ ≤ Cv*majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n
      (fun y => accelerationPath T (Q y) (Q₁ y) c hc (hLower y) (v y) (f y)) x‖ ≤
      majorant R (d+1) n := by
  have hbQR (k y) : ‖iteratedFDeriv ℝ k Q y‖ ≤ C₀*majorant R 0 k :=
    (hQb k y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc R hRc hRcR 0 k) hC₀)
  have hbQ₁R (k y) : ‖iteratedFDeriv ℝ k Q₁ y‖ ≤ C₁*majorant R 0 k :=
    (hQ₁b k y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc R hRc hRcR 0 k) hC₁)
  let g := forcing Q Q₁ f v
  have hg : ContDiff ℝ ∞ g := forcing_contDiff Q Q₁ f v hQ hQ₁ hf hv
  have hgb : ∀ k y, ‖iteratedFDeriv ℝ k g y‖ ≤ (3*C₀*(Cf+6*C₁*Cv))*majorant R d k :=
    forcing_bound Q Q₁ f v hQ hQ₁ hf hv R C₀ C₁ Cf Cv hR hC₀ hC₁ hCf hCv d
      hbQR hbQ₁R hfb hvb
  have hs := EulerContinuousGramGevrey.solution_gevrey T Q c hc hLower hQ
    Rc C₀ hRc hC₀ hQb g hg (3*C₀*(Cf+6*C₁*Cv)) R (by positivity) hstrong d hgb n x
  exact (congrArg (fun g : P → C(Icc (0 : ℝ) T,U) => ‖iteratedFDeriv ℝ n g x‖)
    (acceleration_eq_solve T Q Q₁ c hc hLower v f)).trans_le hs

end EulerContinuousAccelerationGevrey
end
end EulerChunkUnit


