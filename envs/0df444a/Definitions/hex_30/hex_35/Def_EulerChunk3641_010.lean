-- Prove2me | Definitions.hex_30.hex_35.Def_EulerChunk3641_010
-- name    : EulerChunk3641_010
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T13:00:18.467508+00:00
-- url     : https://prove2.me/theorems/3035206b-c7a9-588d-af54-48a23af87e01
-- title:
--   Euler blowup chunk 010 (#3641)
-- statement:
--   Chunk 010 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
import Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
import Definitions.hex_76.hex_03.Def_EulerChunk3641_008g
import Definitions.hex_c3.hex_f4.Def_EulerChunk3641_009
import Definitions.hex_b3.hex_ba.Def_EulerChunk3641_009c
import Definitions.hex_19.hex_bc.Def_EulerChunk3641_009d2
import Definitions.hex_2a.hex_af.Def_EulerChunk3641_009dx
import Definitions.hex_a6.hex_d1.Def_EulerChunk3641_009e
import Definitions.hex_13.hex_dc.Def_EulerChunk3641_009f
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

/-!
# The actual forward transverse initial value problem

The matrix coefficient in source equation (12) is formed using the genuinely
constructed Gram inverse. Given the homogeneous evolution assumed in (H3),
Duhamel's integral constructs the forced coordinate and physical velocity.
The coordinate equation, tangency, initial trace and physical pressure balance
are proved at every time, including within-interval endpoint derivatives.
-/

noncomputable section


namespace EulerTransverseForwardInverse

open Set InnerProductSpace ContinuousLinearMap EulerVolterraConvolution
  EulerTransverseGramInverse EulerTransverseGramPath EulerTransverseNormalResidual
  EulerContinuousTimeIntegral EulerLinearDuhamel

variable {V E : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T,V →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2)

/-- The actual ordinary coefficient `-2 K⁻¹ Q* Q₁` in equation (12). -/
def generator : C(Icc (0 : ℝ) T,V →L[ℝ] V) :=
  ⟨fun t => (-2 : ℝ) • (gramInversePath T Q c hc hQ t).comp ((Q t).adjoint.comp (Q₁ t)),
    ((gramInversePath T Q c hc hQ).continuous.clm_comp
      ((adjointPath T Q).continuous.clm_comp Q₁.continuous)).const_smul (-2 : ℝ)⟩

/-- The actual projected forcing `K⁻¹ Q* f`, as a bounded continuous-path map. -/
def forcingOperator : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,V) :=
  multiplier (frameLeftInversePath T Q c hc hQ)

variable (U : Evolution T hT (generator T Q Q₁ c hc hQ))

/-- The forward coordinate is the actual forced Duhamel path. -/
def coordinates (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) : C(Icc (0 : ℝ) T,V) :=
  U.solution (forcingOperator T Q c hc hQ f) a₀

/-- Its derivative is the literal ordinary right hand side. -/
def coordinateDerivative (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) : C(Icc (0 : ℝ) T,V) :=
  multiplier (generator T Q Q₁ c hc hQ) (coordinates T hT Q Q₁ c hc hQ U f a₀) +
    forcingOperator T Q c hc hQ f

/-- The physical velocity `A=Qa` is an actual continuous path. -/
def velocity (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) : C(Icc (0 : ℝ) T,E) :=
  multiplier Q (coordinates T hT Q Q₁ c hc hQ U f a₀)

/-- The physical time derivative, with the literal product-rule expression. -/
def velocityDerivative (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) : C(Icc (0 : ℝ) T,E) :=
  multiplier Q₁ (coordinates T hT Q Q₁ c hc hQ U f a₀) +
    multiplier Q (coordinateDerivative T hT Q Q₁ c hc hQ U f a₀)

/-- The constructed coordinate attains the prescribed initial datum. -/
@[simp] theorem coordinates_initial (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) :
    coordinates T hT Q Q₁ c hc hQ U f a₀ ⟨0,le_rfl,hT⟩ = a₀ :=
  U.solution_initial _ _

/-- The actual initial physical velocity is `Q(0)a₀`. -/
@[simp] theorem velocity_initial (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) :
    velocity T hT Q Q₁ c hc hQ U f a₀ ⟨0,le_rfl,hT⟩ = Q ⟨0,le_rfl,hT⟩ a₀ := by
  change Q ⟨0,le_rfl,hT⟩ (coordinates T hT Q Q₁ c hc hQ U f a₀ ⟨0,le_rfl,hT⟩) = _
  rw [coordinates_initial]

/-- Every-time coordinate differentiability follows from the actual integral,
not from an assumed derivative representative. -/
theorem coordinates_hasDerivWithinAt (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (coordinates T hT Q Q₁ c hc hQ U f a₀))
      (coordinateDerivative T hT Q Q₁ c hc hQ U f a₀ t) (Icc (0 : ℝ) T) t := by
  have hd := U.solution_derivative (forcingOperator T Q c hc hQ f) a₀ t
  apply hd.congr_of_mem _ t.property
  intro s hs
  simp only [extendPath, projIcc_of_mem hT hs]
  rfl

/-- The constructed derivative satisfies the literal projected equation (12). -/
theorem coordinate_equation (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) (t : Icc (0 : ℝ) T) :
    gram (Q t) (coordinateDerivative T hT Q Q₁ c hc hQ U f a₀ t) =
      (Q t).adjoint (f t - (2 : ℝ) • Q₁ t (coordinates T hT Q Q₁ c hc hQ U f a₀ t)) := by
  change gram (Q t) ((-2 : ℝ) • gramInverse (Q t) c hc (hQ t)
      ((Q t).adjoint (Q₁ t (coordinates T hT Q Q₁ c hc hQ U f a₀ t))) +
      gramInverse (Q t) c hc (hQ t) ((Q t).adjoint (f t))) = _
  rw [map_add, map_smul, gram_inverse_apply, gram_inverse_apply, map_sub, map_smul]
  module

/-- Physical velocity is tangent at every time because it lies in the frame range. -/
theorem velocity_tangent (m : Icc (0 : ℝ) T → E)
    (hTangent : ∀ t v, ⟪m t,Q t v⟫_ℝ = 0)
    (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) (t : Icc (0 : ℝ) T) :
    ⟪m t,velocity T hT Q Q₁ c hc hQ U f a₀ t⟫_ℝ = 0 :=
  hTangent t _

/-- The physical product-rule expression is its actual every-time derivative. -/
theorem velocity_hasDerivWithinAt
    (hQd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (velocity T hT Q Q₁ c hc hQ U f a₀))
      (velocityDerivative T hT Q Q₁ c hc hQ U f a₀ t) (Icc (0 : ℝ) T) t := by
  have hd := (hQd t).clm_apply (coordinates_hasDerivWithinAt T hT Q Q₁ c hc hQ U f a₀ t)
  convert hd using 1
  · rfl
  · simp only [extendPath, projIcc_of_mem hT t.property]
    rfl

/-- The literal normal pressure coefficient in source equation (11). -/
def pressureCoefficient (M : Icc (0 : ℝ) T → E →L[ℝ] E) (m : Icc (0 : ℝ) T → E)
    (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) (t : Icc (0 : ℝ) T) : ℝ :=
  (⟪m t,f t⟫_ℝ - 2*⟪m t,M t (velocity T hT Q Q₁ c hc hQ U f a₀ t)⟫_ℝ) / ‖m t‖^2

/-- The actual forward velocity and explicit normal pressure residual satisfy
source equation (11) at every time. -/
theorem velocity_balance (M : Icc (0 : ℝ) T → E →L[ℝ] E) (m : Icc (0 : ℝ) T → E)
    (hm : ∀ t, m t ≠ 0) (hTangent : ∀ t v, ⟪m t,Q t v⟫_ℝ = 0)
    (hRange : ∀ t η, ⟪m t,η⟫_ℝ = 0 → ∃ v, Q t v = η)
    (hflow : ∀ t, Q₁ t = (M t).comp (Q t))
    (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) (t : Icc (0 : ℝ) T) :
    velocityDerivative T hT Q Q₁ c hc hQ U f a₀ t +
      M t (velocity T hT Q Q₁ c hc hQ U f a₀ t) +
      pressureCoefficient T hT Q Q₁ c hc hQ U M m f a₀ t • m t = f t :=
  physical_velocity_balance (Q t) (Q₁ t) (M t) (m t) (hm t) (hTangent t) (hRange t)
    (hflow t) _ _ (f t) (coordinate_equation T hT Q Q₁ c hc hQ U f a₀ t)

/-- The full coordinate solution depends bounded-linearly on initial datum and forcing. -/
def coordinatesOperator : (V × C(Icc (0 : ℝ) T,E)) →L[ℝ] C(Icc (0 : ℝ) T,V) :=
  U.initialOperator.comp (ContinuousLinearMap.fst ℝ V C(Icc (0 : ℝ) T,E)) +
    U.forcingOperator.comp ((forcingOperator T Q c hc hQ).comp
      (ContinuousLinearMap.snd ℝ V C(Icc (0 : ℝ) T,E)))

/-- The bounded linear data map is exactly the constructed coordinate path. -/
theorem coordinatesOperator_apply (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) :
    coordinatesOperator T hT Q Q₁ c hc hQ U (a₀,f) = coordinates T hT Q Q₁ c hc hQ U f a₀ :=
  (U.solution_eq_operators _ _).symm

/-- The physical forward inverse is an actual bounded linear map in its data. -/
def velocityOperator : (V × C(Icc (0 : ℝ) T,E)) →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  (multiplier Q).comp (coordinatesOperator T hT Q Q₁ c hc hQ U)

/-- Zero data give the zero path; this is the pointwise support-preservation mechanism. -/
theorem velocity_zero : velocity T hT Q Q₁ c hc hQ U 0 0 = 0 := by
  have hz := (coordinatesOperator T hT Q Q₁ c hc hQ U).map_zero
  rw [show (0 : V × C(Icc (0 : ℝ) T,E)) = (0,0) from rfl, coordinatesOperator_apply] at hz
  change multiplier Q (coordinates T hT Q Q₁ c hc hQ U 0 0) = 0
  rw [hz, map_zero]

end EulerTransverseForwardInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine parameter regularity of the forced initial value problem

The homogeneous evolutions need not have assumed parameter derivatives. The
constructed solution is the actual inverse of a smooth Volterra operator on a
fixed continuous-path Banach space. Operator inversion therefore proves its
parameter smoothness from coefficient and data smoothness alone.
-/

noncomputable section


namespace EulerLinearDuhamel

open Set ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousPathCalculus
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}

namespace Evolution

variable (U : Evolution T hT B)

/-- The constructed Volterra inverse is the canonical continuous-linear-map inverse. -/
theorem volterraInverse_eq_mapInverse : U.volterraInverse = (volterraOperator T hT B).inverse := by
  calc
    U.volterraInverse = (U.volterraEquiv.symm :
      C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)) := rfl
    _ = (U.volterraEquiv : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)).inverse :=
      (ContinuousLinearMap.inverse_equiv U.volterraEquiv).symm
    _ = _ := rfl

/-- The actual forced solution is obtained by this genuine Volterra inverse. -/
theorem solution_eq_volterraInverse (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    U.solution f a₀ = U.volterraInverse
      ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) a₀ + integral T hT f) := by
  have he : volterraOperator T hT B (U.solution f a₀) =
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) a₀ + integral T hT f := by
    change U.solution f a₀ - integral T hT (multiplier B (U.solution f a₀)) = _
    calc
      _ = ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) a₀ +
          integral T hT (multiplier B (U.solution f a₀) + f)) -
          integral T hT (multiplier B (U.solution f a₀)) :=
        congrArg (fun v => v - integral T hT (multiplier B (U.solution f a₀)))
          (U.solution_integral f a₀)
      _ = _ := by rw [map_add]; abel
  calc
    U.solution f a₀ = U.volterraInverse (volterraOperator T hT B (U.solution f a₀)) :=
      (U.volterra_inverse_operator _).symm
    _ = _ := congrArg U.volterraInverse he

end Evolution

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (T : ℝ) (hT : 0 ≤ T) (B : P → C(Icc (0 : ℝ) T,E →L[ℝ] E))

/-- Smooth coefficients give a genuinely smooth Volterra operator family. -/
theorem volterraOperator_contDiff {n : ℕ∞ω} (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (fun x => volterraOperator T hT (B x)) := by
  exact contDiff_const.sub (contDiff_const.clm_comp (contDiff_multiplier B hB))

/-- Parameter smoothness of the actual inverse requires no parameter regularity
assumption on the chosen homogeneous fundamental evolutions. -/
theorem volterraInverse_contDiff (U : ∀ x, Evolution T hT (B x)) {n : ℕ∞ω}
    (hB : ContDiff ℝ n B) : ContDiff ℝ n (fun x => (U x).volterraInverse) := by
  have he : (fun x => (U x).volterraInverse) = fun x => (volterraOperator T hT (B x)).inverse := by
    funext x
    exact (U x).volterraInverse_eq_mapInverse
  rw [he, contDiff_iff_contDiffAt]
  intro x
  have hi : ContDiffAt ℝ n ContinuousLinearMap.inverse (volterraOperator T hT (B x)) := by
    change ContDiffAt ℝ n ContinuousLinearMap.inverse
      ((U x).volterraEquiv : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E))
    exact contDiffAt_map_inverse (U x).volterraEquiv
  exact hi.comp x (volterraOperator_contDiff T hT B hB).contDiffAt

/-- The integral construction is genuinely smooth in parameters whenever the
coefficient, initial data and forcing are smooth in their actual Banach norms. -/
theorem solution_contDiff (U : ∀ x, Evolution T hT (B x))
    (f : P → C(Icc (0 : ℝ) T,E)) (a₀ : P → E) {n : ℕ∞ω}
    (hB : ContDiff ℝ n B) (hf : ContDiff ℝ n f) (ha₀ : ContDiff ℝ n a₀) :
    ContDiff ℝ n (fun x => (U x).solution (f x) (a₀ x)) := by
  have he : (fun x => (U x).solution (f x) (a₀ x)) = fun x => (U x).volterraInverse
      ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) (a₀ x) + integral T hT (f x)) := by
    funext x
    exact (U x).solution_eq_volterraInverse (f x) (a₀ x)
  rw [he]
  exact (volterraInverse_contDiff T hT B U hB).clm_apply
    (((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)).contDiff.comp ha₀).add
      ((integral T hT).contDiff.comp hf))

end EulerLinearDuhamel
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Quantitative bounds for the actual transverse coordinate inverse

These bounds use the lower frame constant and coefficient norms. In particular
no exponential dependence on the undifferentiated coefficient norm is introduced.
-/

noncomputable section

namespace EulerTransverseStrongEstimates

open Set InnerProductSpace ContinuousLinearMap MeasureTheory
  EulerTimeLp EulerTerminalTimePrimitive EulerVolterraConvolution
  EulerTimeH1OperatorProduct EulerTransverseVariationalInverse
  EulerTransverseGramInverse EulerTransverseGramPath
  EulerTransverseCoordinateRegularity EulerTransverseStrongEquation
  EulerTransverseMomentumRegularity

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c)
  (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)

/-- The genuine inverse coefficient has the uniform coercive inverse bound. -/
theorem gramInversePath_norm : ‖gramInversePath T Q c hc hQ‖ ≤ c⁻¹ := by
  apply (ContinuousMap.norm_le _ (inv_nonneg.mpr hc.le)).2
  intro t
  exact gramInverse_norm (Q t) c hc (hQ t)

/-- The Gram derivative is controlled by the actual frame and frame derivative norms. -/
theorem gramDerivativePath_norm :
    ‖gramDerivativePath T Q Q₁‖ ≤ 2 * ‖Q‖ * ‖Q₁‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖(Q₁ t).adjoint.comp (Q t) + (Q t).adjoint.comp (Q₁ t)‖ ≤ _
  calc
    _ ≤ ‖(Q₁ t).adjoint.comp (Q t)‖ + ‖(Q t).adjoint.comp (Q₁ t)‖ := norm_add_le _ _
    _ ≤ ‖(Q₁ t).adjoint‖ * ‖Q t‖ + ‖(Q t).adjoint‖ * ‖Q₁ t‖ :=
      add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ = ‖Q₁ t‖ * ‖Q t‖ + ‖Q t‖ * ‖Q₁ t‖ := by
      simp only [LinearIsometryEquiv.norm_map]
    _ ≤ ‖Q₁‖ * ‖Q‖ + ‖Q‖ * ‖Q₁‖ := by
      gcongr
      · exact Q₁.norm_coe_le_norm t
      · exact Q.norm_coe_le_norm t
      · exact Q.norm_coe_le_norm t
      · exact Q₁.norm_coe_le_norm t
    _ = _ := by ring

/-- The derivative of the inverse pays two inverse factors and one coefficient derivative. -/
theorem gramInverseDerivativePath_norm :
    ‖gramInverseDerivativePath T Q Q₁ c hc hQ‖ ≤ 2 * (c⁻¹)^2 * ‖Q‖ * ‖Q₁‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖-(gramInversePath T Q c hc hQ t).comp
    ((gramDerivativePath T Q Q₁ t).comp (gramInversePath T Q c hc hQ t))‖ ≤ _
  rw [norm_neg]
  calc
    _ ≤ ‖gramInversePath T Q c hc hQ t‖ *
        (‖gramDerivativePath T Q Q₁ t‖ * ‖gramInversePath T Q c hc hQ t‖) :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ c⁻¹ * ((2 * ‖Q‖ * ‖Q₁‖) * c⁻¹) := by
      gcongr
      · exact gramInverse_norm (Q t) c hc (hQ t)
      · exact ((gramDerivativePath T Q Q₁).norm_coe_le_norm t).trans
          (gramDerivativePath_norm T Q Q₁)
      · exact gramInverse_norm (Q t) c hc (hQ t)
    _ = _ := by ring

/-- Recovering coordinates has one inverse factor. -/
theorem frameLeftInversePath_norm :
    ‖frameLeftInversePath T Q c hc hQ‖ ≤ c⁻¹ * ‖Q‖ := by
  apply (ContinuousMap.norm_le (frameLeftInversePath T Q c hc hQ)
    (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg Q))).2
  intro t
  change ‖(gramInversePath T Q c hc hQ t).comp (Q t).adjoint‖ ≤ _
  calc
    _ ≤ ‖gramInversePath T Q c hc hQ t‖ * ‖(Q t).adjoint‖ := opNorm_comp_le _ _
    _ = ‖gramInversePath T Q c hc hQ t‖ * ‖Q t‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ c⁻¹ * ‖Q‖ := mul_le_mul (gramInverse_norm (Q t) c hc (hQ t))
      (Q.norm_coe_le_norm t) (norm_nonneg _) (inv_nonneg.mpr hc.le)

/-- Differentiating coordinate recovery has polynomial coefficient cost. -/
theorem frameLeftInverseDerivativePath_norm :
    ‖frameLeftInverseDerivativePath T Q Q₁ c hc hQ‖ ≤
      2 * (c⁻¹)^2 * ‖Q‖^2 * ‖Q₁‖ + c⁻¹ * ‖Q₁‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖(gramInverseDerivativePath T Q Q₁ c hc hQ t).comp (Q t).adjoint +
    (gramInversePath T Q c hc hQ t).comp (Q₁ t).adjoint‖ ≤ _
  calc
    _ ≤ ‖(gramInverseDerivativePath T Q Q₁ c hc hQ t).comp (Q t).adjoint‖ +
        ‖(gramInversePath T Q c hc hQ t).comp (Q₁ t).adjoint‖ := norm_add_le _ _
    _ ≤ ‖gramInverseDerivativePath T Q Q₁ c hc hQ t‖ * ‖(Q t).adjoint‖ +
        ‖gramInversePath T Q c hc hQ t‖ * ‖(Q₁ t).adjoint‖ :=
      add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ = ‖gramInverseDerivativePath T Q Q₁ c hc hQ t‖ * ‖Q t‖ +
        ‖gramInversePath T Q c hc hQ t‖ * ‖Q₁ t‖ := by
      simp only [LinearIsometryEquiv.norm_map]
    _ ≤ (2 * (c⁻¹)^2 * ‖Q‖ * ‖Q₁‖) * ‖Q‖ + c⁻¹ * ‖Q₁‖ := by
      gcongr
      · exact ((gramInverseDerivativePath T Q Q₁ c hc hQ).norm_coe_le_norm t).trans
          (gramInverseDerivativePath_norm T Q Q₁ c hc hQ)
      · exact Q.norm_coe_le_norm t
      · exact gramInverse_norm (Q t) c hc (hQ t)
      · exact Q₁.norm_coe_le_norm t
    _ = _ := by ring

/-- Explicit polynomial bound for the actual coordinate derivative. -/
theorem coordinateDerivative_norm (hT : 0 ≤ T) (u : TimeLp T E) :
    ‖coordinateDerivative T hT Q Q₁ c hc hQ u‖ ≤
      ((2 * (c⁻¹)^2 * ‖Q‖^2 * ‖Q₁‖ + c⁻¹ * ‖Q₁‖) * T + c⁻¹ * ‖Q‖) * ‖u‖ := by
  have hs : Real.sqrt (T^2/2) ≤ T := by
    calc
      _ ≤ Real.sqrt (T^2) := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg T])
      _ = T := Real.sqrt_sq hT
  apply (productDerivative_norm_le T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ) u).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
  apply add_le_add _ (frameLeftInversePath_norm T Q c hc hQ)
  exact mul_le_mul (frameLeftInverseDerivativePath_norm T Q Q₁ c hc hQ) hs
    (Real.sqrt_nonneg _) (by positivity)

/-- The actual coercive forcing-to-coordinate-velocity map has a polynomial bound. -/
theorem transverseCoordinateDerivative_norm (hT : 0 ≤ T)
    (m : Icc (0 : ℝ) T → E) (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖^2)
    (hsmall : K * (T^2/2) ≤ 1/2) (f : TimeLp T E) :
    ‖coordinateDerivative T hT Q Q₁ c hc hQ
      (transverseSolver T hT m H K hK hH hsmall f : TimeLp T E)‖ ≤
      ((2 * (c⁻¹)^2 * ‖Q‖^2 * ‖Q₁‖ + c⁻¹ * ‖Q₁‖) * T + c⁻¹ * ‖Q‖) *
        (2 * T * ‖f‖) := by
  apply (coordinateDerivative_norm T Q Q₁ c hc hQ hT _).trans
  exact mul_le_mul_of_nonneg_left (transverseSolver_norm T hT m H K hK hH hsmall f) (by positivity)

/-- Inverting the projected strong equation is an exact equality of actual L² fields. -/
theorem acceleration_eq_inverse (hT : 0 ≤ T) (v a : TimeLp T U) (f : TimeLp T E)
    (heq : ∀ᵐ t ∂timeMeasure T, gram (extendPath T hT Q t) (a t) =
      (extendPath T hT Q t).adjoint (f t - (2 : ℝ) • extendPath T hT Q₁ t (v t))) :
    a = timeMultiplier T hT (gramInversePath T Q c hc hQ)
      ((timeMultiplier T hT Q).adjoint (f - (2 : ℝ) • timeMultiplier T hT Q₁ v)) := by
  let r := f - (2 : ℝ) • timeMultiplier T hT Q₁ v
  apply Lp.ext
  filter_upwards [heq,
    timeMultiplier_ae T hT (gramInversePath T Q c hc hQ) (momentum T hT Q r),
    momentum_ae T hT Q r,
    Lp.coeFn_sub f ((2 : ℝ) • timeMultiplier T hT Q₁ v),
    Lp.coeFn_smul (2 : ℝ) (timeMultiplier T hT Q₁ v),
    timeMultiplier_ae T hT Q₁ v] with t ht hB hp hr hs hQ₁
  change a t = (timeMultiplier T hT (gramInversePath T Q c hc hQ) (momentum T hT Q r)) t
  change r t = f t - ((2 : ℝ) • timeMultiplier T hT Q₁ v) t at hr
  change ((2 : ℝ) • timeMultiplier T hT Q₁ v) t = (2 : ℝ) • (timeMultiplier T hT Q₁ v) t at hs
  rw [hB, hp, hr, hs, hQ₁]
  have hinv := congrArg (gramInverse (Q (projIcc 0 T hT t)) c hc (hQ (projIcc 0 T hT t))) ht
  dsimp only [extendPath] at hinv
  rw [inverse_gram_apply] at hinv
  exact hinv

include hc hQ in
/-- The strong acceleration bound pays one inverse Gram factor and no derivative
of the Hessian or extra undifferentiated time-growth factor. -/
theorem acceleration_norm (hT : 0 ≤ T) (v a : TimeLp T U) (f : TimeLp T E)
    (heq : ∀ᵐ t ∂timeMeasure T, gram (extendPath T hT Q t) (a t) =
      (extendPath T hT Q t).adjoint (f t - (2 : ℝ) • extendPath T hT Q₁ t (v t))) :
    ‖a‖ ≤ c⁻¹ * ‖Q‖ * (‖f‖ + 2 * ‖Q₁‖ * ‖v‖) := by
  rw [acceleration_eq_inverse T Q Q₁ c hc hQ hT v a f heq]
  let r := f - (2 : ℝ) • timeMultiplier T hT Q₁ v
  have hM : ‖timeMultiplier T hT Q‖ ≤ ‖Q‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) (timeApply_bound T hT Q)
  have hp : ‖(timeMultiplier T hT Q).adjoint r‖ ≤ ‖Q‖ * ‖r‖ := by
    apply ((timeMultiplier T hT Q).adjoint.le_opNorm r).trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right hM (norm_nonneg r)
  have hr : ‖r‖ ≤ ‖f‖ + 2 * ‖Q₁‖ * ‖v‖ := by
    apply (norm_sub_le f ((2 : ℝ) • timeMultiplier T hT Q₁ v)).trans
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hq : ‖timeMultiplier T hT Q₁ v‖ ≤ ‖Q₁‖ * ‖v‖ := timeApply_bound T hT Q₁ v
    nlinarith only [hq]
  calc
    _ ≤ ‖gramInversePath T Q c hc hQ‖ * ‖(timeMultiplier T hT Q).adjoint r‖ :=
      timeApply_bound T hT (gramInversePath T Q c hc hQ) _
    _ ≤ c⁻¹ * (‖Q‖ * ‖r‖) := mul_le_mul (gramInversePath_norm T Q c hc hQ) hp
      (norm_nonneg _) (inv_nonneg.mpr hc.le)
    _ ≤ c⁻¹ * (‖Q‖ * (‖f‖ + 2 * ‖Q₁‖ * ‖v‖)) := by
      gcongr
    _ = _ := by ring

/-- Applying the strong bound to the actual variational solver gives a polynomial
acceleration estimate in terms of its already bounded coordinate velocity. -/
theorem transverseCoordinateSecondDerivative_norm
    (Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) (hT : 0 < T)
    (hd : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT.le Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (hd₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT.le Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
    (m : Icc (0 : ℝ) T → E) (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (K : ℝ) (hK : 0 ≤ K)
    (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖^2)
    (hsmall : K * (T^2/2) ≤ 1/2)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t))) (f : TimeLp T E) :
    let u : TimeLp T E := transverseSolver T hT.le m H K hK hH hsmall f
    ‖coordinateSecondDerivative T hT.le Q Q₁ Q₂ c hc hQ H u f‖ ≤
      c⁻¹ * ‖Q‖ * (‖f‖ + 2 * ‖Q₁‖ * ‖coordinateDerivative T hT.le Q Q₁ c hc hQ u‖) := by
  let u : TimeLp T E := transverseSolver T hT.le m H K hK hH hsmall f
  obtain ⟨v, _, _, hv, _, _, heq⟩ :=
    transverseSolver_strong T hT.le Q Q₁ Q₂ c hc hQ hd hd₁ hT m hm hRange
      H K hK hH hsmall hframe f
  apply acceleration_norm T Q Q₁ c hc hQ hT.le
  filter_upwards [hv, heq] with t hvt ht
  rw [hvt]
  exact ht

end EulerTransverseStrongEstimates
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine inverse Gram calculus in the uniform time norm

The previously constructed continuous Gram inverse is an actual inverse in
the Banach algebra of continuous operator paths. Its external-parameter
smoothness follows from inversion at units of that algebra. No smoothness
of a pre-existing inverse is assumed.
-/

noncomputable section

namespace EulerContinuousGramPath

open Set ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousPathCalculus
  EulerContinuousPathComposition EulerTransverseGramInverse EulerTransverseGramPath
  EulerTransverseStrongEstimates EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (Q : C(Icc (0 : ℝ) T,U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2)

/-- The actual Gram path and its actual continuous inverse form a unit. -/
def gramPathUnit : (C(Icc (0 : ℝ) T,U →L[ℝ] U))ˣ where
  val := gramPath T Q
  inv := gramInversePath T Q c hc hQ
  val_inv := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousLinearMap.ext
    intro v
    exact gram_inverse_apply (Q t) c hc (hQ t) v
  inv_val := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousLinearMap.ext
    intro v
    exact inverse_gram_apply (Q t) c hc (hQ t) v

/-- The constructed path is exactly Banach-algebra inversion of the Gram coefficient. -/
theorem gramInversePath_eq_ringInverse :
    gramInversePath T Q c hc hQ = Ring.inverse (gramPath T Q) :=
  (Ring.inverse_unit (M₀ := C(Icc (0 : ℝ) T,U →L[ℝ] U)) (gramPathUnit T Q c hc hQ)).symm

/-- The actual inverse acting on continuous forcing paths. -/
def solve : C(Icc (0 : ℝ) T,U) →L[ℝ] C(Icc (0 : ℝ) T,U) :=
  multiplier (gramInversePath T Q c hc hQ)

/-- The continuous solution satisfies the actual coefficient equation. -/
theorem solve_equation (f : C(Icc (0 : ℝ) T,U)) :
    multiplier (gramPath T Q) (solve T Q c hc hQ f) = f := by
  apply ContinuousMap.ext
  intro t
  exact gram_inverse_apply (Q t) c hc (hQ t) (f t)

/-- The constructed inverse is also a left inverse in the uniform path space. -/
theorem solve_left_inverse (f : C(Icc (0 : ℝ) T,U)) :
    solve T Q c hc hQ (multiplier (gramPath T Q) f) = f := by
  apply ContinuousMap.ext
  intro t
  exact inverse_gram_apply (Q t) c hc (hQ t) (f t)

/-- The uniform-in-time inverse has the same genuine coercive bound. -/
theorem solve_norm : ‖solve T Q c hc hQ‖ ≤ c⁻¹ :=
  (multiplier_norm (gramInversePath T Q c hc hQ)).trans (gramInversePath_norm T Q c hc hQ)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The actual Gram path is smoothly parameterized in the uniform time norm. -/
theorem gramPath_contDiff (Qp : P → C(Icc (0 : ℝ) T,U →L[ℝ] E)) {n : ℕ∞ω}
    (hQp : ContDiff ℝ n Qp) : ContDiff ℝ n (fun x => gramPath T (Qp x)) :=
  contDiff_compose (fun x => adjointMap (Qp x)) Qp (contDiff_adjoint Qp hQp) hQp

/-- Actual inverse-path regularity follows from the constructed Banach-algebra unit. -/
theorem gramInversePath_contDiff (Qp : P → C(Icc (0 : ℝ) T,U →L[ℝ] E))
    (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Qp x t v‖^2) {n : ℕ∞ω}
    (hQp : ContDiff ℝ n Qp) :
    ContDiff ℝ n (fun x => gramInversePath T (Qp x) c hc (hLower x)) := by
  have heq : (fun x => gramInversePath T (Qp x) c hc (hLower x)) =
      Ring.inverse ∘ (fun x => gramPath T (Qp x)) :=
    funext (fun x => gramInversePath_eq_ringInverse T (Qp x) c hc (hLower x))
  rw [heq, contDiff_iff_contDiffAt]
  intro x
  exact (contDiffAt_ringInverse ℝ (R := C(Icc (0 : ℝ) T,U →L[ℝ] U))
    (gramPathUnit T (Qp x) c hc (hLower x))).comp x
    (gramPath_contDiff T Qp hQp).contDiffAt

/-- The genuinely constructed uniform-time solution is smoothly parameterized. -/
theorem solve_contDiff (Qp : P → C(Icc (0 : ℝ) T,U →L[ℝ] E))
    (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Qp x t v‖^2) (f : P → C(Icc (0 : ℝ) T,U))
    {n : ℕ∞ω} (hQp : ContDiff ℝ n Qp) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => solve T (Qp x) c hc (hLower x) (f x)) :=
  contDiff_apply (fun x => gramInversePath T (Qp x) c hc (hLower x)) f
    (gramInversePath_contDiff T c hc Qp hLower hQp) hf

/-- The actual Gram coefficient has the uniform factorial product bound. -/
theorem gramPath_bound (Qp : P → C(Icc (0 : ℝ) T,U →L[ℝ] E)) (hQp : ContDiff ℝ ∞ Qp)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n Qp x‖ ≤ C*majorant R 0 n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => gramPath T (Qp y)) x‖ ≤ (3*C^2)*majorant R 0 n := by
  have h := compose_bound (fun y => adjointMap (Qp y)) Qp
    (contDiff_adjoint Qp hQp) hQp R C C hR hC hC 0 0
    (EulerContinuousPathComposition.adjoint_bound Qp hQp R C hR hC 0 hb) hb n x
  have he : 3*C*C = 3*C^2 := by ring
  have hfun : (fun y => gramPath T (Qp y)) =
      fun y => compose (adjointMap (Qp y)) (Qp y) := by
    funext y
    apply ContinuousMap.ext
    intro t
    rfl
  exact (congrArg (fun g : P → C(Icc (0 : ℝ) T,U →L[ℝ] U) =>
    ‖iteratedFDeriv ℝ n g x‖) hfun).trans_le
      (by simpa only [Nat.add_zero, he] using h)

end EulerContinuousGramPath
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine parameter regularity of the transverse forward inverse

The source coefficient is formed from the actual Gram inverse and frame
coefficients. These constructions and the forced forward solve are smooth
in the uniform time norm, without assuming parameter regularity of the
homogeneous evolution supplied by (H3).
-/

noncomputable section


namespace EulerTransverseForwardRegularity

open Set ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousPathCalculus
  EulerContinuousPathComposition EulerContinuousGramPath EulerTransverseGramPath
  EulerTransverseForwardInverse EulerLinearDuhamel
open scoped ContDiff

variable {P V E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T) (Q Q₁ : P → C(Icc (0 : ℝ) T,V →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)

/-- The actual canonical frame left inverse varies smoothly in parameters. -/
theorem frameLeftInversePath_contDiff {n : ℕ∞ω} (hQr : ContDiff ℝ n Q) :
    ContDiff ℝ n (fun x => frameLeftInversePath T (Q x) c hc (hQ x)) := by
  exact contDiff_compose (fun x => gramInversePath T (Q x) c hc (hQ x))
    (fun x => adjointMap (Q x)) (gramInversePath_contDiff T c hc Q hQ hQr)
    (contDiff_adjoint Q hQr)

/-- The literal source generator is smoothly parameterized. -/
theorem generator_contDiff {n : ℕ∞ω} (hQr : ContDiff ℝ n Q) (hQ₁r : ContDiff ℝ n Q₁) :
    ContDiff ℝ n (fun x => generator T (Q x) (Q₁ x) c hc (hQ x)) := by
  have hr := (contDiff_compose (fun x => frameLeftInversePath T (Q x) c hc (hQ x)) Q₁
    (frameLeftInversePath_contDiff T Q c hc hQ hQr) hQ₁r).const_smul (-2 : ℝ)
  convert hr using 1 <;> rfl

/-- Applying the actual projected forcing map preserves smooth parameter dependence. -/
theorem forcing_contDiff (f : P → C(Icc (0 : ℝ) T,E)) {n : ℕ∞ω}
    (hQr : ContDiff ℝ n Q) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => forcingOperator T (Q x) c hc (hQ x) (f x)) :=
  contDiff_apply (fun x => frameLeftInversePath T (Q x) c hc (hQ x)) f
    (frameLeftInversePath_contDiff T Q c hc hQ hQr) hf

variable (U : ∀ x, Evolution T hT (generator T (Q x) (Q₁ x) c hc (hQ x)))
  (f : P → C(Icc (0 : ℝ) T,E)) (a₀ : P → V)

/-- The actually constructed coordinates are smooth in external parameters. -/
theorem coordinates_contDiff {n : ℕ∞ω} (hQr : ContDiff ℝ n Q) (hQ₁r : ContDiff ℝ n Q₁)
    (hf : ContDiff ℝ n f) (ha₀ : ContDiff ℝ n a₀) :
    ContDiff ℝ n (fun x => coordinates T hT (Q x) (Q₁ x) c hc (hQ x) (U x) (f x) (a₀ x)) :=
  solution_contDiff T hT (fun x => generator T (Q x) (Q₁ x) c hc (hQ x)) U
    (fun x => forcingOperator T (Q x) c hc (hQ x) (f x)) a₀
    (generator_contDiff T Q Q₁ c hc hQ hQr hQ₁r)
    (forcing_contDiff T Q c hc hQ f hQr hf) ha₀

/-- The actual physical velocity inherits uniform-time parameter smoothness. -/
theorem velocity_contDiff {n : ℕ∞ω} (hQr : ContDiff ℝ n Q) (hQ₁r : ContDiff ℝ n Q₁)
    (hf : ContDiff ℝ n f) (ha₀ : ContDiff ℝ n a₀) :
    ContDiff ℝ n (fun x => velocity T hT (Q x) (Q₁ x) c hc (hQ x) (U x) (f x) (a₀ x)) :=
  contDiff_apply Q _ hQr (coordinates_contDiff T hT Q Q₁ c hc hQ U f a₀ hQr hQ₁r hf ha₀)

/-- The actual coordinate derivative is smooth in external parameters too. -/
theorem coordinateDerivative_contDiff {n : ℕ∞ω} (hQr : ContDiff ℝ n Q) (hQ₁r : ContDiff ℝ n Q₁)
    (hf : ContDiff ℝ n f) (ha₀ : ContDiff ℝ n a₀) :
    ContDiff ℝ n (fun x => coordinateDerivative T hT (Q x) (Q₁ x) c hc (hQ x) (U x) (f x) (a₀ x)) :=
  (contDiff_apply _ _ (generator_contDiff T Q Q₁ c hc hQ hQr hQ₁r)
    (coordinates_contDiff T hT Q Q₁ c hc hQ U f a₀ hQr hQ₁r hf ha₀)).add
    (forcing_contDiff T Q c hc hQ f hQr hf)

/-- The actual physical time derivative is smooth in the same uniform-time parameter norm. -/
theorem velocityDerivative_contDiff {n : ℕ∞ω} (hQr : ContDiff ℝ n Q) (hQ₁r : ContDiff ℝ n Q₁)
    (hf : ContDiff ℝ n f) (ha₀ : ContDiff ℝ n a₀) :
    ContDiff ℝ n (fun x => velocityDerivative T hT (Q x) (Q₁ x) c hc (hQ x) (U x) (f x) (a₀ x)) :=
  (contDiff_apply Q₁ _ hQ₁r
    (coordinates_contDiff T hT Q Q₁ c hc hQ U f a₀ hQr hQ₁r hf ha₀)).add
    (contDiff_apply Q _ hQr
      (coordinateDerivative_contDiff T hT Q Q₁ c hc hQ U f a₀ hQr hQ₁r hf ha₀))

end EulerTransverseForwardRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Uniform-time factorial bounds for the actual Gram inverse

The inverse is a genuinely smooth continuous operator path. Applying the
frozen-coefficient recurrence in the uniform norm gives actual inverse-path
and solution estimates, without a Hilbert structure on the path space.
-/

noncomputable section

namespace EulerContinuousGramGevrey

open Set ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousPathCalculus
  EulerContinuousPathComposition EulerContinuousGramPath EulerTransverseGramInverse
  EulerTransverseGramPath EulerTransverseStrongEstimates EulerOperatorGevreyCalculus
  EulerTimeLpGramGevrey EulerGevrey
open scoped ContDiff

private theorem cost_bounds (c C D : ℝ) (hc : 0 < c) (hD : 0 ≤ D) :
    1 ≤ gramCost c C D ∧ c⁻¹*(3*C^2) ≤ gramCost c C D ∧ c⁻¹*D ≤ gramCost c C D := by
  have hi : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  unfold gramCost
  constructor
  · have h : 0 ≤ c⁻¹*(3*C^2+D+1) := by positivity
    linarith
  constructor <;> nlinarith [sq_nonneg C]

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private local instance : NormedAddCommGroup (U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] U) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,U →L[ℝ] U) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,U →L[ℝ] U) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup
    (C(Icc (0 : ℝ) T,U →L[ℝ] U) →L[ℝ] C(Icc (0 : ℝ) T,U →L[ℝ] U)) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ
    (C(Icc (0 : ℝ) T,U →L[ℝ] U) →L[ℝ] C(Icc (0 : ℝ) T,U →L[ℝ] U)) := inferInstance

/-- Bounded left multiplication on continuous endomorphism paths, as a
bounded linear function of the actual coefficient path. -/
def leftMultiplicationMap (T : ℝ) :
    C(Icc (0 : ℝ) T,U →L[ℝ] U) →L[ℝ]
      C(Icc (0 : ℝ) T,U →L[ℝ] U) →L[ℝ] C(Icc (0 : ℝ) T,U →L[ℝ] U) :=
  (coefficientMap (K := Icc (0 : ℝ) T) (E := U →L[ℝ] U) (F := U →L[ℝ] U)).comp
    (compositionLift (K := Icc (0 : ℝ) T) (U := U) (E := U) (F := U))

omit [CompleteSpace U] in
theorem leftMultiplicationMap_norm (T : ℝ) : ‖leftMultiplicationMap (U := U) T‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  simp only [one_mul]
  apply opNorm_le_bound _ (norm_nonneg A)
  intro B
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg B))).2
  intro t
  exact (opNorm_comp_le (A t) (B t)).trans
    (mul_le_mul (A.norm_coe_le_norm t) (B.norm_coe_le_norm t) (norm_nonneg (B t)) (norm_nonneg A))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (T : ℝ) (Q : P → C(Icc (0 : ℝ) T,U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
  (hQ : ContDiff ℝ ∞ Q)
  (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C*majorant Rc 0 n)

include hQ hRc hC hbQ

/-- The actual continuous inverse path has one factorial shift, uniformly in time. -/
theorem inversePath_gevrey (R : ℝ) (hR : 2*gramCost c C 1*(Rc+1) ≤ R) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => gramInversePath T (Q y) c hc (hLower y)) x‖ ≤
      majorant R 1 n := by
  let B := fun y => gramPath T (Q y)
  let V := fun y => gramInversePath T (Q y) c hc (hLower y)
  let A := fun y => leftMultiplicationMap (U := U) T (B y)
  let I := fun y => leftMultiplicationMap (U := U) T (V y)
  let onePath : C(Icc (0 : ℝ) T,U →L[ℝ] U) := ⟨fun _ => ContinuousLinearMap.id ℝ U, continuous_const⟩
  have hB : ContDiff ℝ ∞ B := gramPath_contDiff T Q hQ
  have hV : ContDiff ℝ ∞ V := gramInversePath_contDiff T c hc Q hLower hQ
  have hA : ContDiff ℝ ∞ A :=
    ContDiff.comp (g := leftMultiplicationMap (U := U) T) (f := B)
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
        (E := C(Icc (0 : ℝ) T,U →L[ℝ] U))
        (F := C(Icc (0 : ℝ) T,U →L[ℝ] U) →L[ℝ] C(Icc (0 : ℝ) T,U →L[ℝ] U))
        (leftMultiplicationMap (U := U) T)) hB
  have hsolve (y : P) : A y (V y) = onePath := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousLinearMap.ext
    intro v
    exact gram_inverse_apply (Q y t) c hc (hLower y t) v
  have hleft (y : P) (p : C(Icc (0 : ℝ) T,U →L[ℝ] U)) : I y (A y p) = p := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousLinearMap.ext
    intro v
    exact inverse_gram_apply (Q y t) c hc (hLower y t) (p t v)
  have hI (y : P) : ‖I y‖ ≤ c⁻¹ := by
    have h := ((leftMultiplicationMap (U := U) T).le_opNorm (V y)).trans
      (mul_le_mul_of_nonneg_right (leftMultiplicationMap_norm T) (norm_nonneg (V y)))
    exact (h.trans_eq (one_mul _)).trans (gramInversePath_norm T (Q y) c hc (hLower y))
  have hAall := contraction_bound (leftMultiplicationMap (U := U) T) (leftMultiplicationMap_norm T)
    B hB Rc (3*C^2) hRc (by positivity) 0 (gramPath_bound T Q hQ Rc C hRc hC hbQ)
  have hApos (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ (j+1) A y‖ ≤
      (3*C^2)*(Rc^(j+1)*((j+1).factorial : ℝ)^2) := by
    simpa only [majorant, Nat.add_zero] using hAall (j+1) y
  obtain ⟨hM, hMC, hMD⟩ := cost_bounds c C 1 hc zero_le_one
  have hR0 : 0 ≤ R := by nlinarith
  have hone : ‖onePath‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ zero_le_one).2
    intro t
    exact norm_id_le
  exact EulerBoundedInverseGevrey.solution_gevrey A V (fun _ : P => onePath)
    hA hV contDiff_const hsolve I hleft c⁻¹ (3*C^2) 1 (gramCost c C 1) Rc R
    (by positivity) zero_le_one hM hMC hMD hRc hR hI hApos 0
    (const_bound onePath R 1 hR0 hone) n x

/-- The actual continuous solution has the same one-shift inverse estimate. -/
theorem solution_gevrey (f : P → C(Icc (0 : ℝ) T,U)) (hf : ContDiff ℝ ∞ f)
    (D R : ℝ) (hD : 0 ≤ D) (hR : 2*gramCost c C D*(Rc+1) ≤ R)
    (d : ℕ) (hbf : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => solve T (Q y) c hc (hLower y) (f y)) x‖ ≤
      majorant R (d+1) n := by
  let A := fun y => multiplier (gramPath T (Q y))
  let V := fun y => solve T (Q y) c hc (hLower y) (f y)
  let I := fun y => solve T (Q y) c hc (hLower y)
  have hB := gramPath_contDiff T Q hQ
  have hA : ContDiff ℝ ∞ A := contDiff_multiplier (fun y => gramPath T (Q y)) hB
  have hV : ContDiff ℝ ∞ V := solve_contDiff T c hc Q hLower f hQ hf
  have hAall := multiplier_bound (fun y => gramPath T (Q y)) hB Rc (3*C^2) hRc
    (by positivity) 0 (gramPath_bound T Q hQ Rc C hRc hC hbQ)
  have hApos (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ (j+1) A y‖ ≤
      (3*C^2)*(Rc^(j+1)*((j+1).factorial : ℝ)^2) := by
    simpa only [majorant, Nat.add_zero] using hAall (j+1) y
  obtain ⟨hM, hMC, hMD⟩ := cost_bounds c C D hc hD
  exact EulerBoundedInverseGevrey.solution_gevrey A V f hA hV hf
    (fun y => solve_equation T (Q y) c hc (hLower y) (f y)) I
    (fun y => solve_left_inverse T (Q y) c hc (hLower y))
    c⁻¹ (3*C^2) D (gramCost c C D) Rc R (by positivity) hD hM hMC hMD hRc hR
    (fun y => solve_norm T (Q y) c hc (hLower y)) hApos d hbf n x

end EulerContinuousGramGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual coefficient bounds for the transverse forward equation

The Gram inverse is genuinely constructed and differentiated. Its one fixed
factorial shift is absorbed into a coefficient radius enlargement. The source
generator and projected forcing coefficients then have shift-zero bounds by
actual composition, with explicit polynomial amplitudes.
-/

noncomputable section


namespace EulerTransverseForwardCoefficientGevrey

open Set ContinuousLinearMap EulerGevrey EulerOperatorGevreyCalculus
  EulerContinuousPathCalculus EulerContinuousPathComposition EulerContinuousGramPath
  EulerContinuousGramGevrey EulerTimeLpGramGevrey EulerTransverseGramPath
  EulerTransverseForwardInverse EulerTransverseForwardRegularity
open scoped ContDiff

theorem inverseRadius_bounds (c C Rc R : ℝ) (hc : 0 < c) (hRc : 0 ≤ Rc)
    (hR : 2*gramCost c C 1*(Rc+1) ≤ R) : 0 ≤ R ∧ Rc ≤ 4*R := by
  have hi : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hcost : 1 ≤ gramCost c C 1 := by
    unfold gramCost
    nlinarith [sq_nonneg C]
  have hp : 0 ≤ (gramCost c C 1-1)*(Rc+1) :=
    mul_nonneg (sub_nonneg.mpr hcost) (by linarith)
  constructor <;> nlinarith

variable {P V E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (T : ℝ) (Q Q₁ : P → C(Icc (0 : ℝ) T,V →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
  (hQr : ContDiff ℝ ∞ Q) (hQ₁r : ContDiff ℝ ∞ Q₁)
  (Rc C₀ C₁ Ri : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant Rc 0 n)

private local instance : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,V →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,V →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,V →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,V →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,E →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,E →L[ℝ] V) := inferInstance

include hQr hRc hC₀ hRi hbQ in
/-- The genuine inverse becomes a shift-zero coefficient at radius `4 Ri`. -/
theorem inversePath_coefficient_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => gramInversePath T (Q y) c hc (hQ y)) x‖ ≤
      Ri*majorant (4*Ri) 0 n := by
  exact (inversePath_gevrey T Q c hc hQ hQr Rc C₀ hRc hC₀ hbQ Ri hRi n x).trans
    (majorant_one_le_radius_four Ri (inverseRadius_bounds c C₀ Rc Ri hc hRc hRi).1 n)

include hQr hRc hC₀ hRi hbQ in
/-- The actual left inverse `K⁻¹ Q*` has a polynomial multiplier amplitude. -/
theorem frameLeftInversePath_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => frameLeftInversePath T (Q y) c hc (hQ y)) x‖ ≤
      (3*Ri*C₀)*majorant (4*Ri) 0 n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hrad : 0 ≤ 4*Ri := by positivity
  have hbQ' (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q y‖ ≤ C₀*majorant (4*Ri) 0 j :=
    (hbQ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hC₀)
  have hbAdj := EulerContinuousPathComposition.adjoint_bound Q hQr (4*Ri) C₀ hrad hC₀ 0 hbQ'
  have h := compose_bound (fun y => gramInversePath T (Q y) c hc (hQ y))
    (fun y => adjointMap (Q y)) (gramInversePath_contDiff T c hc Q hQ hQr)
    (contDiff_adjoint Q hQr) (4*Ri) Ri C₀ hrad hi hC₀ 0 0
    (inversePath_coefficient_bound T Q c hc hQ hQr Rc C₀ Ri hRc hC₀ hRi hbQ) hbAdj n x
  simp only [Nat.add_zero] at h
  convert h using 1
  all_goals rfl

include hQr hQ₁r hRc hC₀ hC₁ hRi hbQ hbQ₁ in
/-- The ordinary generator in (12) has actual shift-zero coefficient bounds. -/
theorem generator_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => generator T (Q y) (Q₁ y) c hc (hQ y)) x‖ ≤
      (18*Ri*C₀*C₁)*majorant (4*Ri) 0 n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hrad : 0 ≤ 4*Ri := by positivity
  have hbQ₁' (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q₁ y‖ ≤ C₁*majorant (4*Ri) 0 j :=
    (hbQ₁ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hC₁)
  let S := fun y => compose (frameLeftInversePath T (Q y) c hc (hQ y)) (Q₁ y)
  have hSr : ContDiff ℝ ∞ S := contDiff_compose _ Q₁
    (frameLeftInversePath_contDiff T Q c hc hQ hQr) hQ₁r
  have hSb : ‖iteratedFDeriv ℝ n S x‖ ≤ (3*(3*Ri*C₀)*C₁)*majorant (4*Ri) 0 n := by
    exact compose_bound (fun y => frameLeftInversePath T (Q y) c hc (hQ y)) Q₁
      (frameLeftInversePath_contDiff T Q c hc hQ hQr) hQ₁r (4*Ri) (3*Ri*C₀) C₁
      hrad (by positivity) hC₁ 0 0
      (frameLeftInversePath_bound T Q c hc hQ hQr Rc C₀ Ri hRc hC₀ hRi hbQ) hbQ₁' n x
  change ‖iteratedFDeriv ℝ n (fun y => (-2 : ℝ) • S y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hSr.contDiffAt.of_le ENat.LEInfty.out), norm_smul]
  norm_num only [norm_neg, Real.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left hSb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

include hQr hRc hC₀ hRi hbQ in
/-- Multiplication by the actual projected-forcing coefficient preserves the
input factorial shift, with a polynomial amplitude. -/
theorem projected_forcing_bound (f : P → C(Icc (0 : ℝ) T,E)) (hf : ContDiff ℝ ∞ f)
    (R D : ℝ) (hR : 4*Ri ≤ R) (hD : 0 ≤ D) (d : ℕ)
    (hbf : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ D*majorant R d n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => forcingOperator T (Q y) c hc (hQ y) (f y)) x‖ ≤
      (9*Ri*C₀*D)*majorant R d n := by
  have hi := (inverseRadius_bounds c C₀ Rc Ri hc hRc hRi).1
  have hrad : 0 ≤ 4*Ri := by positivity
  have hR0 : 0 ≤ R := hrad.trans hR
  have hbL (j : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ j (fun z => frameLeftInversePath T (Q z) c hc (hQ z)) y‖ ≤
        (3*Ri*C₀)*majorant R 0 j :=
    (frameLeftInversePath_bound T Q c hc hQ hQr Rc C₀ Ri hRc hC₀ hRi hbQ j y).trans
      (mul_le_mul_of_nonneg_left (majorant_radius_mono (4*Ri) R hrad hR 0 j) (by positivity))
  have h := apply_bound (fun y => frameLeftInversePath T (Q y) c hc (hQ y)) f
    (frameLeftInversePath_contDiff T Q c hc hQ hQr) hf R (3*Ri*C₀) D hR0 (by positivity) hD 0 d hbL hbf n x
  have he : 3*(3*Ri*C₀)*D = 9*Ri*C₀*D := by ring
  simp only [Nat.zero_add, he] at h
  convert h using 1
  all_goals rfl

end EulerTransverseForwardCoefficientGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual source forward generator in uniform space-time coefficient norm

The Gram inverse is constructed in the bounded-field Banach algebra. This
produces the literal source coefficient -2(Q*Q)⁻¹Q*Q₁ and the projected-forcing
coefficient (Q*Q)⁻¹Q*. Spatial translation covariance and coefficient estimates
are proved for these actual fields.
-/

noncomputable section

namespace EulerBoundedFieldForwardGenerator

open Set ContinuousLinearMap EulerBoundedFieldCalculus EulerBoundedFieldGramInverse
  EulerTransverseGramInverse EulerOperatorGevreyCalculus EulerGevrey EulerTimeLpGramGevrey
  EulerTransverseForwardCoefficientGevrey EulerSmoothLimit EulerMeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable {α K U E : Type*} [TopologicalSpace α] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] U)) := inferInstance

/-- The actual projected-forcing coefficient field. -/
def leftInversePath (c : ℝ) (hc : 0 < c) (Q : C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q t x v‖^2) : C(K,α →ᵇ E →L[ℝ] U) :=
  pathCompositionMap (inversePath c hc Q hQ) (pathAdjointMap Q)

/-- The actual ordinary coefficient in source equation (12). -/
def generatorPath (c : ℝ) (hc : 0 < c) (Q Q₁ : C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q t x v‖^2) : C(K,α →ᵇ U →L[ℝ] U) :=
  (-2 : ℝ) • pathCompositionMap (leftInversePath c hc Q hQ) Q₁

@[simp] theorem leftInversePath_apply (c : ℝ) (hc : 0 < c) (Q : C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q t x v‖^2) (t : K) (x : α) :
    leftInversePath c hc Q hQ t x = (gramInverse (Q t x) c hc (hQ t x)).comp (Q t x).adjoint := rfl

@[simp] theorem generatorPath_apply (c : ℝ) (hc : 0 < c) (Q Q₁ : C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q t x v‖^2) (t : K) (x : α) :
    generatorPath c hc Q Q₁ hQ t x =
      (-2 : ℝ) • (gramInverse (Q t x) c hc (hQ t x)).comp ((Q t x).adjoint.comp (Q₁ t x)) := rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Genuine parameter regularity of the actual projected-forcing coefficient. -/
theorem leftInversePath_contDiff (c : ℝ) (hc : 0 < c) (Q : P → C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ y t x v, c*‖v‖^2 ≤ ‖Q y t x v‖^2) {n : ℕ∞ω} (hQr : ContDiff ℝ n Q) :
    ContDiff ℝ n (fun y => leftInversePath c hc (Q y) (hQ y)) :=
  pathComposition_contDiff _ _ (inversePath_contDiff c hc Q hQ hQr) ((pathAdjointMap (α := α) (K := K) (U := U) (E := E)).contDiff.comp hQr)

/-- Genuine parameter regularity of the actual source generator. -/
theorem generatorPath_contDiff (c : ℝ) (hc : 0 < c) (Q Q₁ : P → C(K,α →ᵇ U →L[ℝ] E))
    (hQ : ∀ y t x v, c*‖v‖^2 ≤ ‖Q y t x v‖^2) {n : ℕ∞ω}
    (hQr : ContDiff ℝ n Q) (hQ₁r : ContDiff ℝ n Q₁) :
    ContDiff ℝ n (fun y => generatorPath c hc (Q y) (Q₁ y) (hQ y)) :=
  (pathComposition_contDiff _ Q₁ (leftInversePath_contDiff c hc Q hQ hQr) hQ₁r).const_smul (-2 : ℝ)

variable (Q Q₁ : P → C(K,α →ᵇ U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ y t x v, c*‖v‖^2 ≤ ‖Q y t x v‖^2)
  (hQr : ContDiff ℝ ∞ Q) (hQ₁r : ContDiff ℝ ∞ Q₁)
  (Rc C₀ C₁ Ri : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant Rc 0 n)

include hQr hRc hC₀ hRi hbQ in
/-- The projected-forcing coefficient has a polynomial shift-zero amplitude. -/
theorem leftInversePath_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => leftInversePath c hc (Q y) (hQ y)) x‖ ≤
      (3*Ri*C₀)*majorant (4*Ri) 0 n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hrad : 0 ≤ 4*Ri := by positivity
  have hbQ' (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q y‖ ≤ C₀*majorant (4*Ri) 0 j :=
    (hbQ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hC₀)
  have hbAdj := contraction_bound (pathAdjointMap (α := α) (K := K) (U := U) (E := E))
    pathAdjointMap_norm Q hQr (4*Ri) C₀ hrad hC₀ 0 hbQ'
  exact pathComposition_bound (fun y => inversePath c hc (Q y) (hQ y))
    (fun y => pathAdjointMap (Q y)) (inversePath_contDiff c hc Q hQ hQr)
    ((pathAdjointMap (α := α) (K := K) (U := U) (E := E)).contDiff.comp hQr) (4*Ri) Ri C₀ hrad hi hC₀ 0 0
    (EulerBoundedFieldGramInverse.inversePath_coefficient_bound Q c hc hQ hQr Rc C₀ hRc hC₀ hbQ Ri hi hRi)
    hbAdj n x

include hQr hQ₁r hRc hC₀ hC₁ hRi hbQ hbQ₁ in
/-- The literal generator in (12) satisfies the source's polynomial coefficient bound. -/
theorem generatorPath_bound (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => generatorPath c hc (Q y) (Q₁ y) (hQ y)) x‖ ≤
      (18*Ri*C₀*C₁)*majorant (4*Ri) 0 n := by
  obtain ⟨hi,hbase⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hrad : 0 ≤ 4*Ri := by positivity
  have hbQ₁' (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q₁ y‖ ≤ C₁*majorant (4*Ri) 0 j :=
    (hbQ₁ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc (4*Ri) hRc hbase 0 j) hC₁)
  let A := fun y => pathCompositionMap (leftInversePath c hc (Q y) (hQ y)) (Q₁ y)
  have hAr : ContDiff ℝ ∞ A := pathComposition_contDiff _ Q₁
    (leftInversePath_contDiff c hc Q hQ hQr) hQ₁r
  have hAb : ‖iteratedFDeriv ℝ n A x‖ ≤ (3*(3*Ri*C₀)*C₁)*majorant (4*Ri) 0 n :=
    pathComposition_bound _ Q₁ (leftInversePath_contDiff c hc Q hQ hQr) hQ₁r
      (4*Ri) (3*Ri*C₀) C₁ hrad (by positivity) hC₁ 0 0
      (leftInversePath_bound Q c hc hQ hQr Rc C₀ Ri hRc hC₀ hRi hbQ) hbQ₁' n x
  change ‖iteratedFDeriv ℝ n (fun y => (-2 : ℝ) • A y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hAr.contDiffAt.of_le ENat.LEInfty.out),norm_smul]
  norm_num only [norm_neg,Real.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left hAb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end EulerBoundedFieldForwardGenerator
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual source forward coefficient and its translated factorial bounds

The input consists of the source frame fields and their genuine uniform jets.
The generator itself is constructed by the bounded-field Gram inverse. Its
spatial translation family is identified pointwise and estimated in the actual
uniform time-space norm.
-/

noncomputable section

namespace EulerSourceForwardCoefficient

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerBoundedFieldForwardGenerator
  EulerTransverseGramInverse EulerGevrey EulerTimeLpGramGevrey
open scoped BoundedContinuousFunction ContDiff

variable {K U E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (Q Q₁ : SmoothCoefficientPath K (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (C(K,Space →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K,Space →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K,Space →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,Space →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedAddCommGroup (C(K,Space →ᵇ U →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,Space →ᵇ U →L[ℝ] U)) := inferInstance

/-- The actual bounded continuous source generator. -/
def sourceGenerator : C(K,Space →ᵇ U →L[ℝ] U) := generatorPath c hc Q.field Q₁.field hQ

/-- The actual bounded continuous projected-forcing coefficient. -/
def sourceForcing : C(K,Space →ᵇ E →L[ℝ] U) := leftInversePath c hc Q.field hQ

include hQ in
omit [CompleteSpace U] [CompleteSpace E] in
/-- Source lower bounds hold at every translated label. -/
theorem translated_lower (a : Space) (t : K) (x : Space) (v : U) :
    c*‖v‖^2 ≤ ‖translateCoefficientPath Q.field a t x v‖^2 := hQ t (x+a) v

/-- This is an equality of actual fields, not a chosen translated inverse. -/
theorem sourceGenerator_translated (a : Space) :
    generatorPath c hc (translateCoefficientPath Q.field a) (translateCoefficientPath Q₁.field a)
      (translated_lower Q c hQ a) = translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ) a := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  rfl

theorem sourceForcing_translated (a : Space) :
    leftInversePath c hc (translateCoefficientPath Q.field a) (translated_lower Q c hQ a) =
      translateCoefficientPath (sourceForcing Q c hc hQ) a := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  rfl

/-- The actual generator's translated family is genuinely smooth in the uniform time-space norm. -/
theorem sourceGenerator_translation_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ)) := by
  have he : translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ) =
      fun a => generatorPath c hc (translateCoefficientPath Q.field a) (translateCoefficientPath Q₁.field a)
        (translated_lower Q c hQ a) := funext (fun a => (sourceGenerator_translated Q Q₁ c hc hQ a).symm)
  rw [he]
  exact generatorPath_contDiff c hc (translateCoefficientPath Q.field) (translateCoefficientPath Q₁.field)
    (translated_lower Q c hQ) Q.translation_contDiff Q₁.translation_contDiff

theorem sourceForcing_translation_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath (sourceForcing Q c hc hQ)) := by
  have he : translateCoefficientPath (sourceForcing Q c hc hQ) =
      fun a => leftInversePath c hc (translateCoefficientPath Q.field a) (translated_lower Q c hQ a) :=
    funext (fun a => (sourceForcing_translated Q c hc hQ a).symm)
  rw [he]
  exact leftInversePath_contDiff c hc (translateCoefficientPath Q.field) (translated_lower Q c hQ)
    Q.translation_contDiff

variable (Rc C₀ C₁ Ri : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
  (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : Space → U →L[ℝ] E) x‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q₁.field t : Space → U →L[ℝ] E) x‖ ≤ C₁*majorant Rc 0 n)

include hRc hC₀ hC₁ hRi hbQ hbQ₁ in
/-- The constructed source generator has a polynomial shift-zero coefficient bound. -/
theorem sourceGenerator_translation_bound (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ)) a‖ ≤
      (18*Ri*C₀*C₁)*majorant (4*Ri) 0 n := by
  have he : translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ) =
      fun a => generatorPath c hc (translateCoefficientPath Q.field a) (translateCoefficientPath Q₁.field a)
        (translated_lower Q c hQ a) := funext (fun a => (sourceGenerator_translated Q Q₁ c hc hQ a).symm)
  rw [he]
  exact generatorPath_bound (translateCoefficientPath Q.field) (translateCoefficientPath Q₁.field)
    c hc (translated_lower Q c hQ) Q.translation_contDiff Q₁.translation_contDiff
    Rc C₀ C₁ Ri hRc hC₀ hC₁ hRi
    (fun j x => Q.norm_iteratedFDeriv_translation_le j _ (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (hbQ j) x)
    (fun j x => Q₁.norm_iteratedFDeriv_translation_le j _ (mul_nonneg hC₁ (majorant_nonneg Rc hRc 0 j)) (hbQ₁ j) x) n a

include hRc hC₀ hRi hbQ in
/-- The actual projected-forcing coefficient has the corresponding polynomial bound. -/
theorem sourceForcing_translation_bound (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (sourceForcing Q c hc hQ)) a‖ ≤
      (3*Ri*C₀)*majorant (4*Ri) 0 n := by
  have he : translateCoefficientPath (sourceForcing Q c hc hQ) =
      fun a => leftInversePath c hc (translateCoefficientPath Q.field a) (translated_lower Q c hQ a) :=
    funext (fun a => (sourceForcing_translated Q c hc hQ a).symm)
  rw [he]
  exact leftInversePath_bound (translateCoefficientPath Q.field) c hc (translated_lower Q c hQ)
    Q.translation_contDiff Rc C₀ Ri hRc hC₀ hRi
    (fun j x => Q.norm_iteratedFDeriv_translation_le j _ (mul_nonneg hC₀ (majorant_nonneg Rc hRc 0 j)) (hbQ j) x) n a

end EulerSourceForwardCoefficient
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual profile normalization of continuous time paths

A positive scalar time profile gives inverse bounded linear scaling maps.
The norm of a normalized path is bounded directly by its profile estimate;
no quotient of the maximum and minimum profile enters that estimate.
-/

noncomputable section


namespace EulerContinuousTimeWeight

open Set ContinuousLinearMap EulerContinuousTimeIntegral

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplication by the literal scalar profile. -/
def weight (g : C(K,ℝ)) : C(K,E) →L[ℝ] C(K,E) :=
  multiplier ⟨fun t => g t • ContinuousLinearMap.id ℝ E,
    g.continuous.smul continuous_const⟩

@[simp] theorem weight_apply (g : C(K,ℝ)) (f : C(K,E)) (t : K) :
    weight g f t = g t • f t := rfl

/-- The reciprocal of a positive continuous profile is an actual continuous path. -/
def reciprocal (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) : C(K,ℝ) :=
  ⟨fun t => (g t)⁻¹, g.continuous.inv₀ (fun t => (hg t).ne')⟩

/-- Profile division as a genuine bounded linear map. -/
def normalize (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) : C(K,E) →L[ℝ] C(K,E) :=
  weight (reciprocal g hg)

@[simp] theorem normalize_apply (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) (f : C(K,E)) (t : K) :
    normalize g hg f t = (g t)⁻¹ • f t := rfl

/-- Weighting and normalization are actual inverse operators. -/
theorem normalize_weight (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) (f : C(K,E)) :
    normalize g hg (weight g f) = f := by
  ext t
  simp only [normalize_apply, weight_apply, smul_smul, inv_mul_cancel₀ (hg t).ne', one_smul]

/-- Normalization and weighting are inverse in the other order too. -/
theorem weight_normalize (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) (f : C(K,E)) :
    weight g (normalize g hg f) = f := by
  ext t
  simp only [normalize_apply, weight_apply, smul_smul, mul_inv_cancel₀ (hg t).ne', one_smul]

/-- Literal pointwise control of a weighted path, with no profile extremum. -/
theorem weight_pointwise_bound (g : C(K,ℝ)) (hg : ∀ t, 0 ≤ g t) (f : C(K,E)) (t : K) :
    ‖weight g f t‖ ≤ g t * ‖f‖ := by
  rw [weight_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg t)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (hg t)

/-- A pointwise profile bound gives the normalized uniform norm directly. -/
theorem normalize_norm_le (g : C(K,ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(K,E)) (D : ℝ) (hD : 0 ≤ D) (hf : ∀ t, ‖f t‖ ≤ D*g t) :
    ‖normalize g hg f‖ ≤ D := by
  apply (ContinuousMap.norm_le _ hD).2
  intro t
  rw [normalize_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hg t))]
  calc
    _ ≤ (g t)⁻¹ * (D*g t) := mul_le_mul_of_nonneg_left (hf t) (inv_nonneg.mpr (hg t).le)
    _ = D := by field_simp [(hg t).ne']

/-- Scalar normalization commutes with every coefficient multiplier. -/
theorem normalize_multiplier (g : C(K,ℝ)) (hg : ∀ t, 0 < g t)
    (A : C(K,E →L[ℝ] E)) (f : C(K,E)) :
    normalize g hg (multiplier A f) = multiplier A (normalize g hg f) := by
  ext t
  simp only [normalize_apply, multiplier_apply, map_smul]

/-- Scalar weighting commutes with every coefficient multiplier. -/
theorem weight_multiplier (g : C(K,ℝ)) (A : C(K,E →L[ℝ] E)) (f : C(K,E)) :
    weight g (multiplier A f) = multiplier A (weight g f) := by
  ext t
  simp only [weight_apply, multiplier_apply, map_smul]

end EulerContinuousTimeWeight
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Duhamel operators in the source's time profile

The bounded Green operator in the normalized continuous-path space inherits
its constant directly from the relative homogeneous propagator bound. The
frozen-coefficient identity is exact and will be differentiated for quantitative
parameter estimates; no norm of the weighted primitive is used.
-/

noncomputable section


namespace EulerLinearDuhamel

open Set ContinuousLinearMap EulerVolterraConvolution EulerContinuousTimeIntegral
  EulerContinuousTimeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}

namespace Evolution

variable (U : Evolution T hT B) (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)

/-- The actual homogeneous data map, normalized by the profile. -/
def weightedInitial : E →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  (normalize g hg).comp U.initialOperator

/-- The actual Green map for forcing measured in the source profile. -/
def weightedForcing : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  (normalize g hg).comp (U.forcingOperator.comp (weight g))

omit [CompleteSpace E] in
/-- The initial-data norm uses just the relative propagator constant. -/
theorem weightedInitial_norm (hg₀ : g ⟨0,le_rfl,hT⟩ = 1) (C : ℝ) (hC : 0 ≤ C)
    (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖U.propagator t s‖ ≤ C*g t/g s) :
    ‖U.weightedInitial g hg‖ ≤ C := by
  apply opNorm_le_bound _ hC
  intro a₀
  apply normalize_norm_le g hg (U.initialOperator a₀) (C*‖a₀‖) (mul_nonneg hC (norm_nonneg a₀))
  intro t
  exact (U.initialOperator_profile_bound a₀ g hg₀ C hU t).trans_eq (by ring)

/-- The Green-operator norm is interval length times the relative propagator
constant. Neither the maximum nor minimum of the profile appears. -/
theorem weightedForcing_norm (hg₀ : g ⟨0,le_rfl,hT⟩ = 1) (C : ℝ) (hC : 0 ≤ C)
    (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖U.propagator t s‖ ≤ C*g t/g s) :
    ‖U.weightedForcing g hg‖ ≤ C*T := by
  apply opNorm_le_bound _ (mul_nonneg hC hT)
  intro f
  apply normalize_norm_le g hg (U.forcingOperator (weight g f)) (C*T*‖f‖)
    (mul_nonneg (mul_nonneg hC hT) (norm_nonneg f))
  intro t
  have hp := U.forcingOperator_profile_bound (weight g f) g hg hg₀ C ‖f‖ hC hU
    (fun s => (weight_pointwise_bound g (fun s => (hg s).le) f s).trans_eq (mul_comm _ _)) t
  have ht := mul_le_mul_of_nonneg_right t.property.2
    (mul_nonneg (mul_nonneg hC (hg t).le) (norm_nonneg f))
  nlinarith

/-- The normalized constructed path, with normalized forcing as input. -/
def weightedSolution (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) : C(Icc (0 : ℝ) T,E) :=
  normalize g hg (U.solution (weight g f) a₀)

/-- The normalized solution is still exactly the two actual data maps. -/
theorem weightedSolution_eq (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    U.weightedSolution g hg f a₀ = U.weightedInitial g hg a₀ + U.weightedForcing g hg f := by
  unfold weightedSolution
  rw [U.solution_eq_operators, map_add]
  rfl

variable {D : C(Icc (0 : ℝ) T,E →L[ℝ] E)} (V : Evolution T hT D)

/-- Freezing the coefficient is an actual identity of constructed solutions. -/
theorem frozen_solution (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    V.solution f a₀ = U.initialOperator a₀ +
      U.forcingOperator (f + multiplier (D-B) (V.solution f a₀)) := by
  rw [← U.solution_eq_operators]
  ext t
  apply U.solution_unique _ a₀ (V.solutionReal f a₀) _ (V.solution_initial f a₀) t
  intro s
  have hd := V.solution_derivative f a₀ s
  convert hd using 1
  change B s (V.solution f a₀ s) +
    (f s + (D s-B s) (V.solution f a₀ s)) = D s (V.solution f a₀ s) + f s
  rw [sub_apply]
  abel

/-- The exact frozen identity in the fixed profile-normalized path space. -/
theorem weighted_frozen_solution (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    V.weightedSolution g hg f a₀ = U.weightedInitial g hg a₀ +
      U.weightedForcing g hg (f + multiplier (D-B) (V.weightedSolution g hg f a₀)) := by
  have he := U.frozen_solution V (weight g f) a₀
  have hw : weight g (f + multiplier (D-B) (V.weightedSolution g hg f a₀)) =
      weight g f + multiplier (D-B) (V.solution (weight g f) a₀) := by
    rw [map_add, weight_multiplier]
    change _ + multiplier (D-B) (weight g (normalize g hg (V.solution (weight g f) a₀))) = _
    rw [weight_normalize]
  change normalize g hg (V.solution (weight g f) a₀) =
    normalize g hg (U.initialOperator a₀) +
      normalize g hg (U.forcingOperator (weight g (f + multiplier (D-B) (V.weightedSolution g hg f a₀))))
  rw [hw]
  simpa only [map_add] using congrArg (normalize g hg) he

end Evolution

end EulerLinearDuhamel
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine scalar-profile normalization commutes with bounded linear intertwiners. -/

noncomputable section

namespace EulerLinearDuhamel.Evolution

open Set ContinuousLinearMap EulerContinuousTimeWeight EulerContinuousTimeIntegral

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {T : ℝ} {hT : 0 ≤ T}
  {B : C(Icc (0 : ℝ) T,E →L[ℝ] E)}
  {D : C(Icc (0 : ℝ) T,F →L[ℝ] F)}
  (U : Evolution T hT B) (V : Evolution T hT D)
  (L : E →L[ℝ] F) (hL : ∀ t u, D t (L u) = L (B t u))

include hL

/-- Exact naturality of the actual normalized Duhamel solution. -/
theorem weightedSolution_map (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T,E)) (a₀ : E) :
    V.weightedSolution g hg (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) (L a₀) =
      L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (U.weightedSolution g hg f a₀) := by
  have hw : weight g (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) =
      L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (weight g f) := by
    apply ContinuousMap.ext
    intro t
    exact (map_smul L (g t) (f t)).symm
  have hn (p : C(Icc (0 : ℝ) T,E)) :
      normalize g hg (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) p) =
        L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (normalize g hg p) := by
    apply ContinuousMap.ext
    intro t
    exact (map_smul L ((g t)⁻¹) (p t)).symm
  unfold weightedSolution
  rw [hw, U.solution_map V L hL, hn]

end EulerLinearDuhamel.Evolution
end
end EulerChunkUnit


