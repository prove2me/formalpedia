-- Prove2me | Definitions.hex_02.hex_c4.Def_EulerChunk3641_011cb
-- name    : EulerChunk3641_011cb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:48:56.683963+00:00
-- url     : https://prove2.me/theorems/02c4bec7-e5a4-5855-afcc-7335a3422201
-- title:
--   EulerChunk3641_011cb
-- statement:
--   EulerChunk3641_011cb following staged handoff handoffs/euler/011cb/chunk_011cb.lean. L1 import Definitions.Def_EulerChunk3641_011ca; metadata STAGED-VERIFIED-NARROWED sandbox OK wall 14.3s; seq16 per POST-SEQUENCE.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/011cb/chunk_011cb.lean (gate run127).

import Definitions.hex_d2.hex_42.Def_EulerChunk3641_011ca
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

section EulerChunkUnit

/-!
# A bounded reconstruction of genuine time-H¹ fields

The pair of L² fields `(p,q)` determines a continuous path by
`mean(p) - mean(Jq) + Jq`. For an actual absolutely continuous representative
of `p` with derivative `q`, this is that representative. Thus parameter
derivatives and all-order bounds pass through one fixed bounded linear map.
-/

noncomputable section

open scoped ContDiff

namespace EulerTimeH1Reconstruction

open Set MeasureTheory ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive
  EulerTimeWeakDerivative EulerTimeH1PointwiseBounds EulerTimeLpCoefficientGevrey
  EulerOperatorGevreyCalculus EulerGevrey

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual time average, expressed using the terminal primitive's initial trace. -/
def mean (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] E :=
  (-T)⁻¹ • initialTrace T hT

/-- The constant part of the reconstruction. -/
def valuePart (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)).comp (mean T hT)

/-- The mean-zero primitive part of the reconstruction. -/
def derivativePart (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  terminalPrimitive T hT - (valuePart T hT).comp (primitiveTimeLp T hT)

/-- One fixed bounded linear map from the value/derivative pair to its continuous representative. -/
def reconstruction (T : ℝ) (hT : 0 ≤ T) :
    (TimeLp T E × TimeLp T E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  (valuePart T hT).comp (fst ℝ (TimeLp T E) (TimeLp T E)) +
    (derivativePart T hT).comp (snd ℝ (TimeLp T E) (TimeLp T E))

omit [CompleteSpace E] in
/-- The reconstruction is the literal average plus mean-zero terminal primitive. -/
theorem reconstruction_apply (T : ℝ) (hT : 0 ≤ T) (p q : TimeLp T E)
    (t : Icc (0 : ℝ) T) :
    reconstruction T hT (p,q) t =
      mean T hT p + (terminalPrimitive T hT q t - mean T hT (primitiveTimeLp T hT q)) := rfl

/-- Constant fields have their actual value as time average. -/
theorem mean_constantField (T : ℝ) (hT : 0 < T) (v : E) :
    mean T hT.le (constantField T hT.le v) = v := by
  change (-T)⁻¹ • initialTrace T hT.le (constantField T hT.le v) = v
  rw [initialTrace_constantField, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hT.ne'), one_smul]

omit [CompleteSpace E] in
/-- The mean has the expected inverse-square-root time bound. -/
theorem mean_norm_le (T : ℝ) (hT : 0 ≤ T) (p : TimeLp T E) :
    ‖mean T hT p‖ ≤ (T⁻¹ * Real.sqrt T) * ‖p‖ := by
  have htrace : ‖initialTrace T hT p‖ ≤ Real.sqrt T * ‖p‖ :=
    ((initialTrace (E := E) T hT).le_opNorm p).trans
      (mul_le_mul_of_nonneg_right (initialTrace_norm_le (E := E) T hT) (norm_nonneg p))
  change ‖(-T)⁻¹ • initialTrace T hT p‖ ≤ _
  rw [norm_smul, norm_inv, norm_neg, Real.norm_of_nonneg hT]
  exact (mul_le_mul_of_nonneg_left htrace (inv_nonneg.mpr hT)).trans_eq (mul_assoc _ _ _).symm

omit [CompleteSpace E] in
/-- Uniform time evaluation is controlled by the actual L² value and derivative. -/
theorem reconstruction_norm_le (T : ℝ) (hT : 0 < T) (p q : TimeLp T E) :
    ‖reconstruction T hT.le (p,q)‖ ≤
      (T⁻¹ * Real.sqrt T) * ‖p‖ + (2 * Real.sqrt T) * ‖q‖ := by
  have hJ : ‖primitiveTimeLp T hT.le q‖ ≤ T*‖q‖ :=
    ((primitiveTimeLp (E := E) T hT.le).le_opNorm q).trans
      (mul_le_mul_of_nonneg_right (primitive_norm_le_time (E := E) T hT.le) (norm_nonneg q))
  have hmJ : ‖mean T hT.le (primitiveTimeLp T hT.le q)‖ ≤ Real.sqrt T * ‖q‖ := by
    apply (mean_norm_le T hT.le _).trans
    have he : (T⁻¹ * Real.sqrt T) * (T*‖q‖) = Real.sqrt T * ‖q‖ := by
      field_simp
    exact (mul_le_mul_of_nonneg_left hJ (by positivity)).trans_eq he
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  have hterm : ‖terminalPrimitive T hT.le q t‖ ≤ Real.sqrt T * ‖q‖ :=
    ((terminalPrimitive T hT.le q).norm_coe_le_norm t).trans
      (((terminalPrimitive (E := E) T hT.le).le_opNorm q).trans
        (mul_le_mul_of_nonneg_right (terminalPrimitive_norm_le (E := E) T hT.le) (norm_nonneg q)))
  rw [reconstruction_apply]
  exact (norm_add_le _ _).trans ((add_le_add (mean_norm_le T hT.le p)
    ((norm_sub_le _ _).trans (add_le_add hterm hmJ))).trans_eq (by ring))

omit [CompleteSpace E] in
/-- The constant reconstruction component has the sharp polynomial trace cost. -/
theorem valuePart_norm_le (T : ℝ) (hT : 0 < T) :
    ‖valuePart (E := E) T hT.le‖ ≤ T⁻¹ * Real.sqrt T := by
  apply opNorm_le_bound _ (by positivity)
  intro p
  have h := reconstruction_norm_le T hT p 0
  simpa only [reconstruction, comp_apply, add_apply, coe_fst', coe_snd',
    map_zero, add_zero, norm_zero, mul_zero] using h

omit [CompleteSpace E] in
/-- The mean-zero primitive reconstruction has only a square-root time cost. -/
theorem derivativePart_norm_le (T : ℝ) (hT : 0 < T) :
    ‖derivativePart (E := E) T hT.le‖ ≤ 2 * Real.sqrt T := by
  apply opNorm_le_bound _ (by positivity)
  intro q
  have h := reconstruction_norm_le T hT 0 q
  simpa only [reconstruction, comp_apply, add_apply, coe_fst', coe_snd',
    map_zero, zero_add, norm_zero, mul_zero] using h

/-- The reconstructed path equals every genuine AC representative with the specified derivative. -/
theorem reconstruction_eq_path (T : ℝ) (hT : 0 < T) (p q : TimeLp T E) (η : ℝ → E)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hp : (p : ℝ → E) =ᵐ[timeMeasure T] η)
    (hq : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (q t) t)
    (t : Icc (0 : ℝ) T) :
    reconstruction T hT.le (p,q) t = η t := by
  have hpEq : p = primitiveTimeLp T hT.le q + constantField T hT.le (η T) := by
    apply Lp.ext
    filter_upwards [hp, primitiveTimeLp_ae T hT.le q,
      constantField_ae T hT.le (η T),
      Lp.coeFn_add (primitiveTimeLp T hT.le q) (constantField T hT.le (η T)),
      ae_restrict_mem measurableSet_Icc] with s hps hJs hcs hs hsmem
    change p s = (primitiveTimeLp T hT.le q + constantField T hT.le (η T)) s
    rw [hps, hs, Pi.add_apply, hJs, hcs]
    exact eq_primitive_add_terminal T hT.le q η hη hq s hsmem
  have hm : mean T hT.le p = mean T hT.le (primitiveTimeLp T hT.le q) + η T := by
    rw [hpEq, map_add, mean_constantField T hT]
  rw [reconstruction_apply, hm]
  have he := eq_primitive_add_terminal T hT.le q η hη hq t t.property
  change mean T hT.le (primitiveTimeLp T hT.le q) + η T +
    (realPrimitive T q t - mean T hT.le (primitiveTimeLp T hT.le q)) = η t
  rw [he]
  abel

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [CompleteSpace E] in
/-- Smooth parameter dependence passes through the fixed H¹ reconstruction. -/
theorem reconstruction_contDiff (T : ℝ) (hT : 0 ≤ T)
    (p q : P → TimeLp T E) {n : ℕ∞ω} (hp : ContDiff ℝ n p) (hq : ContDiff ℝ n q) :
    ContDiff ℝ n (fun x => reconstruction T hT (p x,q x)) := by
  exact ((valuePart (E := E) T hT).contDiff.comp hp).add
    ((derivativePart (E := E) T hT).contDiff.comp hq)

omit [CompleteSpace E] in
/-- Every actual parameter derivative has the uniform time-trace estimate;
the trace costs a fixed polynomial multiplier, independent of the order. -/
theorem reconstruction_gevrey (T : ℝ) (hT : 0 < T)
    (p q : P → TimeLp T E) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (d : ℕ)
    (hbp : ∀ n x, ‖iteratedFDeriv ℝ n p x‖ ≤ C*majorant R d n)
    (hbq : ∀ n x, ‖iteratedFDeriv ℝ n q x‖ ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => reconstruction T hT.le (p y,q y)) x‖ ≤
      ((T⁻¹*Real.sqrt T)*C + (2*Real.sqrt T)*D) * majorant R d n := by
  have hvalue (k : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ k (fun z => valuePart T hT.le (p z)) y‖ ≤
      ((T⁻¹*Real.sqrt T)*C) * majorant R d k := by
    exact (linear_bound (valuePart (E := E) T hT.le) p hp R C d hbp k y).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (valuePart_norm_le (E := E) T hT) hC)
        (majorant_nonneg R hR d k))
  have hderivative (k : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ k (fun z => derivativePart T hT.le (q z)) y‖ ≤
      ((2*Real.sqrt T)*D) * majorant R d k := by
    exact (linear_bound (derivativePart (E := E) T hT.le) q hq R D d hbq k y).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (derivativePart_norm_le (E := E) T hT) hD)
        (majorant_nonneg R hR d k))
  exact add_bound (fun z => valuePart T hT.le (p z)) (fun z => derivativePart T hT.le (q z))
    ((valuePart (E := E) T hT.le).contDiff.comp hp)
    ((derivativePart (E := E) T hT.le).contDiff.comp hq)
    R ((T⁻¹*Real.sqrt T)*C) ((2*Real.sqrt T)*D) d hvalue hderivative n x

end EulerTimeH1Reconstruction
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Bounded maps commute with the genuine time-H¹ reconstruction

This identity permits spatial translations to be applied to the two actual
Bochner fields before reconstructing the continuous time representative.
It is an equality of the constructed operators, independent of any smoothness
assumption on their inputs.
-/

noncomputable section

namespace EulerTimeH1Reconstruction

open Set ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive EulerTimeLpBoundedMap

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The actual time average commutes with every bounded linear map. -/
theorem mean_timeLift (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F) (p : TimeLp T E) :
    mean T hT (timeLift T A p) = A (mean T hT p) := by
  change (-T)⁻¹ • initialTrace T hT (timeLift T A p) = A ((-T)⁻¹ • initialTrace T hT p)
  rw [initialTrace_timeLift, map_smul]

/-- The continuous time representative commutes with every bounded linear map. -/
theorem reconstruction_timeLift (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F)
    (p q : TimeLp T E) (t : Icc (0 : ℝ) T) :
    reconstruction T hT (timeLift T A p, timeLift T A q) t =
      A (reconstruction T hT (p,q) t) := by
  rw [reconstruction_apply, reconstruction_apply, mean_timeLift,
    primitiveTimeLp_timeLift, mean_timeLift]
  change A (mean T hT p) + (realPrimitive T (timeLift T A q) t -
    A (mean T hT (primitiveTimeLp T hT q))) =
      A (mean T hT p + (realPrimitive T q t - mean T hT (primitiveTimeLp T hT q)))
  rw [realPrimitive_timeLift, map_add, map_sub]

end EulerTimeH1Reconstruction
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Spatial translations of continuous ordinary-L² time paths

The actual H¹ reconstruction commutes with spatial translation. Therefore
regularity and bounds for its two Bochner fields imply uniform-in-time
spatial orbit regularity, and evaluation at each time loses no derivative
or additional constant.
-/

noncomputable section

namespace EulerMeanTimeContinuousTranslation

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerMeanTimeTranslation
  EulerTimeLp EulerTimeH1Reconstruction EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2) := inferInstance

/-- Ordinary spatial translation of every time value of a continuous L² path. -/
def pathTranslation (T : ℝ) (a : Space) :
    C(Icc (0 : ℝ) T, L2) →L[ℝ] C(Icc (0 : ℝ) T, L2) :=
  (translation a).toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)

@[simp] theorem pathTranslation_apply (T : ℝ) (a : Space)
    (p : C(Icc (0 : ℝ) T, L2)) (t : Icc (0 : ℝ) T) :
    pathTranslation T a p t = translation a (p t) := rfl

/-- Translation of the actual continuous reconstruction equals reconstruction
of the translated value and derivative fields. -/
theorem pathTranslation_reconstruction (T : ℝ) (hT : 0 ≤ T) (a : Space)
    (p q : TimeLp T L2) :
    pathTranslation T a (reconstruction T hT (p,q)) =
      reconstruction T hT (timeTranslation T a p, timeTranslation T a q) := by
  apply ContinuousMap.ext
  intro t
  exact (reconstruction_timeLift T hT (translation a).toContinuousLinearMap p q t).symm

/-- Uniform-in-time spatial regularity follows from the actual two-field H¹ data. -/
theorem reconstruction_translation_contDiff (T : ℝ) (hT : 0 ≤ T)
    (p q : TimeLp T L2) {n : ℕ∞ω}
    (hp : ContDiff ℝ n (fun a : Space => timeTranslation T a p))
    (hq : ContDiff ℝ n (fun a : Space => timeTranslation T a q)) :
    ContDiff ℝ n (fun a : Space => pathTranslation T a (reconstruction T hT (p,q))) := by
  have heq : (fun a : Space => pathTranslation T a (reconstruction T hT (p,q))) =
      fun a : Space => reconstruction T hT (timeTranslation T a p, timeTranslation T a q) :=
    funext (fun a => pathTranslation_reconstruction T hT a p q)
  exact Eq.mpr (congrArg (fun g : Space → C(Icc (0 : ℝ) T, L2) => ContDiff ℝ n g) heq)
    (reconstruction_contDiff T hT (fun a : Space => timeTranslation T a p)
      (fun a : Space => timeTranslation T a q) hp hq)

/-- The true uniform-time norm of every spatial orbit derivative has only the
proved H¹ trace cost. -/
theorem reconstruction_translation_gevrey (T : ℝ) (hT : 0 < T)
    (p q : TimeLp T L2)
    (hp : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a p))
    (hq : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a q))
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (d : ℕ)
    (hbp : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b p) a‖ ≤ C*majorant R d n)
    (hbq : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b q) a‖ ≤ D*majorant R d n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space =>
      pathTranslation T b (reconstruction T hT.le (p,q))) a‖ ≤
        ((T⁻¹*Real.sqrt T)*C+(2*Real.sqrt T)*D)*majorant R d n := by
  have heq : (fun b : Space => pathTranslation T b (reconstruction T hT.le (p,q))) =
      fun b : Space => reconstruction T hT.le (timeTranslation T b p, timeTranslation T b q) :=
    funext (fun b => pathTranslation_reconstruction T hT.le b p q)
  exact (congrArg (fun g : Space → C(Icc (0 : ℝ) T, L2) => ‖iteratedFDeriv ℝ n g a‖) heq).trans_le
    (reconstruction_gevrey T hT (fun b : Space => timeTranslation T b p)
      (fun b : Space => timeTranslation T b q) hp hq R C D hR hC hD d hbp hbq n a)

/-- Time evaluation is a norm contraction on continuous ordinary-L² paths. -/
theorem evaluation_norm_le (T : ℝ) (t : Icc (0 : ℝ) T) :
    ‖(ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ) T, L2) →L[ℝ] L2)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro p
  simpa only [ContinuousMap.evalCLM_apply, one_mul] using p.norm_coe_le_norm t

/-- Every actual time value has a smooth ordinary spatial translation orbit. -/
theorem pathTranslation_evaluation_contDiff (T : ℝ)
    (p : C(Icc (0 : ℝ) T, L2)) {n : ℕ∞ω}
    (hp : ContDiff ℝ n (fun a : Space => pathTranslation T a p)) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ n (fun a : Space => translation a (p t)) := by
  change ContDiff ℝ n ((ContinuousMap.evalCLM ℝ t) ∘ (fun a : Space => pathTranslation T a p))
  exact ContDiff.comp (g := ContinuousMap.evalCLM ℝ t) (f := fun a : Space => pathTranslation T a p)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(Icc (0 : ℝ) T, L2)) (F := L2) (ContinuousMap.evalCLM ℝ t)) hp

/-- Time evaluation preserves every uniform spatial factorial bound without loss. -/
theorem pathTranslation_evaluation_gevrey (T : ℝ)
    (p : C(Icc (0 : ℝ) T, L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p))
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => pathTranslation T b p) a‖ ≤ C*majorant R d n)
    (t : Icc (0 : ℝ) T) (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => translation b (p t)) a‖ ≤ C*majorant R d n :=
  contraction_bound (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ) T, L2) →L[ℝ] L2)
    (evaluation_norm_le T t) (fun b : Space => pathTranslation T b p) hp R C hR hC d hb n a

end EulerMeanTimeContinuousTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine classical spatial words have exactly the strong L² word norms

Each derivative of the canonical smooth representative is identified with
the corresponding actual L² translation derivative. Consequently finite
Hq sums and external ordered-word sums transfer with constant one, including
uniform time evaluation. There is no tensor-to-word radius conversion.
-/

noncomputable section

namespace EulerMeanClassicalWordBounds

open MeasureTheory Set ContinuousLinearMap Finset EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanSmoothRepresentative EulerMeanTimeContinuousTranslation EulerParameterWordGevrey
  EulerGevrey
open scoped ContDiff

variable {ι : Type*}

/-- The actual strong L² spatial derivative for an ordered word. -/
def ordinaryWord (directions : ι → Space) (u : L2) {n : ℕ} (w : Fin n → ι) : L2 :=
  wordDerivative directions (fun a : Space => translation a u) w 0

@[simp] theorem ordinaryWord_zero (directions : ι → Space) (u : L2) (w : Fin 0 → ι) :
    ordinaryWord directions u w = u := by
  simp only [ordinaryWord, wordDerivative_zero, translation_zero]

/-- Adding a last direction is the genuine strong directional derivative. -/
theorem ordinaryWord_snoc (directions : ι → Space) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) (i : ι) :
    ordinaryWord directions u (Fin.snoc w i) =
      ordinaryWord directions (orbitDerivative u (directions i)) w := by
  have he : directional directions (fun a : Space => translation a u) i =
      fun a : Space => translation a (orbitDerivative u (directions i)) :=
    funext (fun a => (orbitDerivative_translation u hu (directions i) a).symm)
  unfold ordinaryWord
  rw [wordDerivative_snoc directions _ hu w i 0, he]

/-- The translated strong word is the same actual word at any base point. -/
theorem ordinaryWord_translation (directions : ι → Space) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) (a : Space) :
    translation a (ordinaryWord directions u w) =
      wordDerivative directions (fun b : Space => translation b u) w a := by
  induction n generalizing u with
  | zero => simp only [ordinaryWord_zero, wordDerivative_zero]
  | succ n ih =>
    have ho : ordinaryWord directions u w =
        ordinaryWord directions (orbitDerivative u (directions (w (Fin.last n)))) (Fin.init w) := by
      simpa only [Fin.snoc_init_self] using ordinaryWord_snoc directions u hu (Fin.init w) (w (Fin.last n))
    rw [ho, ih _ (orbitDerivative_smooth u hu _) (Fin.init w)]
    have he : directional directions (fun b : Space => translation b u) (w (Fin.last n)) =
        fun b : Space => translation b (orbitDerivative u (directions (w (Fin.last n)))) :=
      funext (fun b => (orbitDerivative_translation u hu _ b).symm)
    simpa only [Fin.snoc_init_self, he] using
      (wordDerivative_snoc directions (fun b : Space => translation b u) hu
        (Fin.init w) (w (Fin.last n)) a).symm

/-- Every strong word itself has the genuine smooth spatial orbit. -/
theorem ordinaryWord_smooth (directions : ι → Space) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) : SmoothOrbit (ordinaryWord directions u w) := by
  have he : (fun a : Space => translation a (ordinaryWord directions u w)) =
      wordDerivative directions (fun a : Space => translation a u) w :=
    funext (ordinaryWord_translation directions u hu w)
  change ContDiff ℝ ∞ _
  rw [he]
  exact wordDerivative_contDiff directions _ hu w

theorem representative_congr {u v : L2} (h : u = v) (hu : SmoothOrbit u) (hv : SmoothOrbit v) :
    representative u hu = representative v hv := by
  subst v
  rfl

/-- Pointwise equality between the actual classical derivative word and the
canonical representative of the corresponding genuine strong L² derivative. -/
theorem representative_word (directions : ι → Space) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) (x : Space) :
    wordDerivative directions (representative u hu) w x =
      representative (ordinaryWord directions u w) (ordinaryWord_smooth directions u hu w) x := by
  induction n generalizing u with
  | zero => simp only [wordDerivative_zero, ordinaryWord_zero]
  | succ n ih =>
    have ho : ordinaryWord directions u w =
        ordinaryWord directions (orbitDerivative u (directions (w (Fin.last n)))) (Fin.init w) := by
      simpa only [Fin.snoc_init_self] using ordinaryWord_snoc directions u hu (Fin.init w) (w (Fin.last n))
    have he : directional directions (representative u hu) (w (Fin.last n)) =
        representative (orbitDerivative u (directions (w (Fin.last n)))) (orbitDerivative_smooth u hu _) :=
      funext (fun y => fderiv_representative_apply u hu _ y)
    have hw : wordDerivative directions (representative u hu) w x =
        wordDerivative directions (directional directions (representative u hu) (w (Fin.last n))) (Fin.init w) x := by
      simpa only [Fin.snoc_init_self] using wordDerivative_snoc directions (representative u hu)
        (representative_smooth u hu) (Fin.init w) (w (Fin.last n)) x
    rw [hw, he, ih _ (orbitDerivative_smooth u hu _) (Fin.init w)]
    exact congrFun (representative_congr ho _ _).symm x

/-- No integrability of classical derivatives is assumed: it follows from
the solved field's genuine smooth L² orbit. -/
theorem ordinaryWord_ae (directions : ι → Space) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) :
    (ordinaryWord directions u w : Space → Space) =ᵐ[volume]
      wordDerivative directions (representative u hu) w :=
  (representative_ae _ (ordinaryWord_smooth directions u hu w)).trans
    (Filter.Eventually.of_forall (fun x => (representative_word directions u hu w x).symm))

theorem classicalWord_memLp (directions : ι → Space) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) :
    MemLp (wordDerivative directions (representative u hu) w) 2 (volume : Measure Space) :=
  (Lp.memLp (ordinaryWord directions u w)).ae_eq (ordinaryWord_ae directions u hu w)

/-- The L² class of the literal classical derivative of the smooth representative. -/
def classicalWordLp (directions : ι → Space) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) : L2 :=
  (classicalWord_memLp directions u hu w).toLp (wordDerivative directions (representative u hu) w)

@[simp] theorem classicalWordLp_eq (directions : ι → Space) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) :
    classicalWordLp directions u hu w = ordinaryWord directions u w := by
  apply Lp.ext
  exact (classicalWord_memLp directions u hu w).coeFn_toLp.trans
    (ordinaryWord_ae directions u hu w).symm

variable [Fintype ι]

/-- The finite sum definition of the actual classical Hq seminorms. -/
def classicalBaseSize (directions : ι → Space) (q : ℕ) (u : L2) (hu : SmoothOrbit u) : ℝ :=
  ∑ k ∈ range (q+1), ∑ w : Fin k → ι, ‖classicalWordLp directions u hu w‖

theorem classicalBaseSize_eq (directions : ι → Space) (q : ℕ) (u : L2) (hu : SmoothOrbit u) :
    classicalBaseSize directions q u hu = baseSize directions q (fun a : Space => translation a u) 0 := by
  simp only [classicalBaseSize, classicalWordLp_eq, ordinaryWord, baseSize, wordSum]

/-- Sum of actual classical Hq sizes of the external derivative fields.
`representative_word` identifies those fields with derivatives of the original representative. -/
def classicalBlockSize (directions : ι → Space) (q : ℕ) (u : L2) (hu : SmoothOrbit u) (n : ℕ) : ℝ :=
  ∑ w : Fin n → ι, classicalBaseSize directions q (ordinaryWord directions u w)
    (ordinaryWord_smooth directions u hu w)

/-- Exact identification with the blocks used by the genuine inverse estimate. -/
theorem classicalBlockSize_eq (directions : ι → Space) (q : ℕ) (u : L2) (hu : SmoothOrbit u) (n : ℕ) :
    classicalBlockSize directions q u hu n = block directions q (fun a : Space => translation a u) n 0 := by
  unfold classicalBlockSize block
  apply sum_congr rfl
  intro w _
  rw [classicalBaseSize_eq]
  exact congrArg (fun g : Space → L2 => baseSize directions q g 0)
    (funext (ordinaryWord_translation directions u hu w))

/-- Uniform time evaluation transfers all genuine classical Hq derivative
words with constant one, and without a radius change. -/
theorem path_classicalBlockSize_le (directions : ι → Space) (q : ℕ)
    (T : ℝ) (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p))
    (t : Icc (0 : ℝ) T) (n : ℕ) :
    classicalBlockSize directions q (p t) (pathTranslation_evaluation_contDiff T p hp t) n ≤
      block directions q (fun a : Space => pathTranslation T a p) n 0 := by
  rw [classicalBlockSize_eq]
  have h := block_comp_clm_le directions q
    (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ) T,L2) →L[ℝ] L2)
    (fun a : Space => pathTranslation T a p) hp n 0
  exact h.trans ((mul_le_mul_of_nonneg_right (evaluation_norm_le T t)
    (block_nonneg directions q (fun a : Space => pathTranslation T a p) n 0)).trans_eq (one_mul _))

end EulerMeanClassicalWordBounds
end
end EulerChunkUnit

section EulerChunkUnit

/-! Jointly continuous ordinary spatial representatives of continuous L² paths with smooth spatial orbits. -/

noncomputable section


namespace EulerMeanSmoothRepresentative

open Set MeasureTheory EulerSmoothLimit EulerMeanSolenoidal EulerMeanOrdinaryLift
  EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevPointEvaluation
  EulerMeanTimeContinuousTranslation
open scoped ContDiff

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Evaluation at time commutes with every actual spatial derivative tensor. -/
theorem path_orbit_tensor_evaluation (T : ℝ) (p : C(Icc (0 : ℝ) T, EulerMeanSolenoidal.L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p))
    (n : ℕ) (t : Icc (0 : ℝ) T) :
    iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a (p t)) 0 =
      (ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n (fun a : Space => pathTranslation T a p) 0) :=
  (ContinuousMap.evalCLM ℝ t).iteratedFDeriv_comp_left hp.contDiffAt ENat.LEInfty.out

/-- The finite Sobolev array is a continuous path, constructed from actual tensor evaluations.
No operator-norm continuity of the time-evaluation operators is needed. -/
theorem ordinarySobolev_path_continuous (T : ℝ) (p : C(Icc (0 : ℝ) T, EulerMeanSolenoidal.L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p)) (q : ℕ) :
    Continuous (fun t => ordinarySobolev q (p t) (pathTranslation_evaluation_contDiff T p hp t)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  change Continuous (fun t =>
    (ordinarySobolev q (p t) (pathTranslation_evaluation_contDiff T p hp t)).val w)
  simp_rw [ordinarySobolev_coordinate, path_orbit_tensor_evaluation T p hp]
  let K := iteratedFDeriv ℝ w.1.val (fun a : Space => pathTranslation T a p) 0 (coordinateTuple w.2)
  change Continuous (fun t => ordinaryLift (K t))
  exact ordinaryLift.continuous.comp K.continuous

/-- The reconstructed spatial field is jointly continuous in actual time and space. -/
theorem path_representative_joint_continuous (T : ℝ)
    (p : C(Icc (0 : ℝ) T, EulerMeanSolenoidal.L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p)) :
    Continuous (fun z : Icc (0 : ℝ) T × Space =>
      representative (p z.1) (pathTranslation_evaluation_contDiff T p hp z.1) z.2) := by
  have hc := ordinarySobolev_path_continuous T p hp 3
  have hpair : Continuous (fun z : Icc (0 : ℝ) T × Space =>
      (ordinarySobolev 3 (p z.1) (pathTranslation_evaluation_contDiff T p hp z.1),
        (z.2, (0 : AddCircle (1 : ℝ))))) :=
    (hc.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_const)
  have H := (EulerSobolevJointEvaluation.pointEvaluation_joint_continuous 1).comp hpair
  simpa only [Function.comp_def, pointEvaluation_ordinary] using H

theorem path_representative_smooth (T : ℝ)
    (p : C(Icc (0 : ℝ) T, EulerMeanSolenoidal.L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p)) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (representative (p t) (pathTranslation_evaluation_contDiff T p hp t)) :=
  representative_smooth _ _

theorem path_representative_ae (T : ℝ)
    (p : C(Icc (0 : ℝ) T, EulerMeanSolenoidal.L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p)) (t : Icc (0 : ℝ) T) :
    (p t : Space → Space) =ᵐ[volume]
      representative (p t) (pathTranslation_evaluation_contDiff T p hp t) :=
  representative_ae _ _

end EulerMeanSmoothRepresentative
end
end EulerChunkUnit

section EulerChunkUnit

/-! Dominated convergence in genuine L², also for Banach-valued representatives. -/

noncomputable section

namespace EulerLpConvergence

open MeasureTheory Filter
open scoped Topology ENNReal

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] (μ : Measure X)

theorem norm_sq_eq_integral (u : Lp V 2 μ) : ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (Lp.memLp u)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _)]
  rw [inv_eq_one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

/-- Domination of literal representatives controls convergence of their actual L² classes. -/
theorem tendsto_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (U : ι → Lp V 2 μ) (v : Lp V 2 μ) (F : ι → X → V) (g : X → V)
    (hU : ∀ i, U i =ᵐ[μ] F i) (hv : v =ᵐ[μ] g)
    (M : X → ℝ) (hM : MemLp M 2 μ)
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x - g x‖ ≤ M x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (g x))) :
    Tendsto U l (𝓝 v) := by
  let q : ι → X → ℝ := fun i x => ‖F i x-g x‖^2
  have hm (i : ι) : AEStronglyMeasurable (q i) μ := by
    exact (((Lp.aestronglyMeasurable (U i)).congr (hU i)).sub
      ((Lp.aestronglyMeasurable v).congr hv)).norm.pow 2
  have hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖q i x‖ ≤ M x ^ 2 := by
    filter_upwards [hbound] with i hi
    filter_upwards [hi] with x hx
    change ‖‖F i x-g x‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hi : Integrable (fun x => M x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hM.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun i => q i x) l (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with x hx
    simpa only [q, sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      ((hx.sub_const (g x)).norm.pow 2)
  have hI : Tendsto (fun i => ∫ x, q i x ∂μ) l (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun x => M x^2) (Eventually.of_forall hm) hb hi hl
  have he (i : ι) : ‖U i-v‖^2 = ∫ x, q i x ∂μ := by
    rw [norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U i) v, hU i, hv] with x hs hfx hgx
    simp only [Pi.sub_apply] at hs
    rw [hs, hfx, hgx]
  have hsq : Tendsto (fun i => ‖U i-v‖^2) l (𝓝 (0 : ℝ)) :=
    hI.congr' (Eventually.of_forall (fun i => (he i).symm))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hroot

end EulerLpConvergence
end
end EulerChunkUnit


