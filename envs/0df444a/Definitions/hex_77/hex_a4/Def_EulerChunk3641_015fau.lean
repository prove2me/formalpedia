-- Prove2me | Definitions.hex_77.hex_a4.Def_EulerChunk3641_015fau
-- name    : EulerChunk3641_015fau
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:10:22.414836+00:00
-- url     : https://prove2.me/theorems/77a4641a-c38f-503b-bc3f-9422e15ccb0b
-- title:
--   EulerChunk3641_015fau
-- statement:
--   EulerChunk3641_015fau is a chunk in the Euler development, the 015fa successor importing only the published Def_EulerChunk3641_015ebu module. It develops the next stage of the Euler packet/cylinder field argument, including the quantitative witness transfer estimates.

import Definitions.hex_98.hex_7e.Def_EulerChunk3641_015ebu
section EulerChunkUnit

/-!
# Exact word-norm invariance along a genuine isometric orbit

Every actual derivative word of a smooth linear-isometric orbit is the orbit
of its derivative at zero. Consequently its fixed-Sobolev word block is
independent of the translation parameter, with constant one and no radius
change. This applies equally to spatial L² and its time-function spaces.
-/

noncomputable section

namespace EulerIsometricAction

open ContinuousLinearMap Finset EulerParameterWordGevrey
open scoped ContDiff

variable {X E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (τ : X → E →ₗᵢ[ℝ] E) (hadd : ∀ a b u, τ a (τ b u) = τ (a+b) u)
  (hzero : ∀ u, τ 0 u = u)

def derivativeAtZero (u : E) (v : X) : E := fderiv ℝ (fun a => τ a u) 0 v

include hadd in
theorem derivativeAtZero_translation (u : E) (hu : ContDiff ℝ ∞ (fun a => τ a u)) (v a : X) :
    τ a (derivativeAtZero τ u v) = fderiv ℝ (fun b => τ b u) a v := by
  have h := hasFDerivAt_all τ hadd u (fderiv ℝ (fun b => τ b u) 0)
    ((hu.differentiable (by simp) (0 : X)).hasFDerivAt) a
  exact (congrArg (fun D : X →L[ℝ] E => D v) h.fderiv).symm

include hadd in
theorem derivativeAtZero_smooth (u : E) (hu : ContDiff ℝ ∞ (fun a => τ a u)) (v : X) :
    ContDiff ℝ ∞ (fun a => τ a (derivativeAtZero τ u v)) := by
  have he : (fun a => τ a (derivativeAtZero τ u v)) =
      fun a => fderiv ℝ (fun b => τ b u) a v :=
    funext (fun a => derivativeAtZero_translation τ hadd u hu v a)
  rw [he]
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

def wordAtZero (directions : ι → X) (u : E) {n : ℕ} (w : Fin n → ι) : E :=
  wordDerivative directions (fun a => τ a u) w 0

include hzero in
theorem wordAtZero_zero (directions : ι → X) (u : E) (w : Fin 0 → ι) :
    wordAtZero τ directions u w = u := by
  simp only [wordAtZero,wordDerivative_zero,hzero]

include hadd in
theorem wordAtZero_snoc (directions : ι → X) (u : E) (hu : ContDiff ℝ ∞ (fun a => τ a u))
    {n : ℕ} (w : Fin n → ι) (i : ι) :
    wordAtZero τ directions u (Fin.snoc w i) =
      wordAtZero τ directions (derivativeAtZero τ u (directions i)) w := by
  have he : directional directions (fun a => τ a u) i =
      fun a => τ a (derivativeAtZero τ u (directions i)) :=
    funext (fun a => (derivativeAtZero_translation τ hadd u hu (directions i) a).symm)
  unfold wordAtZero
  rw [wordDerivative_snoc directions _ hu w i 0,he]

include hadd hzero in
theorem wordAtZero_translation (directions : ι → X) (u : E) (hu : ContDiff ℝ ∞ (fun a => τ a u))
    {n : ℕ} (w : Fin n → ι) (a : X) :
    τ a (wordAtZero τ directions u w) = wordDerivative directions (fun b => τ b u) w a := by
  induction n generalizing u with
  | zero => simp only [wordAtZero_zero τ hzero,wordDerivative_zero]
  | succ n ih =>
    have hw : wordAtZero τ directions u w =
        wordAtZero τ directions (derivativeAtZero τ u (directions (w (Fin.last n)))) (Fin.init w) := by
      simpa only [Fin.snoc_init_self] using wordAtZero_snoc τ hadd directions u hu (Fin.init w) (w (Fin.last n))
    rw [hw,ih _ (derivativeAtZero_smooth τ hadd u hu _) (Fin.init w)]
    have he : directional directions (fun b => τ b u) (w (Fin.last n)) =
        fun b => τ b (derivativeAtZero τ u (directions (w (Fin.last n)))) :=
      funext (fun b => (derivativeAtZero_translation τ hadd u hu _ b).symm)
    simpa only [Fin.snoc_init_self,he] using
      (wordDerivative_snoc directions (fun b => τ b u) hu (Fin.init w) (w (Fin.last n)) a).symm

include hadd hzero in
theorem wordAtZero_smooth (directions : ι → X) (u : E) (hu : ContDiff ℝ ∞ (fun a => τ a u))
    {n : ℕ} (w : Fin n → ι) : ContDiff ℝ ∞ (fun a => τ a (wordAtZero τ directions u w)) := by
  have he : (fun a => τ a (wordAtZero τ directions u w)) =
      wordDerivative directions (fun b => τ b u) w :=
    funext (wordAtZero_translation τ hadd hzero directions u hu w)
  rw [he]
  exact wordDerivative_contDiff directions _ hu w

variable [Fintype ι]

include hadd hzero in
theorem wordSum_orbit_constant (directions : ι → X) (u : E) (hu : ContDiff ℝ ∞ (fun a => τ a u))
    (n : ℕ) (a : X) : wordSum directions (fun b => τ b u) n a =
      wordSum directions (fun b => τ b u) n 0 := by
  unfold wordSum
  apply sum_congr rfl
  intro w _
  rw [← wordAtZero_translation τ hadd hzero directions u hu w a]
  exact (τ a).norm_map (wordAtZero τ directions u w)

include hadd hzero in
theorem baseSize_orbit_constant (directions : ι → X) (q : ℕ) (u : E)
    (hu : ContDiff ℝ ∞ (fun a => τ a u)) (a : X) :
    baseSize directions q (fun b => τ b u) a = baseSize directions q (fun b => τ b u) 0 := by
  unfold baseSize
  apply sum_congr rfl
  intro k _
  exact wordSum_orbit_constant τ hadd hzero directions u hu k a

include hadd hzero in
theorem block_orbit_constant (directions : ι → X) (q : ℕ) (u : E)
    (hu : ContDiff ℝ ∞ (fun a => τ a u)) (n : ℕ) (a : X) :
    block directions q (fun b => τ b u) n a = block directions q (fun b => τ b u) n 0 := by
  unfold block
  apply sum_congr rfl
  intro w _
  have he : wordDerivative directions (fun b => τ b u) w =
      fun b => τ b (wordAtZero τ directions u w) :=
    (funext (wordAtZero_translation τ hadd hzero directions u hu w)).symm
  rw [he]
  exact baseSize_orbit_constant τ hadd hzero directions q _
    (wordAtZero_smooth τ hadd hzero directions u hu w) a

end EulerIsometricAction
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniform-time spatial word bounds imply the genuine Bochner word bounds. -/

noncomputable section

namespace EulerMeanTimeContinuousTranslation

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerTimeLp EulerParameterWordGevrey
open scoped ContDiff

theorem pathLpOperator_norm_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT : 0 ≤ T) : ‖pathLpOperator (E := E) T hT‖ ≤ Real.sqrt T := by
  have hm : (measureUnivNNReal (timeMeasure T) : ℝ) = T := by
    change (timeMeasure T univ).toReal = T
    simp only [timeMeasure, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal hT]
  apply opNorm_le_bound _ (Real.sqrt_nonneg T)
  intro f
  simpa only [pathLpOperator_apply, hm, ← Real.sqrt_eq_rpow] using pathLp_bound T hT f

theorem timeTranslation_pathLp (T : ℝ) (hT : 0 ≤ T) (a : Space)
    (p : C(Icc (0 : ℝ) T,L2)) :
    timeTranslation T a (pathLp T hT p) = pathLp T hT (pathTranslation T a p) :=
  pathLp_map T hT (translation a).toContinuousLinearMap p

/-- The genuine Bochner embedding commutes with all external spatial words. -/
theorem pathLp_block_le {ι : Type*} [Fintype ι] (directions : ι → Space) (q : ℕ)
    (T : ℝ) (hT : 0 ≤ T) (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p)) (n : ℕ) (x : Space) :
    block directions q (fun a : Space => timeTranslation T a (pathLp T hT p)) n x ≤
      Real.sqrt T*block directions q (fun a : Space => pathTranslation T a p) n x := by
  have he : (fun a : Space => timeTranslation T a (pathLp T hT p)) =
      (pathLpOperator T hT) ∘ (fun a : Space => pathTranslation T a p) :=
    funext (fun a => timeTranslation_pathLp T hT a p)
  have hb := block_comp_clm_le
    (E := C(Icc (0 : ℝ) T,L2)) (F := TimeLp T L2)
    directions q (pathLpOperator (E := L2) T hT)
    (fun a : Space => pathTranslation T a p) hp n x
  have hn : ‖pathLpOperator (E := L2) T hT‖ ≤ Real.sqrt T := pathLpOperator_norm_sqrt T hT
  exact (congrArg (fun f => block directions q f n x) he).trans_le
    (hb.trans (mul_le_mul_of_nonneg_right hn (block_nonneg directions q _ n x)))

end EulerMeanTimeContinuousTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact mixed-word invariance on cylinder L² and its time-function spaces. -/

noncomputable section

namespace EulerLpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap EulerLiftedGradientSpace
  EulerTimeLp EulerTimeLpBoundedMap EulerParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Path

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem pathTranslate_norm_map (a : LiftTangent) (f : C(K,CylinderL2 P V)) :
    ‖pathTranslate P a f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
    intro t
    change ‖translate P a (f t)‖ ≤ ‖f‖
    rw [LinearIsometry.norm_map]
    exact f.norm_coe_le_norm t
  · apply (ContinuousMap.norm_le _ (norm_nonneg (pathTranslate P a f))).2
    intro t
    rw [← (translate P a).norm_map (f t)]
    exact (pathTranslate P a f).norm_coe_le_norm t

def pathTranslateIsometry (a : LiftTangent) : C(K,CylinderL2 P V) →ₗᵢ[ℝ] C(K,CylinderL2 P V) where
  toLinearMap := (pathTranslate P a).toLinearMap
  norm_map' := pathTranslate_norm_map P a

theorem path_block_constant {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q : ℕ)
    (f : C(K,CylinderL2 P V)) (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f)) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => pathTranslate P b f) n a =
      block directions q (fun b => pathTranslate P b f) n 0 :=
  EulerIsometricAction.block_orbit_constant (X := LiftTangent)
    (E := C(K,CylinderL2 P V)) (ι := ι) (pathTranslateIsometry (K := K) (V := V) P)
    (fun a b u => pathTranslate_add P a b u) (fun u => pathTranslate_zero P u) directions q f hf n a

end Path

def timeTranslateIsometry (T : ℝ) (a : LiftTangent) :
    TimeLp T (CylinderL2 P V) →ₗᵢ[ℝ] TimeLp T (CylinderL2 P V) :=
  timeLiftIsometry T (translate P a)

theorem timeTranslateIsometry_add (T : ℝ) (a b : LiftTangent) (f : TimeLp T (CylinderL2 P V)) :
    timeTranslateIsometry P T a (timeTranslateIsometry P T b f) = timeTranslateIsometry P T (a+b) f := by
  apply Lp.ext
  filter_upwards [timeLift_ae T (translate P a).toContinuousLinearMap (timeTranslateIsometry P T b f),
    timeLift_ae T (translate P b).toContinuousLinearMap f,
    timeLift_ae T (translate P (a+b)).toContinuousLinearMap f] with t ha hb hab
  change timeTranslateIsometry P T a (timeTranslateIsometry P T b f) t = _ at ha
  change timeTranslateIsometry P T b f t = _ at hb
  change timeTranslateIsometry P T (a+b) f t = _ at hab
  rw [ha,hb,hab]
  exact translate_add P a b (f t)

theorem timeTranslateIsometry_zero (T : ℝ) (f : TimeLp T (CylinderL2 P V)) :
    timeTranslateIsometry P T 0 f = f := by
  apply Lp.ext
  filter_upwards [timeLift_ae T (translate P 0).toContinuousLinearMap f] with t ht
  change timeTranslateIsometry P T 0 f t = _ at ht
  rw [ht]
  exact translate_zero P (f t)

theorem time_block_constant {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q : ℕ)
    (T : ℝ) (f : TimeLp T (CylinderL2 P V))
    (hf : ContDiff ℝ ∞ (fun a => timeLift T (translate P a).toContinuousLinearMap f))
    (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => timeLift T (translate P b).toContinuousLinearMap f) n a =
      block directions q (fun b => timeLift T (translate P b).toContinuousLinearMap f) n 0 :=
  EulerIsometricAction.block_orbit_constant (X := LiftTangent)
    (E := TimeLp T (CylinderL2 P V)) (ι := ι) (timeTranslateIsometry (V := V) P T)
    (fun a b u => timeTranslateIsometry_add P T a b u)
    (fun u => timeTranslateIsometry_zero P T u) directions q f hf n a

theorem pathLp_orbit_contDiff (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T,CylinderL2 P V))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f)) :
    ContDiff ℝ ∞ (fun a => timeLift T (translate P a).toContinuousLinearMap (pathLp T hT f)) := by
  have he : (fun a => timeLift T (translate P a).toContinuousLinearMap (pathLp T hT f)) =
      (pathLpOperator T hT) ∘ (fun a => pathTranslate P a f) := by
    funext a
    convert (pathLp_timeLift T hT (translate P a).toContinuousLinearMap f).symm using 1
    rfl
  rw [he]
  exact (pathLpOperator (E := CylinderL2 P V) T hT).contDiff.comp hf

/-- The actual Ctime-to-time-L² inclusion preserves all mixed word blocks
with exactly the square-root time length factor. -/
theorem pathLp_block_le {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q : ℕ)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T,CylinderL2 P V))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f)) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => timeLift T (translate P b).toContinuousLinearMap (pathLp T hT f)) n a ≤
      Real.sqrt T*block directions q (fun b => pathTranslate P b f) n a := by
  have he : (fun b => timeLift T (translate P b).toContinuousLinearMap (pathLp T hT f)) =
      (pathLpOperator T hT) ∘ (fun b => pathTranslate P b f) := by
    funext b
    convert (pathLp_timeLift T hT (translate P b).toContinuousLinearMap f).symm using 1
    rfl
  rw [he]
  exact (block_comp_clm_le directions q (pathLpOperator (E := CylinderL2 P V) T hT) _ hf n a).trans
    (mul_le_mul_of_nonneg_right
      (EulerMeanTimeContinuousTranslation.pathLpOperator_norm_sqrt T hT)
      (block_nonneg directions q _ n a))

end EulerLpCylinderTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual mixed coefficient jets in the uniform-time L² operator norm. -/

noncomputable section

namespace EulerLpCylinderRectangular

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerMeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)] {E F K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P F) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P F) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance
private local instance : NormedAddCommGroup C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance
private local instance : NormedSpace ℝ C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance

def mixedOperatorPath (A : C(K,Space →ᵇ E →L[ℝ] F)) (a : LiftTangent) :
    C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F) := fullPathMap P (translateCoefficientPath A a.1)

theorem mixedOperatorPath_contDiff (A : C(K,Space →ᵇ E →L[ℝ] F))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) :
    ContDiff ℝ ∞ (mixedOperatorPath P A) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K,Space →ᵇ E →L[ℝ] F)) (F := C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F))
    (fullPathMap P)).comp (hA.comp (ContinuousLinearMap.fst ℝ Space ℝ).contDiff)

theorem mixedOperatorPath_bound (A : C(K,Space →ᵇ E →L[ℝ] F))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) a‖ ≤ C) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (mixedOperatorPath P A) a‖ ≤ C := by
  let f := translateCoefficientPath A
  have hright : ‖iteratedFDeriv ℝ n (f ∘ ContinuousLinearMap.fst ℝ Space ℝ) a‖ ≤ C := by
    rw [(ContinuousLinearMap.fst ℝ Space ℝ).iteratedFDeriv_comp_right hA a ENat.LEInfty.out]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    calc
      _ ≤ ‖iteratedFDeriv ℝ n f a.1‖ * ∏ _i : Fin n, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun _ _ => ContinuousLinearMap.norm_fst_le ℝ Space ℝ)
      _ ≤ C := by simpa only [Finset.prod_const_one,mul_one] using hb a.1
  have hleft := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := LiftTangent)
    (F := C(K,Space →ᵇ E →L[ℝ] F)) (G := C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F))
    (fullPathMap P) ((hA.comp (ContinuousLinearMap.fst ℝ Space ℝ).contDiff).contDiffAt (x := a))
    (n := n) ENat.LEInfty.out
  exact hleft.trans ((mul_le_mul_of_nonneg_right (fullPathMap_norm P)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hright))

end EulerLpCylinderRectangular
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Factorial coefficient estimates for the actual transverse form

The coefficient constants below are polynomial in the frame bounds and the
interval length. They control genuine Fréchet derivatives of the concrete
fixed-space operator and forcing, without a packaged jet or recurrence input.
-/

noncomputable section

open scoped ContDiff

namespace EulerTransverseCoefficientGevrey

open Set ContinuousLinearMap InnerProductSpace EulerTimeLp
  EulerTerminalTimePrimitive EulerVolterraConvolution EulerTimeH1OperatorProduct
  EulerTimeH1FrameTransport EulerTimeLpCoefficientMap EulerTimeLpCoefficientGevrey
  EulerOperatorGevreyCalculus EulerGevrey EulerTransverseVariationalInverse
  EulerTransverseGramInverse EulerTransverseFixedSpaceInverse
  EulerTransverseParameterRegularity

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The polynomial coefficient cost of taking a physical derivative. -/
def derivativeCost (T C₀ C₁ : ℝ) : ℝ := T*C₁+C₀

/-- The polynomial coefficient cost of the transported variational form. -/
def formCost (T C₀ C₁ CH : ℝ) : ℝ :=
  9 * (derivativeCost T C₀ C₁)^2 * (1 + T^2*CH)

/-- The polynomial cost of the actual weak forcing term. -/
def forcingCost (T C₀ C₁ : ℝ) : ℝ := 3 * (T * derivativeCost T C₀ C₁)

omit [CompleteSpace U] [CompleteSpace E] in
/-- Every actual derivative of the fixed kinetic map has the same factorial bound. -/
theorem fixedFrameDerivative_bound (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (R C₀ C₁ : ℝ) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant R 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => fixedFrameDerivative T hT (Q y) (Q₁ y)) x‖ ≤
      derivativeCost T C₀ C₁ * majorant R 0 n := by
  have hb := clm_comp_const_right_bound
    (fun y => productDerivative T hT (Q y) (Q₁ y))
    (zeroTraceDerivatives (U := U) T hT).subtypeL
    (contDiff_productDerivative T hT Q Q₁ hQ hQ₁)
    R (derivativeCost T C₀ C₁) hR (by unfold derivativeCost; positivity) 0
    (productDerivative_bound T hT Q Q₁ hQ hQ₁ R C₀ C₁ hR hC₀ hC₁ 0 hbQ hbQ₁) n x
  apply hb.trans
  have hN : ‖(zeroTraceDerivatives (U := U) T hT).subtypeL‖ * derivativeCost T C₀ C₁ ≤
      derivativeCost T C₀ C₁ := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (zeroTraceDerivatives (U := U) T hT).norm_subtypeL_le
      (show 0 ≤ derivativeCost T C₀ C₁ by unfold derivativeCost; positivity))
  exact mul_le_mul_of_nonneg_right
    hN (majorant_nonneg R hR 0 n)

omit [CompleteSpace U] [CompleteSpace E] in
/-- Terminal integration adds only the interval-length factor. -/
theorem fixedFramePrimitive_bound (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (R C₀ C₁ : ℝ) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant R 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => fixedFramePrimitive T hT (Q y) (Q₁ y)) x‖ ≤
      (T * derivativeCost T C₀ C₁) * majorant R 0 n := by
  have hb := clm_comp_const_left_bound (primitiveTimeLp (E := E) T hT)
    (fun y => fixedFrameDerivative T hT (Q y) (Q₁ y))
    (contDiff_fixedFrameDerivative T hT Q Q₁ hQ hQ₁)
    R (derivativeCost T C₀ C₁) hR (by unfold derivativeCost; positivity) 0
    (fixedFrameDerivative_bound T hT Q Q₁ hQ hQ₁ R C₀ C₁ hR hC₀ hC₁ hbQ hbQ₁) n x
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (primitive_norm_le_time (E := E) T hT)
      (by unfold derivativeCost; positivity)) (majorant_nonneg R hR 0 n))

/-- The physical Dirichlet form has the coefficient-only factorial bound. -/
theorem dirichletOperator_bound (T : ℝ) (hT : 0 ≤ T)
    (H : P → C(Icc (0 : ℝ) T, E →L[ℝ] E)) (hH : ContDiff ℝ ∞ H)
    (R CH : ℝ) (hR : 0 ≤ R) (hCH : 0 ≤ CH)
    (hbH : ∀ n x, ‖iteratedFDeriv ℝ n H x‖ ≤ CH * majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => dirichletOperator (primitiveTimeLp T hT)
      (timeMultiplier T hT (H y))) x‖ ≤ (1+T^2*CH) * majorant R 0 n := by
  let J : TimeLp T E →L[ℝ] TimeLp T E := primitiveTimeLp T hT
  have hJ : ‖J‖ ≤ T := primitive_norm_le_time (E := E) T hT
  have hright (k : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ k (fun z => (timeMultiplier T hT (H z)).comp J) y‖ ≤
      (T*CH) * majorant R 0 k := by
    exact (clm_comp_const_right_bound _ J (contDiff_timeMultiplier T hT H hH)
      R CH hR hCH 0 (timeMultiplier_bound T hT H hH R CH hR hCH 0 hbH) k y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ hCH) (majorant_nonneg R hR 0 k))
  have hpotential (k : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ k (fun z => J.adjoint.comp ((timeMultiplier T hT (H z)).comp J)) y‖ ≤
      (T^2*CH) * majorant R 0 k := by
    have hp := clm_comp_const_left_bound J.adjoint _
      ((contDiff_timeMultiplier T hT H hH).clm_comp contDiff_const)
      R (T*CH) hR (mul_nonneg hT hCH) 0 hright k y
    rw [LinearIsometryEquiv.norm_map] at hp
    apply hp.trans
    have h := mul_le_mul_of_nonneg_right hJ (mul_nonneg hT hCH)
    convert mul_le_mul_of_nonneg_right h (majorant_nonneg R hR 0 k) using 1
    ring
  exact sub_bound (fun _ : P => ContinuousLinearMap.id ℝ (TimeLp T E))
    (fun y => J.adjoint.comp ((timeMultiplier T hT (H y)).comp J))
    contDiff_const (contDiff_const.clm_comp ((contDiff_timeMultiplier T hT H hH).clm_comp contDiff_const))
    R 1 (T^2*CH) 0 (const_bound _ R 1 hR norm_id_le) hpotential n x

/-- Factorial control of the concrete fixed-space operator follows from the prescribed paths. -/
theorem fixedFrameOperator_bound (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (H : P → C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁) (hH : ContDiff ℝ ∞ H)
    (R C₀ C₁ CH : ℝ) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant R 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant R 0 n)
    (hbH : ∀ n x, ‖iteratedFDeriv ℝ n H x‖ ≤ CH * majorant R 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => fixedFrameOperator T hT (Q y) (Q₁ y) (H y)) x‖ ≤
      formCost T C₀ C₁ CH * majorant R 0 n := by
  let D := fun y => fixedFrameDerivative T hT (Q y) (Q₁ y)
  let A := fun y => dirichletOperator (primitiveTimeLp T hT) (timeMultiplier T hT (H y))
  have hD : ContDiff ℝ ∞ D := contDiff_fixedFrameDerivative T hT Q Q₁ hQ hQ₁
  have hA : ContDiff ℝ ∞ A := contDiff_const.sub
    (contDiff_const.clm_comp ((contDiff_timeMultiplier T hT H hH).clm_comp contDiff_const))
  have hd0 : 0 ≤ derivativeCost T C₀ C₁ := by unfold derivativeCost; positivity
  have ha0 : 0 ≤ 1+T^2*CH := by positivity
  have hbD := fixedFrameDerivative_bound T hT Q Q₁ hQ hQ₁ R C₀ C₁ hR hC₀ hC₁ hbQ hbQ₁
  have hbA := dirichletOperator_bound T hT H hH R CH hR hCH hbH
  have hAD := clm_comp_bound A D hA hD R (1+T^2*CH) (derivativeCost T C₀ C₁)
    hR ha0 hd0 0 0 hbA hbD
  have h := clm_comp_bound (fun y => (D y).adjoint) (fun y => (A y).comp (D y))
    (contDiff_adjoint hD)
    (hA.clm_comp hD) R (derivativeCost T C₀ C₁) (3*(1+T^2*CH)*derivativeCost T C₀ C₁)
    hR hd0 (by positivity) 0 0 (adjoint_bound D hD R _ hR hd0 0 hbD) hAD n x
  have he : 3 * derivativeCost T C₀ C₁ * (3*(1+T^2*CH)*derivativeCost T C₀ C₁) =
      formCost T C₀ C₁ CH := by unfold formCost; ring
  simp only [Nat.add_zero, he] at h
  convert h using 1
  rfl

/-- The genuine weak right side has the input shift with a fixed polynomial cost. -/
theorem fixedForcing_bound (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (R C₀ C₁ : ℝ) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant R 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant R 0 n)
    (f : P → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hbf : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n
      (fun y => (-(fixedFramePrimitive T hT (Q y) (Q₁ y)).adjoint) (f y)) x‖ ≤
      forcingCost T C₀ C₁ * majorant R d n := by
  let Z := fun y => fixedFramePrimitive T hT (Q y) (Q₁ y)
  have hZ : ContDiff ℝ ∞ Z := contDiff_fixedFramePrimitive T hT Q Q₁ hQ hQ₁
  have hZT : ContDiff ℝ ∞ (fun y => (Z y).adjoint) :=
    contDiff_adjoint hZ
  have hC : 0 ≤ T * derivativeCost T C₀ C₁ := by unfold derivativeCost; positivity
  have hbound := adjoint_bound Z hZ R (T * derivativeCost T C₀ C₁) hR hC 0
    (fixedFramePrimitive_bound T hT Q Q₁ hQ hQ₁ R C₀ C₁ hR hC₀ hC₁ hbQ hbQ₁)
  have hp (k : ℕ) (y : P) := clm_apply_bound (fun z => -(Z z).adjoint) f
    hZT.neg hf R (T * derivativeCost T C₀ C₁) 1 hR hC zero_le_one 0 d
    (neg_bound (fun z => (Z z).adjoint) R _ 0 hbound)
    (by simpa only [one_mul] using hbf) k y
  simpa only [forcingCost, mul_one, Nat.zero_add] using hp n x

end EulerTransverseCoefficientGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Uniform factorial estimates for the constructed transverse inverse

Every constant is an explicit polynomial in the interval length, frame
bounds, potential bound, and reciprocal frame lower bound. The same radius
works at every derivative order and input shift. The recurrence is derived
from the actual inverse equation, not assumed for an abstract jet.
-/

noncomputable section

open scoped ContDiff

namespace EulerTransverseGevreyInverse

open Set InnerProductSpace ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive
  EulerTimeH1FrameTransport EulerTransverseFixedSpaceInverse
  EulerTransverseParameterRegularity EulerTransverseCoefficientGevrey
  EulerHilbertCoerciveGevrey EulerOperatorGevreyCalculus EulerGevrey
  EulerCoerciveProjection EulerTransverseGramInverse EulerTransverseCoordinateRegularity
  EulerTransverseVariationalInverse EulerVolterraConvolution EulerTimeLpCoefficientMap
  EulerTimeLpCoefficientGevrey

/-- Uniform polynomial bound for the inverse frame transport. -/
def transportCeiling (T C₀ C₁ c : ℝ) : ℝ :=
  1 + ((2*(c⁻¹)^2*C₀^2*C₁ + c⁻¹*C₁)*T + c⁻¹*C₀)

/-- Uniform polynomial bound for the inverse of the transported form. -/
def inverseCost (T C₀ C₁ c : ℝ) : ℝ := 2 * (transportCeiling T C₀ C₁ c)^2

/-- One polynomial top constant handles both coefficient and forcing amplitudes. -/
def solveCost (T C₀ C₁ CH c : ℝ) : ℝ :=
  1 + inverseCost T C₀ C₁ c * (formCost T C₀ C₁ CH + forcingCost T C₀ C₁ + 1)

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace U] [CompleteSpace E] in
/-- The explicit fixed-space coercivity gives the promised polynomial inverse bound. -/
theorem fixedCoercivity_inv_le (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (C₀ C₁ : ℝ)
    (hQ : ‖Q‖ ≤ C₀) (hQ₁ : ‖Q₁‖ ≤ C₁) :
    (fixedCoercivity T Q Q₁ c)⁻¹ ≤ inverseCost T C₀ C₁ c := by
  have ht : transportCost T Q Q₁ c ≤ transportCeiling T C₀ C₁ c := by
    unfold transportCost transportCeiling
    gcongr
  have ht0 := (transportCost_pos T hT Q Q₁ c hc).le
  have he : (fixedCoercivity T Q Q₁ c)⁻¹ = 2*(transportCost T Q Q₁ c)^2 := by
    simp only [fixedCoercivity, div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv]
  rw [he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht 2) (by norm_num)

/-- The top constant is at least one for all nonnegative coefficient bounds. -/
theorem solveCost_one_le (T C₀ C₁ CH c : ℝ)
    (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) :
    1 ≤ solveCost T C₀ C₁ CH c := by
  unfold solveCost
  have h : 0 ≤ inverseCost T C₀ C₁ c *
      (formCost T C₀ C₁ CH + forcingCost T C₀ C₁ + 1) := by
    unfold inverseCost formCost forcingCost derivativeCost
    positivity
  linarith

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : P → C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ x t v, c * ‖v‖^2 ≤ ‖Q x t v‖^2)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (EulerVolterraConvolution.extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K)
  (hPotential : ∀ x t v, ⟪H x t v, v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2) ≤ 1/2)
  (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁) (hH : ContDiff ℝ ∞ H)
  (Rc C₀ C₁ CH : ℝ) (hRc : 0 ≤ Rc)
  (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant Rc 0 n)
  (hbH : ∀ n x, ‖iteratedFDeriv ℝ n H x‖ ≤ CH * majorant Rc 0 n)

include hQ hQ₁ hH hRc hC₀ hC₁ hCH hbQ hbQ₁ hbH in
/-- The actual zero-endpoint coordinate solve has a single-shift factorial
bound with a radius uniform in the derivative order and input shift. -/
theorem fixedFrameSolution_gevrey
    (R : ℝ) (hR : 2 * solveCost T C₀ C₁ CH c * (Rc+1) ≤ R)
    (f : P → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hbf : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y =>
      fixedFrameSolver T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
        K hK (hPotential y) hsmall (f y)) x‖ ≤ majorant R (d+1) n := by
  let A := fun y => fixedFrameOperator T hT (Q y) (Q₁ y) (H y)
  let δ := fun y => fixedCoercivity T (Q y) (Q₁ y) c
  let rhs := fun y => (-(fixedFramePrimitive T hT (Q y) (Q₁ y)).adjoint) (f y)
  have hδ : ∀ y, 0 < δ y := fun y => fixedCoercivity_pos T hT (Q y) (Q₁ y) c hc
  have hAco : ∀ y v, δ y * ‖v‖^2 ≤ ⟪A y v, v⟫_ℝ := fun y =>
    fixedFrameOperator_coercive T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall
  have hAreg : ContDiff ℝ ∞ A := contDiff_fixedFrameOperator T hT Q Q₁ H hQ hQ₁ hH
  have hrhs : ContDiff ℝ ∞ rhs :=
    (contDiff_adjoint (contDiff_fixedFramePrimitive T hT Q Q₁ hQ hQ₁)).neg.clm_apply hf
  have hM := solveCost_one_le T C₀ C₁ CH c hT hC₀ hC₁ hCH
  have hR0 : 0 ≤ R := by nlinarith
  have hRcR : Rc ≤ R := by nlinarith
  have hCR : 0 ≤ formCost T C₀ C₁ CH := by unfold formCost; positivity
  have hFR : 0 ≤ forcingCost T C₀ C₁ := by unfold forcingCost derivativeCost; positivity
  have hI : 0 ≤ inverseCost T C₀ C₁ c := by unfold inverseCost; positivity
  have hMC : inverseCost T C₀ C₁ c * formCost T C₀ C₁ CH ≤ solveCost T C₀ C₁ CH c := by
    unfold solveCost
    nlinarith
  have hMF : inverseCost T C₀ C₁ c * forcingCost T C₀ C₁ ≤ solveCost T C₀ C₁ CH c := by
    unfold solveCost
    nlinarith
  have hinv (y : P) : (δ y)⁻¹ ≤ inverseCost T C₀ C₁ c := by
    apply fixedCoercivity_inv_le T hT (Q y) (Q₁ y) c hc C₀ C₁
    · simpa only [norm_iteratedFDeriv_zero, majorant, Nat.add_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using hbQ 0 y
    · simpa only [norm_iteratedFDeriv_zero, majorant, Nat.add_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using hbQ₁ 0 y
  have hbA (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ (j+1) A y‖ ≤
      formCost T C₀ C₁ CH * (Rc^(j+1) * ((j+1).factorial : ℝ)^2) := by
    simpa only [majorant, Nat.add_zero] using
      fixedFrameOperator_bound T hT Q Q₁ H hQ hQ₁ hH Rc C₀ C₁ CH hRc hC₀ hC₁ hCH
        hbQ hbQ₁ hbH (j+1) y
  have hbQR (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q y‖ ≤ C₀*majorant R 0 j :=
    (hbQ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc R hRc hRcR 0 j) hC₀)
  have hbQ₁R (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q₁ y‖ ≤ C₁*majorant R 0 j :=
    (hbQ₁ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc R hRc hRcR 0 j) hC₁)
  have hbrhs := fixedForcing_bound T hT Q Q₁ hQ hQ₁ R C₀ C₁ hR0 hC₀ hC₁ hbQR hbQ₁R
    f hf d hbf
  exact coerciveSolution_gevrey_amplitudes A δ hδ hAco rhs hAreg hrhs
    (inverseCost T C₀ C₁ c) (formCost T C₀ C₁ CH) (forcingCost T C₀ C₁)
    (solveCost T C₀ C₁ CH c) Rc R hCR hFR hM hMC hMF hRc hR hinv hbA d hbrhs n x

include hd hQ hQ₁ hH hRc hC₀ hC₁ hCH hbQ hbQ₁ hbH in
/-- The factorial estimate applies to the recovered coordinate derivative of
the original physical transverse solver. -/
theorem transverseCoordinates_gevrey
    (m : P → Icc (0 : ℝ) T → E)
    (hTangent : ∀ y t v, ⟪m y t, Q y t v⟫_ℝ = 0)
    (hRange : ∀ y t η, ⟪m y t, η⟫_ℝ = 0 → ∃ v : U, Q y t v = η)
    (R : ℝ) (hR : 2 * solveCost T C₀ C₁ CH c * (Rc+1) ≤ R)
    (f : P → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hbf : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => coordinateDerivative T hT (Q y) (Q₁ y) c hc (hLower y)
      (transverseSolver T hT (m y) (H y) K hK (hPotential y) hsmall (f y) : TimeLp T E)) x‖ ≤
      majorant R (d+1) n := by
  let v := fun y => fixedFrameSolver T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (f y)
  have hv : ContDiff ℝ ∞ v :=
    contDiff_fixedFrameSolution T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH f hf
  have hb (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j v y‖ ≤ majorant R (d+1) j :=
    fixedFrameSolution_gevrey T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
      hQ hQ₁ hH Rc C₀ C₁ CH hRc hC₀ hC₁ hCH hbQ hbQ₁ hbH R hR f hf d hbf j y
  have heq : (fun y => coordinateDerivative T hT (Q y) (Q₁ y) c hc (hLower y)
      (transverseSolver T hT (m y) (H y) K hK (hPotential y) hsmall (f y) : TimeLp T E)) =
      fun y => (v y : TimeLp T U) := by
    funext y
    have he := fixedFrameSolver_eq_transverse T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (m y) (hTangent y) (hRange y) (f y)
    exact (congrArg (fun z : zeroTraceDerivatives (U := U) T hT => (z : TimeLp T U)) he).symm
  rw [heq]
  have hM := solveCost_one_le T C₀ C₁ CH c hT hC₀ hC₁ hCH
  have hR0 : 0 ≤ R := by nlinarith
  have hout := contraction_bound (zeroTraceDerivatives (U := U) T hT).subtypeL
    (zeroTraceDerivatives (U := U) T hT).norm_subtypeL_le v hv R 1 hR0 zero_le_one (d+1)
    (by simpa only [one_mul] using hb) n x
  simp only [one_mul] at hout
  convert hout using 1
  rfl

include hd hQ hQ₁ hH hRc hC₀ hC₁ hCH hbQ hbQ₁ hbH in
/-- The actual physical transverse velocity has the same factorial shift,
with only the fixed coefficient multiplication constant. -/
theorem transverseVelocity_gevrey
    (m : P → Icc (0 : ℝ) T → E)
    (hTangent : ∀ y t v, ⟪m y t, Q y t v⟫_ℝ = 0)
    (hRange : ∀ y t η, ⟪m y t, η⟫_ℝ = 0 → ∃ v : U, Q y t v = η)
    (R : ℝ) (hR : 2 * solveCost T C₀ C₁ CH c * (Rc+1) ≤ R)
    (f : P → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hbf : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => timeMultiplier T hT (Q y)
      (coordinateDerivative T hT (Q y) (Q₁ y) c hc (hLower y)
        (transverseSolver T hT (m y) (H y) K hK (hPotential y) hsmall (f y) : TimeLp T E))) x‖ ≤
      (3*C₀) * majorant R (d+1) n := by
  let v := fun y => coordinateDerivative T hT (Q y) (Q₁ y) c hc (hLower y)
    (transverseSolver T hT (m y) (H y) K hK (hPotential y) hsmall (f y) : TimeLp T E)
  have hv : ContDiff ℝ ∞ v := contDiff_transverse_coordinates T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall m hTangent hRange hQ hQ₁ hH f hf
  have hb := transverseCoordinates_gevrey T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
    hQ hQ₁ hH Rc C₀ C₁ CH hRc hC₀ hC₁ hCH hbQ hbQ₁ hbH m hTangent hRange R hR f hf d hbf
  have hM := solveCost_one_le T C₀ C₁ CH c hT hC₀ hC₁ hCH
  have hR0 : 0 ≤ R := by nlinarith
  have hRcR : Rc ≤ R := by nlinarith
  have hbQR (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j Q y‖ ≤ C₀*majorant R 0 j :=
    (hbQ j y).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc R hRc hRcR 0 j) hC₀)
  have h := clm_apply_bound (fun y => timeMultiplier T hT (Q y)) v
    (contDiff_timeMultiplier T hT Q hQ) hv R C₀ 1 hR0 hC₀ zero_le_one 0 (d+1)
    (timeMultiplier_bound T hT Q hQ R C₀ hR0 hC₀ 0 hbQR)
    (by simpa only [one_mul] using hb) n x
  simpa only [mul_one, Nat.zero_add] using h

end EulerTransverseGevreyInverse
end
end EulerChunkUnit


