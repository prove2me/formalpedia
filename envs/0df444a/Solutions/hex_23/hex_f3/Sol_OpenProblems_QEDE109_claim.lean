-- Prove2me | solution 1 for OpenProblems.QEDE109.claim
-- status  : ACCEPTED   (disprove)
-- author  : @FormallyCorrect
-- created : 2026-12-03T15:32:34.663005+00:00
-- url     : https://prove2.me/submissions/be1f8d2c-95bc-4346-80aa-119ccaad70a9

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Contracting
import Definitions.hex_8d.hex_92.Def_QED_E109_counterexample_lemmas

section
-- source module QED.E109.CoreSplitting

/-!
# The nearby core operator and its invariant splitting

The linearized profile operator has explicit amplitude, dilation, and translation modes.
A stable power perturbation estimate and an invariant graph separate its amplitude direction.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators BoundedContinuousFunction Topology

namespace QED.E109

/-- The positive profile power times a bounded relative perturbation. -/
def relativeProfileSource (p : ℝ) (P : ProfileData) (q : Core) (y : E3) : ℝ :=
  profileValue P y ^ p * q y

/-- The source of the relative operator is continuous. -/
theorem relativeProfileSource_continuous (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (q : Core) :
    Continuous (relativeProfileSource p P q) := by
  have hp : 0 ≤ p := by linarith [hP.exponent_gt_three]
  exact ((Real.continuous_rpow_const hp).comp hP.contDiff.continuous).mul q.continuous

/-- A bounded perturbation preserves integrability of the positive profile power. -/
theorem relativeProfileSource_integrable (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (q : Core) :
    Integrable (relativeProfileSource p P q) := by
  refine (hP.integrable.mul_const ‖q‖).mono'
    (relativeProfileSource_continuous p P hP q).aestronglyMeasurable
    (Filter.Eventually.of_forall ?_)
  intro y
  change ‖profileValue P y ^ p * q y‖ ≤ profileValue P y ^ p * ‖q‖
  have hp := Real.rpow_nonneg (hP.positive y).le p
  rw [norm_mul, Real.norm_eq_abs (profileValue P y ^ p), abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (q.norm_coe_le_norm y) hp

/-- Newtonian integration is additive for continuous integrable sources. -/
theorem coreSplitting_newton_add {f g : E3 → ℝ} (hf : Continuous f)
    (hfi : Integrable f) (hg : Continuous g) (hgi : Integrable g) (x : E3) :
    newton (fun y => f y + g y) x = newton f x + newton g x := by
  unfold newton
  simp only [mul_add]
  exact integral_add (newton_integrable hf hfi x).1 (newton_integrable hg hgi x).1

/-- Constant multiplication commutes with the Newtonian integral. -/
theorem coreSplitting_newton_const_mul (c : ℝ) (f : E3 → ℝ) (x : E3) :
    newton (fun y => c * f y) x = c * newton f x := by
  unfold newton
  have h : (fun y => kernel (x - y) * (c * f y)) =
      fun y => c * (kernel (x - y) * f y) := by
    funext y
    ring
  rw [h, integral_const_mul]

/-- A positive physical profile has a positive bubble-relative coordinate. -/
theorem profileCore_pos (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
    (x : E3) : 0 < P.core x := by
  have hp := hP.positive x
  change 0 < criticalBubble x * P.core x at hp
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (criticalBubble_pos x).le hn)) hp

/-- An inverse-radius bound implies boundedness of the bubble-relative quotient. -/
theorem coreSplitting_quotient_bounded {f : E3 → ℝ} (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ M / (1 + ‖x‖)) :
    ∃ C : ℝ, ∀ x y : E3, dist (f x / criticalBubble x) (f y / criticalBubble y) ≤ C := by
  let b : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨2 * (M / b), BoundedContinuousFunction.dist_le_two_norm' ?_⟩
  intro x
  have hw : 0 < 1 + ‖x‖ := by positivity
  have hB : b / (1 + ‖x‖) ≤ criticalBubble x := (criticalBubble_bounds x).1
  calc
    ‖f x / criticalBubble x‖ = ‖f x‖ / criticalBubble x := by
      rw [norm_div, Real.norm_eq_abs (criticalBubble x), abs_of_pos (criticalBubble_pos x)]
    _ ≤ (M / (1 + ‖x‖)) / criticalBubble x :=
      div_le_div_of_nonneg_right (hf x) (criticalBubble_pos x).le
    _ ≤ (M / (1 + ‖x‖)) / (b / (1 + ‖x‖)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hB
    _ = M / b := by field_simp [hw.ne', hb.ne']

/-- The linearized profile operator in coordinates relative to the profile itself. -/
def relativeCoreValue (p : ℝ) (P : ProfileData) (q : Core) (x : E3) : ℝ :=
  p * P.ratio ^ alpha p *
    newton (fun y => profileValue P y ^ (p - 1) * (profileValue P y * q y))
      (P.ratio • x) / profileValue P x

/-- Positivity combines the two profile powers in the relative Newton operator. -/
theorem relativeCoreValue_eq (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
    (q : Core) (x : E3) :
    relativeCoreValue p P q x =
      p * P.ratio ^ alpha p * newton (relativeProfileSource p P q) (P.ratio • x) /
        profileValue P x := by
  unfold relativeCoreValue
  have he : (fun y => profileValue P y ^ (p - 1) * (profileValue P y * q y)) =
      relativeProfileSource p P q := by
    funext y
    unfold relativeProfileSource
    rw [← mul_assoc, ← Real.rpow_add_one (hP.positive y).ne', sub_add_cancel]
  rw [he]

/-- The relative linearized profile operator preserves continuity. -/
theorem relativeCoreValue_continuous (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (q : Core) :
    Continuous (relativeCoreValue p P q) := by
  change Continuous (fun x => relativeCoreValue p P q x)
  simp_rw [relativeCoreValue_eq p P hP]
  have hN := (newton_contDiff_one
    (relativeProfileSource_continuous p P hP q)
    (relativeProfileSource_integrable p P hP q)).continuous
  have hscale : Continuous (fun x : E3 => P.ratio • x) :=
    (continuous_id : Continuous (fun x : E3 => x)).const_smul P.ratio
  exact (continuous_const.mul (hN.comp hscale)).div hP.contDiff.continuous
    (fun x => (hP.positive x).ne')

/-- Positivity gives the sharp bound for the relative profile operator. -/
theorem relativeCoreValue_bound (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (q : Core) (x : E3) :
    ‖relativeCoreValue p P q x‖ ≤ p * ‖q‖ := by
  have hp : 0 < p := by linarith [hP.exponent_gt_three]
  have ha : 0 ≤ p * P.ratio ^ alpha p :=
    mul_nonneg hp.le (Real.rpow_nonneg hP.ratio_pos.le _)
  have hpow : Continuous (fun y : E3 => profileValue P y ^ p) :=
    (Real.continuous_rpow_const hp.le).comp hP.contDiff.continuous
  have hi := (newton_integrable hpow hP.integrable (P.ratio • x)).1
  have hN : ‖newton (relativeProfileSource p P q) (P.ratio • x)‖ ≤
      newton (fun y => profileValue P y ^ p) (P.ratio • x) * ‖q‖ := by
    unfold newton
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hi.mul_const ‖q‖)
      (Filter.Eventually.of_forall ?_)
    intro y
    change ‖kernel (P.ratio • x - y) * (profileValue P y ^ p * q y)‖ ≤ _
    rw [← mul_assoc, norm_mul, Real.norm_eq_abs
      (kernel (P.ratio • x - y) * profileValue P y ^ p)]
    have hn : 0 ≤ kernel (P.ratio • x - y) * profileValue P y ^ p :=
      mul_nonneg (kernel_nonneg _) (Real.rpow_nonneg (hP.positive y).le _)
    rw [abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (q.norm_coe_le_norm y) hn
  calc
    ‖relativeCoreValue p P q x‖ =
        (p * P.ratio ^ alpha p) *
          ‖newton (relativeProfileSource p P q) (P.ratio • x)‖ /
            profileValue P x := by
      rw [relativeCoreValue_eq p P hP, norm_div, norm_mul,
        Real.norm_eq_abs (p * P.ratio ^ alpha p), abs_of_nonneg ha,
        Real.norm_eq_abs (profileValue P x), abs_of_pos (hP.positive x)]
    _ ≤ (p * P.ratio ^ alpha p) *
        (newton (fun y => profileValue P y ^ p) (P.ratio • x) * ‖q‖) /
          profileValue P x :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN ha)
        (hP.positive x).le
    _ = p * ‖q‖ := by
      rw [mul_assoc p, ← mul_assoc (P.ratio ^ alpha p), ← hP.potential x]
      field_simp [(hP.positive x).ne']

/-- The relative profile operator as a bounded continuous function. -/
def relativeCoreMap (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
    (q : Core) : Core :=
  BoundedContinuousFunction.ofNormedAddCommGroup (relativeCoreValue p P q)
    (relativeCoreValue_continuous p P hP q) (p * ‖q‖)
    (relativeCoreValue_bound p P hP q)

/-- Additivity of the relative profile operator. -/
theorem relativeCoreMap_add (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
    (q r : Core) :
    relativeCoreMap p P hP (q + r) =
      relativeCoreMap p P hP q + relativeCoreMap p P hP r := by
  apply BoundedContinuousFunction.ext
  intro x
  change relativeCoreValue p P (q + r) x =
    relativeCoreValue p P q x + relativeCoreValue p P r x
  simp only [relativeCoreValue_eq p P hP]
  have hs : relativeProfileSource p P (q + r) =
      fun y => relativeProfileSource p P q y + relativeProfileSource p P r y := by
    funext y
    change profileValue P y ^ p * (q y + r y) = _
    exact mul_add _ _ _
  rw [hs, coreSplitting_newton_add
    (relativeProfileSource_continuous p P hP q)
    (relativeProfileSource_integrable p P hP q)
    (relativeProfileSource_continuous p P hP r)
    (relativeProfileSource_integrable p P hP r) (P.ratio • x)]
  ring

/-- Real homogeneity of the relative profile operator. -/
theorem relativeCoreMap_smul (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
    (c : ℝ) (q : Core) :
    relativeCoreMap p P hP (c • q) = c • relativeCoreMap p P hP q := by
  apply BoundedContinuousFunction.ext
  intro x
  change relativeCoreValue p P (c • q) x = c * relativeCoreValue p P q x
  simp only [relativeCoreValue_eq p P hP]
  have hs : relativeProfileSource p P (c • q) =
      fun y => c * relativeProfileSource p P q y := by
    funext y
    change profileValue P y ^ p * (c * q y) = c * (profileValue P y ^ p * q y)
    ring
  rw [hs, coreSplitting_newton_const_mul]
  ring

/-- The relative profile operator as a linear map. -/
def relativeCoreLinearMap (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P) :
    Core →ₗ[ℝ] Core where
  toFun := relativeCoreMap p P hP
  map_add' := relativeCoreMap_add p P hP
  map_smul' := relativeCoreMap_smul p P hP

/-- The relative linear map has norm bound p. -/
theorem relativeCoreLinearMap_bound (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (q : Core) :
    ‖relativeCoreLinearMap p P hP q‖ ≤ p * ‖q‖ := by
  have hp : 0 ≤ p := by linarith [hP.exponent_gt_three]
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hp (norm_nonneg q))).2
  intro x
  exact relativeCoreValue_bound p P hP q x

/-- The bounded profile-relative core operator used in the train. -/
def relativeCoreOperator (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P) :
    Core →L[ℝ] Core :=
  (relativeCoreLinearMap p P hP).mkContinuous p
    (relativeCoreLinearMap_bound p P hP)

/-- The profile amplitude is the constant relative function with eigenvalue p. -/
theorem relativeCoreOperator_one (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) :
    relativeCoreOperator p P hP 1 = p • (1 : Core) := by
  apply BoundedContinuousFunction.ext
  intro x
  change relativeCoreValue p P 1 x = p * 1
  rw [relativeCoreValue_eq p P hP]
  have hs : relativeProfileSource p P 1 = fun y => profileValue P y ^ p := by
    funext y
    change profileValue P y ^ p * 1 = _
    exact mul_one _
  rw [hs, mul_assoc, ← hP.potential x]
  field_simp [(hP.positive x).ne']

/-- The relative profile operator has exact operator norm p. -/
theorem relativeCoreOperator_norm (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) :
    ‖relativeCoreOperator p P hP‖ = p := by
  have hp : 0 ≤ p := by linarith [hP.exponent_gt_three]
  have h1 : ‖(1 : Core)‖ = 1 := by
    change ‖BoundedContinuousFunction.const E3 (1 : ℝ)‖ = 1
    rw [BoundedContinuousFunction.norm_const_eq, norm_one]
  apply le_antisymm
  · exact (relativeCoreOperator p P hP).opNorm_le_bound hp
      (relativeCoreLinearMap_bound p P hP)
  · have h := (relativeCoreOperator p P hP).le_opNorm (1 : Core)
    simpa only [relativeCoreOperator_one, norm_smul, h1, Real.norm_eq_abs,
      abs_of_nonneg hp, mul_one] using h

/-- The reciprocal of a positive fast profile in critical-bubble coordinates is continuous. -/
theorem reciprocalCore_continuous (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) :
    Continuous (fun x : E3 => (P.core x)⁻¹) := by
  exact P.core.continuous.inv₀ (fun x => (profileCore_pos p P hP x).ne')

/-- Two-sided fast decay bounds the reciprocal of the relative profile. -/
theorem reciprocalCore_bounded (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) :
    ∃ C : ℝ, ∀ x y : E3, dist ((P.core x)⁻¹) ((P.core y)⁻¹) ≤ C := by
  obtain ⟨c, C, hc, hC, hfast⟩ := hP.fast_bounds
  let A : ℝ := Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2 * (A / c), BoundedContinuousFunction.dist_le_two_norm' ?_⟩
  intro x
  have hw : 0 < 1 + ‖x‖ := by positivity
  have hx := profileCore_pos p P hP x
  have hl := (div_le_iff₀ hw).1 (hfast x).1
  change c ≤ (criticalBubble x * P.core x) * (1 + ‖x‖) at hl
  have hb : criticalBubble x * (1 + ‖x‖) ≤ A :=
    (le_div_iff₀ hw).1 (criticalBubble_bounds x).2
  have hcp : c ≤ A * P.core x := calc
    c ≤ (criticalBubble x * P.core x) * (1 + ‖x‖) := hl
    _ = (criticalBubble x * (1 + ‖x‖)) * P.core x := by ring
    _ ≤ A * P.core x := mul_le_mul_of_nonneg_right hb hx.le
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
  apply (le_div_iff₀ hc).2
  calc
    (P.core x)⁻¹ * c ≤ (P.core x)⁻¹ * (A * P.core x) :=
      mul_le_mul_of_nonneg_left hcp (inv_pos.mpr hx).le
    _ = A := by field_simp [hx.ne']

/-- The reciprocal profile-to-bubble ratio as a bounded continuous function. -/
def reciprocalCore (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P) : Core where
  toFun := fun x => (P.core x)⁻¹
  continuous_toFun := reciprocalCore_continuous p P hP
  map_bounded' := reciprocalCore_bounded p P hP

/-- Multiplication by the profile ratio and its reciprocal are bounded inverse operators. -/
theorem profileMultipliers_inverse (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) :
    ContinuousLinearMap.mul ℝ Core P.core *
      ContinuousLinearMap.mul ℝ Core (reciprocalCore p P hP) = 1 ∧
    ContinuousLinearMap.mul ℝ Core (reciprocalCore p P hP) *
      ContinuousLinearMap.mul ℝ Core P.core = 1 := by
  constructor
  · apply ContinuousLinearMap.ext
    intro q
    apply BoundedContinuousFunction.ext
    intro x
    change P.core x * ((P.core x)⁻¹ * q x) = q x
    rw [← mul_assoc, mul_inv_cancel₀ (profileCore_pos p P hP x).ne', one_mul]
  · apply ContinuousLinearMap.ext
    intro q
    apply BoundedContinuousFunction.ext
    intro x
    change (P.core x)⁻¹ * (P.core x * q x) = q x
    rw [← mul_assoc, inv_mul_cancel₀ (profileCore_pos p P hP x).ne', one_mul]

/-- The core operator on the fixed critical-bubble-relative space. -/
def fixedCoreOperator (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P) :
    Core →L[ℝ] Core :=
  (ContinuousLinearMap.mul ℝ Core P.core).comp
    ((relativeCoreOperator p P hP).comp
      (ContinuousLinearMap.mul ℝ Core (reciprocalCore p P hP)))

/-- The fixed-space operator has the required physical Newton formula. -/
theorem fixedCoreOperator_formula (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (q : Core) (x : E3) :
    decodeCore (fixedCoreOperator p P hP q) x =
      p * P.ratio ^ alpha p *
        newton (fun y => profileValue P y ^ (p - 1) * decodeCore q y)
          (P.ratio • x) := by
  change criticalBubble x * (P.core x *
    relativeCoreValue p P (reciprocalCore p P hP * q) x) = _
  unfold relativeCoreValue
  have hs : (fun y => profileValue P y ^ (p - 1) *
      (profileValue P y * ((reciprocalCore p P hP * q) y))) =
      fun y => profileValue P y ^ (p - 1) * decodeCore q y := by
    funext y
    change profileValue P y ^ (p - 1) *
      ((criticalBubble y * P.core y) * ((P.core y)⁻¹ * q y)) =
        profileValue P y ^ (p - 1) * (criticalBubble y * q y)
    rw [mul_assoc (criticalBubble y), ← mul_assoc (P.core y),
      mul_inv_cancel₀ (profileCore_pos p P hP y).ne', one_mul]
  rw [hs]
  have hx : profileValue P x = criticalBubble x * P.core x := rfl
  rw [hx]
  field_simp [(criticalBubble_pos x).ne', (profileCore_pos p P hP x).ne']

/-- The profile amplitude is an exact eigenvector on the fixed core space. -/
theorem fixedCoreOperator_amplitude (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) :
    fixedCoreOperator p P hP P.core = p • P.core := by
  have hm : ContinuousLinearMap.mul ℝ Core (reciprocalCore p P hP) P.core =
      (1 : Core) := by
    apply BoundedContinuousFunction.ext
    intro x
    change (P.core x)⁻¹ * P.core x = 1
    exact inv_mul_cancel₀ (profileCore_pos p P hP x).ne'
  change ContinuousLinearMap.mul ℝ Core P.core
    (relativeCoreOperator p P hP
      (ContinuousLinearMap.mul ℝ Core (reciprocalCore p P hP) P.core)) = _
  rw [hm, relativeCoreOperator_one]
  apply BoundedContinuousFunction.ext
  intro x
  change P.core x * (p * 1) = p * P.core x
  ring

/-- The dilation derivative of a profile in physical coordinates. -/
def dilationValue (p : ℝ) (P : ProfileData) (x : E3) : ℝ :=
  alpha p * profileValue P x + fderiv ℝ (profileValue P) x x

/-- A translation derivative of a profile in physical coordinates. -/
def translationValue (P : ProfileData) (i : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ (profileValue P) x (coordinateVector3 i)

/-- The bubble-relative dilation mode is continuous. -/
theorem dilationCore_continuous (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) :
    Continuous (fun x => dilationValue p P x / criticalBubble x) := by
  have hder := hP.contDiff.continuous_fderiv_apply (by norm_num)
  have hd : Continuous (fun x : E3 => fderiv ℝ (profileValue P) x x) :=
    hder.comp (continuous_id.prodMk continuous_id)
  exact ((continuous_const.mul hP.contDiff.continuous).add hd).div
    criticalBubble_smooth.continuous (fun x => (criticalBubble_pos x).ne')

/-- Fast derivative bounds make the relative dilation mode bounded. -/
theorem dilationCore_bounded (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) :
    ∃ C : ℝ, ∀ x y : E3,
      dist (dilationValue p P x / criticalBubble x)
        (dilationValue p P y / criticalBubble y) ≤ C := by
  obtain ⟨c, C, hc, hC, hfast⟩ := hP.fast_bounds
  obtain ⟨D, hD, hder⟩ := hP.derivative_bounds
  apply coreSplitting_quotient_bounded (|alpha p| * C + D)
  · positivity
  · intro x
    have hw : 0 < 1 + ‖x‖ := by positivity
    have hgrad : ‖fderiv ℝ (profileValue P) x x‖ ≤ D / (1 + ‖x‖) := calc
      _ ≤ ‖fderiv ℝ (profileValue P) x‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (D / (1 + ‖x‖) ^ 2) * (1 + ‖x‖) :=
        mul_le_mul (hder x).1 (by linarith) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [hw.ne']
    calc
      ‖dilationValue p P x‖ ≤
          ‖alpha p * profileValue P x‖ + ‖fderiv ℝ (profileValue P) x x‖ :=
        norm_add_le _ _
      _ ≤ |alpha p| * (C / (1 + ‖x‖)) + D / (1 + ‖x‖) := by
        rw [norm_mul, Real.norm_eq_abs (alpha p), Real.norm_eq_abs (profileValue P x),
          abs_of_pos (hP.positive x)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hfast x).2 (abs_nonneg _)) hgrad
      _ = _ := by ring

/-- The dilation mode on the fixed core space. -/
def dilationCore (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P) : Core where
  toFun := fun x => dilationValue p P x / criticalBubble x
  continuous_toFun := dilationCore_continuous p P hP
  map_bounded' := dilationCore_bounded p P hP

/-- A bubble-relative translation mode is continuous. -/
theorem translationCore_continuous (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (i : Fin 3) :
    Continuous (fun x => translationValue P i x / criticalBubble x) := by
  have hd : Continuous
      (fun x : E3 => fderiv ℝ (profileValue P) x (coordinateVector3 i)) :=
    (hP.contDiff.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  exact hd.div criticalBubble_smooth.continuous (fun x => (criticalBubble_pos x).ne')

/-- Fast derivative bounds make every relative translation mode bounded. -/
theorem translationCore_bounded (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (i : Fin 3) :
    ∃ C : ℝ, ∀ x y : E3,
      dist (translationValue P i x / criticalBubble x)
        (translationValue P i y / criticalBubble y) ≤ C := by
  obtain ⟨D, hD, hder⟩ := hP.derivative_bounds
  apply coreSplitting_quotient_bounded (D * ‖coordinateVector3 i‖)
  · positivity
  · intro x
    have hw : 0 < 1 + ‖x‖ := by positivity
    have hw2 : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
    calc
      ‖translationValue P i x‖ ≤
          ‖fderiv ℝ (profileValue P) x‖ * ‖coordinateVector3 i‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (D / (1 + ‖x‖) ^ 2) * ‖coordinateVector3 i‖ :=
        mul_le_mul_of_nonneg_right (hder x).1 (norm_nonneg _)
      _ ≤ (D / (1 + ‖x‖)) * ‖coordinateVector3 i‖ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hD.le hw hw2) (norm_nonneg _)
      _ = _ := by ring

/-- A translation mode on the fixed core space. -/
def translationCore (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
    (i : Fin 3) : Core where
  toFun := fun x => translationValue P i x / criticalBubble x
  continuous_toFun := translationCore_continuous p P hP i
  map_bounded' := translationCore_bounded p P hP i

/-- The derivative along an affine line is the Fréchet derivative applied to its direction. -/
theorem hasDerivAt_core_affine_line {f : E3 → ℝ} (hf : Differentiable ℝ f)
    (x v : E3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (hf _).hasFDerivAt.comp_hasDerivAt t hl

/-- The source power differentiated in a spatial direction, without the factor p. -/
def profileDirectionalSource (p : ℝ) (P : ProfileData) (v : E3 → E3)
    (y : E3) : ℝ :=
  profileValue P y ^ (p - 1) * fderiv ℝ (profileValue P) y (v y)

/-- A continuous direction field yields a continuous differentiated source. -/
theorem profileDirectionalSource_continuous (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (v : E3 → E3) (hv : Continuous v) :
    Continuous (profileDirectionalSource p P v) := by
  have hp : 0 ≤ p - 1 := by linarith [hP.exponent_gt_three]
  have hd : Continuous (fun y : E3 => fderiv ℝ (profileValue P) y (v y)) :=
    (hP.contDiff.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk hv)
  exact ((Real.continuous_rpow_const hp).comp hP.contDiff.continuous).mul hd

/-- Comparable radii control a differentiated power by the original positive source. -/
theorem profile_power_direction_norm_le (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (y z v : E3) (c C D L : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 < D) (hL : 0 ≤ L)
    (hlo : c / (1 + ‖y‖) ≤ profileValue P y)
    (hhi : profileValue P z ≤ C / (1 + ‖z‖))
    (hd : ‖fderiv ℝ (profileValue P) z‖ ≤ D / (1 + ‖z‖) ^ 2)
    (hz : (1 + ‖y‖) / 2 ≤ 1 + ‖z‖)
    (hv : ‖v‖ ≤ L * (1 + ‖y‖)) :
    ‖profileValue P z ^ (p - 1) * fderiv ℝ (profileValue P) z v‖ ≤
      ((2 * C / c) ^ (p - 1) * (4 * D * L / c)) * profileValue P y ^ p := by
  have hy : 0 < 1 + ‖y‖ := by positivity
  have hp : 0 ≤ p - 1 := by linarith [hP.exponent_gt_three]
  have hratio : profileValue P z ≤ (2 * C / c) * profileValue P y := calc
    _ ≤ C / (1 + ‖z‖) := hhi
    _ ≤ C / ((1 + ‖y‖) / 2) :=
      div_le_div_of_nonneg_left hC.le (by positivity) hz
    _ = (2 * C / c) * (c / (1 + ‖y‖)) := by
      field_simp [hc.ne', hy.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  have hzsq : ((1 + ‖y‖) / 2) ^ 2 ≤ (1 + ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hz 2
  have hgrad : ‖fderiv ℝ (profileValue P) z v‖ ≤
      (4 * D * L / c) * profileValue P y := calc
    _ ≤ ‖fderiv ℝ (profileValue P) z‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (D / (1 + ‖z‖) ^ 2) * (L * (1 + ‖y‖)) :=
      mul_le_mul hd hv (norm_nonneg _) (by positivity)
    _ ≤ (D / ((1 + ‖y‖) / 2) ^ 2) * (L * (1 + ‖y‖)) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hD.le (by positivity) hzsq) (by positivity)
    _ = (4 * D * L / c) * (c / (1 + ‖y‖)) := by
      field_simp [hc.ne', hy.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  rw [norm_mul, Real.norm_eq_abs (profileValue P z ^ (p - 1)),
    abs_of_nonneg (Real.rpow_nonneg (hP.positive z).le _)]
  calc
    _ ≤ ((2 * C / c) * profileValue P y) ^ (p - 1) *
        ((4 * D * L / c) * profileValue P y) :=
      mul_le_mul (Real.rpow_le_rpow (hP.positive z).le hratio hp)
        hgrad (norm_nonneg _) (Real.rpow_nonneg
          (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hC.le) hc.le)
            (hP.positive y).le) _)
    _ = ((2 * C / c) ^ (p - 1) * (4 * D * L / c)) *
        (profileValue P y ^ (p - 1) * profileValue P y) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * C / c) (hP.positive y).le]
      ring
    _ = _ := by rw [← Real.rpow_add_one (hP.positive y).ne', sub_add_cancel]

/-- A sufficiently small affine perturbation with at most linear growth preserves radius. -/
theorem affine_radius_le (v : E3 → E3) (L : ℝ) (hL : 0 < L)
    (hv : ∀ y, ‖v y‖ ≤ L * (1 + ‖y‖)) (y : E3) (t : ℝ)
    (ht : |t| < 1 / (2 * L)) :
    (1 + ‖y‖) / 2 ≤ 1 + ‖y + t • v y‖ := by
  have htV : ‖t • v y‖ ≤ (1 + ‖y‖) / 2 := calc
    _ = |t| * ‖v y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (1 / (2 * L)) * (L * (1 + ‖y‖)) :=
      mul_le_mul ht.le (hv y) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [hL.ne']
  have hy : ‖y‖ ≤ ‖y + t • v y‖ + ‖t • v y‖ := calc
    ‖y‖ = ‖(y + t • v y) - t • v y‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
  linarith

/-- Differentiation of the Newton integral along a direction of at most linear growth.
The fast bounds dominate the differentiated source uniformly on a parameter neighborhood. -/
theorem newton_profile_affine_hasDerivAt (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (v : E3 → E3) (hv : Continuous v)
    (L : ℝ) (hL : 0 < L) (hV : ∀ y, ‖v y‖ ≤ L * (1 + ‖y‖)) (x : E3) :
    Integrable (profileDirectionalSource p P v) ∧
      HasDerivAt
        (fun t : ℝ => newton (fun y => profileValue P (y + t • v y) ^ p) x)
        (p * newton (profileDirectionalSource p P v) x) 0 := by
  obtain ⟨c, C, hc, hC, hfast⟩ := hP.fast_bounds
  obtain ⟨D, hD, hder⟩ := hP.derivative_bounds
  let M : ℝ := (2 * C / c) ^ (p - 1) * (4 * D * L / c)
  have hp : 0 < p := by linarith [hP.exponent_gt_three]
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf : Continuous (fun y : E3 => profileValue P y ^ p) :=
    (Real.continuous_rpow_const hp.le).comp hP.contDiff.continuous
  have hg := profileDirectionalSource_continuous p P hP v hv
  have hnorm (y z : E3) (hz : (1 + ‖y‖) / 2 ≤ 1 + ‖z‖) :
      ‖profileValue P z ^ (p - 1) * fderiv ℝ (profileValue P) z (v y)‖ ≤
        M * profileValue P y ^ p :=
    profile_power_direction_norm_le p P hP y z (v y) c C D L hc hC hD hL.le
      (hfast y).1 (hfast z).2 (hder z).1 hz (hV y)
  have hgi : Integrable (profileDirectionalSource p P v) := by
    refine (hP.integrable.const_mul M).mono' hg.aestronglyMeasurable
      (Filter.Eventually.of_forall ?_)
    intro y
    exact hnorm y y (by linarith [norm_nonneg y])
  let F : ℝ → E3 → ℝ := fun t y =>
    kernel (x - y) * profileValue P (y + t • v y) ^ p
  let G : ℝ → E3 → ℝ := fun t y =>
    kernel (x - y) * (p * (profileValue P (y + t • v y) ^ (p - 1) *
      fderiv ℝ (profileValue P) (y + t • v y) (v y)))
  let b : E3 → ℝ := fun y => (p * M) * (kernel (x - y) * profileValue P y ^ p)
  have hk : Measurable (fun y : E3 => kernel (x - y)) := by
    unfold kernel
    exact ((continuous_const.mul (continuous_const.sub continuous_id).norm).measurable.inv)
  have hFi : Integrable (F 0) := by
    simpa only [F, zero_smul, add_zero] using (newton_integrable hf hP.integrable x).1
  have hbi : Integrable b := (newton_integrable hf hP.integrable x).1.const_mul (p * M)
  have hFm : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (volume : Measure E3) := by
    refine Filter.Eventually.of_forall fun t => ?_
    have ha : Continuous (fun y : E3 => y + t • v y) :=
      continuous_id.add (hv.const_smul t)
    exact (hk.mul (hf.comp ha).measurable).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (G 0) (volume : Measure E3) := by
    have hpg : Continuous (fun y : E3 => p * profileDirectionalSource p P v y) :=
      continuous_const.mul hg
    have hh : AEStronglyMeasurable
        (fun y : E3 => kernel (x - y) * (p * profileDirectionalSource p P v y))
        (volume : Measure E3) := (hk.mul hpg.measurable).aestronglyMeasurable
    simpa only [G, profileDirectionalSource, zero_smul, add_zero] using hh
  have hGb : ∀ᵐ y ∂(volume : Measure E3), ∀ t ∈ Metric.ball (0 : ℝ) (1 / (2 * L)),
      ‖G t y‖ ≤ b y := by
    refine Filter.Eventually.of_forall fun y t ht => ?_
    have ht' : |t| < 1 / (2 * L) := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    have hz := affine_radius_le v L hL hV y t ht'
    dsimp only [G]
    rw [norm_mul, Real.norm_eq_abs (kernel (x - y)), abs_of_nonneg (kernel_nonneg _),
      norm_mul, Real.norm_eq_abs p, abs_of_pos hp]
    calc
      _ ≤ kernel (x - y) * (p * (M * profileValue P y ^ p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hnorm y (y + t • v y) hz) hp.le)
          (kernel_nonneg _)
      _ = b y := by dsimp only [b]; ring
  have hGd : ∀ᵐ y ∂(volume : Measure E3), ∀ t ∈ Metric.ball (0 : ℝ) (1 / (2 * L)),
      HasDerivAt (fun s : ℝ => F s y) (G t y) t := by
    refine Filter.Eventually.of_forall fun y t _ => ?_
    have hd := hasDerivAt_core_affine_line
      (hP.contDiff.differentiable (by norm_num)) y (v y) t
    have hpw := hd.rpow_const (p := p) (Or.inl (hP.positive _).ne')
    change HasDerivAt
      (fun s : ℝ => kernel (x - y) * profileValue P (y + s • v y) ^ p)
      (kernel (x - y) * (p * (profileValue P (y + t • v y) ^ (p - 1) *
        fderiv ℝ (profileValue P) (y + t • v y) (v y)))) t
    exact (hpw.const_mul (kernel (x - y))).congr_deriv (by ring)
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := b)
    (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / (2 * L)))
    hFm hFi hGm hGb hbi hGd
  have he : (∫ y : E3, G 0 y) = p * newton (profileDirectionalSource p P v) x := by
    unfold newton
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [G, profileDirectionalSource, zero_smul, add_zero]
    ring
  rw [he] at hderiv
  exact ⟨hgi, hderiv⟩

/-- Translating the density translates its Newton potential by the same vector. -/
theorem newton_source_translate (f : E3 → ℝ) (x a : E3) :
    newton (fun y => f (y + a)) x = newton f (x + a) := by
  let g : E3 → ℝ := fun z => kernel (x + a - z) * f z
  have he : (fun y : E3 => kernel (x - y) * f (y + a)) = fun y => g (y + a) := by
    funext y
    have h : x + a - (y + a) = x - y := by abel
    dsimp only [g]
    rw [h]
  unfold newton
  rw [he, integral_add_right_eq_self]

/-- The Newton kernel is homogeneous of degree minus one under positive scalings. -/
theorem kernel_smul_of_pos (s : ℝ) (hs : 0 < s) (x : E3) :
    kernel (s • x) = s⁻¹ * kernel x := by
  simp only [kernel, norm_smul, Real.norm_eq_abs s, abs_of_pos hs]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · field_simp [hs.ne', hx, Real.pi_ne_zero]

/-- Scaling the density and using the dimension-three Jacobian scales the potential. -/
theorem newton_source_smul (f : E3 → ℝ) (x : E3) (s : ℝ) (hs : 0 < s) :
    s ^ 2 * newton (fun y => f (s • y)) x = newton f (s • x) := by
  let g : E3 → ℝ := fun y => kernel (s • x - y) * f y
  have hi : (∫ y : E3, g (s • y)) = (s ^ (3 : ℕ))⁻¹ * newton f (s • x) := by
    simpa only [g, newton, finrank_euclideanSpace_fin, smul_eq_mul] using
      (MeasureTheory.Measure.integral_comp_smul_of_nonneg
        (volume : Measure E3) g s (hR := hs.le))
  have he : (fun y => g (s • y)) = fun y =>
      s⁻¹ * (kernel (x - y) * f (s • y)) := by
    funext y
    dsimp only [g]
    rw [← smul_sub, kernel_smul_of_pos s hs]
    ring
  rw [he, integral_const_mul] at hi
  change s⁻¹ * newton (fun y => f (s • y)) x =
    (s ^ (3 : ℕ))⁻¹ * newton f (s • x) at hi
  calc
    _ = s ^ 3 * (s⁻¹ * newton (fun y => f (s • y)) x) := by
      field_simp [hs.ne']
    _ = s ^ 3 * ((s ^ (3 : ℕ))⁻¹ * newton f (s • x)) := by rw [hi]
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]

/-- Spatial differentiation of the profile identity, with its dilation factor. -/
theorem profile_potential_direction (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
    (x v : E3) :
    fderiv ℝ (profileValue P) x v =
      P.ratio ^ alpha p * fderiv ℝ (newton (fun y => profileValue P y ^ p))
        (P.ratio • x) (P.ratio • v) := by
  let f : E3 → ℝ := fun y => profileValue P y ^ p
  have hf : Continuous f :=
    (Real.continuous_rpow_const (by linarith [hP.exponent_gt_three])).comp
      hP.contDiff.continuous
  have hd := (newton_contDiff_one hf hP.integrable).differentiable_one
  have h₁ : HasDerivAt (fun t : ℝ => profileValue P (x + t • v))
      (fderiv ℝ (profileValue P) x v) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_core_affine_line (hP.contDiff.differentiable (by norm_num)) x v 0
  have h₂ : HasDerivAt (fun t : ℝ => P.ratio ^ alpha p *
      newton f (P.ratio • x + t • (P.ratio • v)))
      (P.ratio ^ alpha p * fderiv ℝ (newton f) (P.ratio • x) (P.ratio • v)) 0 := by
    simpa only [zero_smul, add_zero] using
      (hasDerivAt_core_affine_line hd (P.ratio • x) (P.ratio • v) 0).const_mul
        (P.ratio ^ alpha p)
  have he : (fun t : ℝ => profileValue P (x + t • v)) = fun t =>
      P.ratio ^ alpha p * newton f (P.ratio • x + t • (P.ratio • v)) := by
    funext t
    calc
      _ = P.ratio ^ alpha p * newton f (P.ratio • (x + t • v)) := hP.potential _
      _ = _ := by rw [smul_add, smul_comm P.ratio t v]
  rw [he] at h₁
  exact h₁.deriv.symm.trans h₂.deriv

/-- Translation differentiation passes to the fast density without a boundary term. -/
theorem newton_profile_translation_derivative (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (x v : E3) :
    fderiv ℝ (newton (fun y => profileValue P y ^ p)) x v =
      p * newton (profileDirectionalSource p P (fun _ => v)) x := by
  let f : E3 → ℝ := fun y => profileValue P y ^ p
  have hf : Continuous f :=
    (Real.continuous_rpow_const (by linarith [hP.exponent_gt_three])).comp
      hP.contDiff.continuous
  have hv (y : E3) : ‖v‖ ≤ (‖v‖ + 1) * (1 + ‖y‖) := calc
    ‖v‖ ≤ ‖v‖ + 1 := by linarith
    _ = (‖v‖ + 1) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg y]) (by positivity)
  obtain ⟨_, hd⟩ := newton_profile_affine_hasDerivAt p P hP (fun _ => v)
    continuous_const (‖v‖ + 1) (by positivity) hv x
  have he : (fun t : ℝ => newton (fun y => profileValue P (y + t • v) ^ p) x) =
      fun t => newton f (x + t • v) := by
    funext t
    exact newton_source_translate f x (t • v)
  rw [he] at hd
  have hn : HasDerivAt (fun t : ℝ => newton f (x + t • v))
      (fderiv ℝ (newton f) x v) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_core_affine_line
        (newton_contDiff_one hf hP.integrable).differentiable_one x v 0
  exact hn.deriv.symm.trans hd.deriv

/-- Dilation differentiation of the potential includes the degree-two scaling term. -/
theorem newton_profile_dilation_derivative (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (x : E3) :
    fderiv ℝ (newton (fun y => profileValue P y ^ p)) x x =
      2 * newton (fun y => profileValue P y ^ p) x +
        p * newton (profileDirectionalSource p P id) x := by
  let f : E3 → ℝ := fun y => profileValue P y ^ p
  have hf : Continuous f :=
    (Real.continuous_rpow_const (by linarith [hP.exponent_gt_three])).comp
      hP.contDiff.continuous
  have hv (y : E3) : ‖id y‖ ≤ (1 : ℝ) * (1 + ‖y‖) := by
    simp only [id_eq, one_mul]
    linarith
  obtain ⟨_, hd⟩ := newton_profile_affine_hasDerivAt p P hP id continuous_id 1
    (by norm_num) hv x
  have hs : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) 2 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
    exact (hlin.pow 2).congr_deriv (by norm_num)
  have hprod : HasDerivAt
      (fun t : ℝ => (1 + t) ^ 2 * newton (fun y => profileValue P (y + t • y) ^ p) x)
      (2 * newton f x + p * newton (profileDirectionalSource p P id) x) 0 := by
    have hh := hs.mul hd
    exact hh.congr_deriv (by
      simp only [id_eq, zero_smul, add_zero, one_pow, one_mul, f])
  have he : (fun t : ℝ => newton f (x + t • x)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => (1 + t) ^ 2 * newton (fun y => profileValue P (y + t • y) ^ p) x) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))]
      with t ht
    have ht' : |t| < (1 / 2 : ℝ) := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    have hpos : 0 < 1 + t := by linarith [neg_abs_le t]
    have harg : (fun y : E3 => profileValue P (y + t • y) ^ p) =
        fun y => f ((1 + t) • y) := by
      funext y
      dsimp only [f]
      rw [add_smul, one_smul]
    rw [harg, newton_source_smul f x (1 + t) hpos, add_smul, one_smul]
  have hprod' := hprod.congr_of_eventuallyEq he
  have hn : HasDerivAt (fun t : ℝ => newton f (x + t • x))
      (fderiv ℝ (newton f) x x) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_core_affine_line
        (newton_contDiff_one hf hP.integrable).differentiable_one x x 0
  exact hn.deriv.symm.trans hprod'.deriv

/-- The exact dilation eigenvalue is one. -/
theorem fixedCoreOperator_dilation (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) :
    fixedCoreOperator p P hP (dilationCore p P hP) = dilationCore p P hP := by
  apply BoundedContinuousFunction.ext
  intro x
  apply mul_left_cancel₀ (criticalBubble_pos x).ne'
  change decodeCore (fixedCoreOperator p P hP (dilationCore p P hP)) x =
    decodeCore (dilationCore p P hP) x
  have hdecode (y : E3) : decodeCore (dilationCore p P hP) y = dilationValue p P y := by
    change criticalBubble y * (dilationValue p P y / criticalBubble y) = _
    field_simp [(criticalBubble_pos y).ne']
  rw [fixedCoreOperator_formula]
  simp_rw [hdecode]
  unfold dilationValue
  let f : E3 → ℝ := fun y => profileValue P y ^ p
  let g : E3 → ℝ := profileDirectionalSource p P id
  have hf : Continuous f :=
    (Real.continuous_rpow_const (by linarith [hP.exponent_gt_three])).comp
      hP.contDiff.continuous
  have hg : Continuous g := profileDirectionalSource_continuous p P hP id continuous_id
  have hv (y : E3) : ‖id y‖ ≤ (1 : ℝ) * (1 + ‖y‖) := by
    simp only [id_eq, one_mul]
    linarith
  have hgi : Integrable g :=
    (newton_profile_affine_hasDerivAt p P hP id continuous_id 1
      (by norm_num) hv (P.ratio • x)).1
  have hsource : (fun y : E3 => profileValue P y ^ (p - 1) *
      (alpha p * profileValue P y + fderiv ℝ (profileValue P) y y)) =
      fun y => alpha p * f y + g y := by
    funext y
    calc
      _ = alpha p * (profileValue P y ^ (p - 1) * profileValue P y) + g y := by
        dsimp only [g, profileDirectionalSource, id_eq]
        ring
      _ = _ := by rw [← Real.rpow_add_one (hP.positive y).ne', sub_add_cancel]
  have hcf : Continuous (fun y : E3 => alpha p * f y) := continuous_const.mul hf
  have hci : Integrable (fun y : E3 => alpha p * f y) :=
    hP.integrable.const_mul (alpha p)
  have hadd := coreSplitting_newton_add hcf hci hg hgi (P.ratio • x)
  rw [hsource, hadd, coreSplitting_newton_const_mul]
  rw [hP.potential x, profile_potential_direction p P hP x x,
    newton_profile_dilation_derivative p P hP (P.ratio • x)]
  change p * P.ratio ^ alpha p *
      (alpha p * newton f (P.ratio • x) + newton g (P.ratio • x)) =
    alpha p * (P.ratio ^ alpha p * newton f (P.ratio • x)) +
      P.ratio ^ alpha p * (2 * newton f (P.ratio • x) + p * newton g (P.ratio • x))
  have ha := (scaling_identities p (by linarith [hP.exponent_gt_three])).1
  linear_combination (P.ratio ^ alpha p * newton f (P.ratio • x)) * ha

/-- The exact translation eigenvalues are the reciprocal dilation ratio. -/
theorem fixedCoreOperator_translation (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (i : Fin 3) :
    fixedCoreOperator p P hP (translationCore p P hP i) =
      P.ratio⁻¹ • translationCore p P hP i := by
  apply BoundedContinuousFunction.ext
  intro x
  apply mul_left_cancel₀ (criticalBubble_pos x).ne'
  change decodeCore (fixedCoreOperator p P hP (translationCore p P hP i)) x =
    decodeCore (P.ratio⁻¹ • translationCore p P hP i) x
  have hdecode (y : E3) : decodeCore (translationCore p P hP i) y =
      translationValue P i y := by
    change criticalBubble y * (translationValue P i y / criticalBubble y) = _
    field_simp [(criticalBubble_pos y).ne']
  have hsmul : decodeCore (P.ratio⁻¹ • translationCore p P hP i) x =
      P.ratio⁻¹ * translationValue P i x := by
    change criticalBubble x * (P.ratio⁻¹ *
      (translationValue P i x / criticalBubble x)) = _
    field_simp [(criticalBubble_pos x).ne']
  rw [fixedCoreOperator_formula, hsmul]
  simp_rw [hdecode]
  unfold translationValue
  let v : E3 := coordinateVector3 i
  change p * P.ratio ^ alpha p *
      newton (profileDirectionalSource p P (fun _ => v)) (P.ratio • x) =
    P.ratio⁻¹ * fderiv ℝ (profileValue P) x v
  rw [profile_potential_direction p P hP x v, map_smul,
    newton_profile_translation_derivative p P hP (P.ratio • x) v]
  simp only [smul_eq_mul]
  field_simp [hP.ratio_pos.ne']

/-- The five exact profile eigenmodes, ordered amplitude, dilation, translations. -/
def profileMode (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
    (i : Fin 5) : Core :=
  if i = 0 then P.core
  else if i = 1 then dilationCore p P hP
  else if i = 2 then translationCore p P hP 0
  else if i = 3 then translationCore p P hP 1
  else translationCore p P hP 2

/-- The five profile eigenvalues in the same order as the exact modes. -/
def coreEigenvalue (p κ : ℝ) (i : Fin 5) : ℝ :=
  if i = 0 then p else if i = 1 then 1 else κ⁻¹

/-- The five profile modes satisfy their exact eigenvector identities. -/
theorem profileMode_eigen (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
    (i : Fin 5) :
    fixedCoreOperator p P hP (profileMode p P hP i) =
      coreEigenvalue p P.ratio i • profileMode p P hP i := by
  fin_cases i
  · change fixedCoreOperator p P hP P.core = p • P.core
    exact fixedCoreOperator_amplitude p P hP
  · change fixedCoreOperator p P hP (dilationCore p P hP) =
      (1 : ℝ) • dilationCore p P hP
    rw [one_smul]
    exact fixedCoreOperator_dilation p P hP
  · change fixedCoreOperator p P hP (translationCore p P hP 0) =
      P.ratio⁻¹ • translationCore p P hP 0
    exact fixedCoreOperator_translation p P hP 0
  · change fixedCoreOperator p P hP (translationCore p P hP 1) =
      P.ratio⁻¹ • translationCore p P hP 1
    exact fixedCoreOperator_translation p P hP 1
  · change fixedCoreOperator p P hP (translationCore p P hP 2) =
      P.ratio⁻¹ • translationCore p P hP 2
    exact fixedCoreOperator_translation p P hP 2

/-- The critical profile is exactly the physical critical bubble. -/
theorem coreSplitting_critical_profile_value :
    profileValue criticalProfile = criticalBubble := by
  funext x
  change criticalBubble x * (1 : ℝ) = criticalBubble x
  rw [mul_one]

/-- The derivative of the critical bubble in an arbitrary Euclidean direction. -/
theorem coreSplitting_bubble_fderiv (x v : E3) :
    fderiv ℝ criticalBubble x v =
      -criticalBubble x * inner ℝ x v / (1 + ‖x‖ ^ 2) := by
  let c : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  have hb : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hf : criticalBubble =
      fun y : E3 => c * (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    funext y
    unfold criticalBubble
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y‖ ^ 2)]
    rfl
  have hbase : HasFDerivAt (fun y : E3 => 1 + ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x :=
    (hasFDerivAt_const_add_iff (1 : ℝ)).mpr (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hd := (hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hb.ne')).const_mul c
  rw [hf, hd.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [Real.rpow_sub_one hb.ne']
  ring

/-- The coordinate direction in CriticalCore agrees with the radial translation direction. -/
theorem coreSplitting_coordinate_eq (i : Fin 3) :
    coordinateVector3 i = WithLp.toLp 2 (fun j : Fin 3 => if j = i then 1 else 0) := by
  apply PiLp.ext
  intro j
  by_cases h : j = i
  · subst j
    simp [coordinateVector3]
  · simp [coordinateVector3, h]

/-- The inner product against the coordinate direction extracts that coordinate. -/
theorem coreSplitting_inner_coordinate (x : E3) (i : Fin 3) :
    inner ℝ x (coordinateVector3 i) = x i := by
  have he : coordinateVector3 i = EuclideanSpace.single i (1 : ℝ) := rfl
  rw [he, EuclideanSpace.inner_single_right]
  simp

/-- The critical dilation and translation modes are the stereographic coordinates. -/
theorem critical_profile_modes (hQ : IsFastProfile 5 criticalProfile) :
    dilationCore 5 criticalProfile hQ = (-1 / 2 : ℝ) • criticalCoordinate 3 ∧
      ∀ i : Fin 3,
        translationCore 5 criticalProfile hQ i =
          (-1 / 2 : ℝ) • criticalCoordinate i.castSucc := by
  constructor
  · apply BoundedContinuousFunction.ext
    intro x
    change dilationValue 5 criticalProfile x / criticalBubble x =
      (-1 / 2 : ℝ) * stereographicVector x 3
    unfold dilationValue
    rw [coreSplitting_critical_profile_value, coreSplitting_bubble_fderiv,
      real_inner_self_eq_norm_sq]
    have ha : alpha 5 = (1 / 2 : ℝ) := by norm_num [alpha]
    rw [ha]
    have hi : ¬ (3 : Fin 4).val < 3 := by decide
    simp only [stereographicVector, PiLp.toLp_apply, dif_neg hi]
    have hb : 0 < 1 + ‖x‖ ^ 2 := by positivity
    field_simp [hb.ne', (criticalBubble_pos x).ne']; ring
  · intro i
    apply BoundedContinuousFunction.ext
    intro x
    change translationValue criticalProfile i x / criticalBubble x =
      (-1 / 2 : ℝ) * stereographicVector x i.castSucc
    unfold translationValue
    rw [coreSplitting_critical_profile_value, coreSplitting_bubble_fderiv,
      coreSplitting_inner_coordinate]
    have hi : i.castSucc.val < 3 := i.isLt
    have hidx : (⟨i.castSucc.val, hi⟩ : Fin 3) = i := Fin.ext rfl
    simp only [stereographicVector, PiLp.toLp_apply, dif_pos hi, hidx]
    have hb : 0 < 1 + ‖x‖ ^ 2 := by positivity
    field_simp [hb.ne', (criticalBubble_pos x).ne']

/-- A positive radius weight can be absorbed into the base of a real power. -/
theorem weighted_profile_power_identity (W u p : ℝ) (hW : 0 < W) (hu : 0 ≤ u) :
    W ^ 3 * u ^ (p - 1) = W⁻¹ ^ (p - 4) * (W * u) ^ (p - 1) := by
  have he : p - 4 + 3 = p - 1 := by ring
  have hpow : W ^ (p - 1) = W ^ (p - 4) * W ^ (3 : ℕ) := by
    calc
      _ = W ^ ((p - 4) + (3 : ℝ)) := by rw [he]
      _ = W ^ (p - 4) * W ^ (3 : ℝ) := Real.rpow_add hW _ _
      _ = _ := by
        have h3 : W ^ (3 : ℝ) = W ^ (3 : ℕ) := by
          simpa only [Nat.cast_ofNat] using Real.rpow_natCast W 3
        exact congrArg (fun z : ℝ => W ^ (p - 4) * z) h3
  rw [Real.inv_rpow hW.le, Real.mul_rpow hW.le hu, hpow]
  field_simp [(Real.rpow_pos_of_pos hW (p - 4)).ne']

/-- The scalar normalized power is uniformly continuous on a bounded positive exponent box. -/
theorem normalized_power_uniformContinuousOn (R : ℝ) :
    UniformContinuousOn
      (fun z : ℝ × ℝ × ℝ => z.2.1 ^ (z.1 - 4) * z.2.2 ^ (z.1 - 1))
      (Set.Icc (9 / 2 : ℝ) (11 / 2) ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 R)) := by
  let K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (9 / 2 : ℝ) (11 / 2) ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 R)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  apply hK.uniformContinuousOn_of_continuous
  apply ContinuousOn.mul
  · apply ContinuousOn.rpow
    · exact (continuous_fst.comp continuous_snd).continuousOn
    · exact (continuous_fst.sub continuous_const).continuousOn
    · intro z hz
      have hp : 9 / 2 ≤ z.1 := hz.1.1
      exact Or.inr (by linarith only [hp])
  · apply ContinuousOn.rpow
    · exact (continuous_snd.comp continuous_snd).continuousOn
    · exact (continuous_fst.sub continuous_const).continuousOn
    · intro z hz
      have hp : 9 / 2 ≤ z.1 := hz.1.1
      exact Or.inr (by linarith only [hp])

/-- The physical difference of a profile and the bubble has a uniform weighted bound. -/
theorem weighted_profile_difference_le (P : ProfileData) (y : E3) :
    (1 + ‖y‖) * |profileValue P y - criticalBubble y| ≤
      (Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) * ‖P.core - 1‖ := by
  let a : ℝ := Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)
  have hw : 0 < 1 + ‖y‖ := by positivity
  have he : decodeCore (P.core - 1) y = profileValue P y - criticalBubble y := by
    change criticalBubble y * (P.core y - 1) =
      criticalBubble y * P.core y - criticalBubble y
    ring
  have hq := decodeCore_bound (P.core - 1) y
  rw [he] at hq
  have hQ : criticalBubble y * (1 + ‖y‖) ≤ a :=
    (le_div_iff₀ hw).mp (criticalBubble_bounds y).2
  calc
    _ ≤ (1 + ‖y‖) * (‖P.core - 1‖ * criticalBubble y) :=
      mul_le_mul_of_nonneg_left hq hw.le
    _ = (criticalBubble y * (1 + ‖y‖)) * ‖P.core - 1‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hQ (norm_nonneg _)

/-- The nonlinear profile coefficient converges in its weighted uniform norm. -/
theorem profile_coefficient_limit (B : ProfileBranch) (hB : IsProfileBranch B) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℝ, |p - 5| < δ → ∀ y : E3,
        (1 + ‖y‖) ^ 3 *
          |profileValue (B.profile p) y ^ (p - 1) - criticalBubble y ^ 4| < ε := by
  intro ε hε
  obtain ⟨C, hC, hfast⟩ := hB.uniform_fast
  let a : ℝ := Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  let R : ℝ := C + a
  let K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (9 / 2 : ℝ) (11 / 2) ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 R)
  let F : ℝ × ℝ × ℝ → ℝ :=
    fun z => z.2.1 ^ (z.1 - 4) * z.2.2 ^ (z.1 - 1)
  have hF : UniformContinuousOn F K := normalized_power_uniformContinuousOn R
  obtain ⟨d, hd, hnear⟩ := Metric.uniformContinuousOn_iff.mp hF ε hε
  have he : 0 < d / (2 * a) := by positivity
  obtain ⟨e, he', hcore⟩ := Metric.tendsto_nhds_nhds.mp hB.core_tendsto
    (d / (2 * a)) he
  let δ := min B.radius (min d e)
  have hδ : 0 < δ := lt_min hB.radius_pos (lt_min hd he')
  refine ⟨δ, hδ, ?_⟩
  intro p hp y
  have hpR : |p - 5| < B.radius := hp.trans_le (min_le_left _ _)
  have hpd : |p - 5| < d :=
    hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hpe : |p - 5| < e :=
    hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpB : p ∈ profileBranchInterval B := by
    have hp' := abs_lt.mp hpR
    change 5 - B.radius < p ∧ p < 5 + B.radius
    exact ⟨by linarith only [hp'.1], by linarith only [hp'.2]⟩
  have hpp : p ∈ Set.Icc (9 / 2 : ℝ) (11 / 2) := by
    change 5 - B.radius < p ∧ p < 5 + B.radius at hpB
    exact ⟨by linarith only [hpB.1, hB.radius_lt_half],
      by linarith only [hpB.2, hB.radius_lt_half]⟩
  have hdist : dist p 5 < e := by rw [Real.dist_eq]; exact hpe
  have hnorm := hcore hdist
  rw [dist_eq_norm] at hnorm
  let W : ℝ := 1 + ‖y‖
  let u : ℝ := W * profileValue (B.profile p) y
  let v : ℝ := W * criticalBubble y
  have hW : 0 < W := by unfold W; positivity
  have hW1 : 1 ≤ W := by unfold W; linarith [norm_nonneg y]
  have hu0 : 0 ≤ profileValue (B.profile p) y := ((hB.fast p hpB).positive y).le
  have hv0 : 0 ≤ criticalBubble y := (criticalBubble_pos y).le
  have hu : u ∈ Set.Icc 0 R := by
    have hh := (le_div_iff₀ hW).mp (hfast p hpB ‖y‖ (norm_nonneg y)).2
    rw [(hB.fast p hpB).radial_eq y] at hh
    refine ⟨mul_nonneg hW.le hu0, ?_⟩
    change W * profileValue (B.profile p) y ≤ C + a
    rw [mul_comm W]
    exact hh.trans (le_add_of_nonneg_right ha.le)
  have hv : v ∈ Set.Icc 0 R := by
    have hh := (le_div_iff₀ hW).mp (criticalBubble_bounds y).2
    refine ⟨mul_nonneg hW.le hv0, ?_⟩
    change W * criticalBubble y ≤ C + a
    rw [mul_comm W]
    exact hh.trans (le_add_of_nonneg_left (zero_le_one.trans hC))
  have hs : W⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(inv_pos.mpr hW).le, ?_⟩
    rw [← one_div]
    exact (div_le_iff₀ hW).mpr (by simpa only [one_mul] using hW1)
  have huv : |u - v| < d := by
    change |W * profileValue (B.profile p) y - W * criticalBubble y| < d
    rw [← mul_sub, abs_mul, abs_of_pos hW]
    have hh := weighted_profile_difference_le (B.profile p) y
    change W * |profileValue (B.profile p) y - criticalBubble y| ≤
      a * ‖(B.profile p).core - 1‖ at hh
    refine hh.trans_lt ((mul_lt_mul_of_pos_left hnorm ha).trans ?_)
    have hhalf : a * (d / (2 * a)) = d / 2 := by field_simp [ha.ne']
    rw [hhalf]
    linarith only [hd]
  have hx : (p, W⁻¹, u) ∈ K := ⟨hpp, hs, hu⟩
  have hy : ((5 : ℝ), W⁻¹, v) ∈ K := ⟨by norm_num, hs, hv⟩
  have hxy : dist (p, W⁻¹, u) ((5 : ℝ), W⁻¹, v) < d := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt hpd (max_lt hd huv)
  have hz := hnear _ hx _ hy hxy
  rw [Real.dist_eq] at hz
  change |W⁻¹ ^ (p - 4) * u ^ (p - 1) -
    W⁻¹ ^ ((5 : ℝ) - 4) * v ^ ((5 : ℝ) - 1)| < ε at hz
  have h₁ := weighted_profile_power_identity W (profileValue (B.profile p) y) p hW hu0
  have h₂ := weighted_profile_power_identity W (criticalBubble y) 5 hW hv0
  change W ^ 3 * profileValue (B.profile p) y ^ (p - 1) =
    W⁻¹ ^ (p - 4) * u ^ (p - 1) at h₁
  change W ^ 3 * criticalBubble y ^ ((5 : ℝ) - 1) =
    W⁻¹ ^ ((5 : ℝ) - 4) * v ^ ((5 : ℝ) - 1) at h₂
  rw [← h₁, ← h₂, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hW.le 3)] at hz
  have hpow : criticalBubble y ^ ((5 : ℝ) - 1) = criticalBubble y ^ (4 : ℕ) := by
    have heq : (5 : ℝ) - 1 = 4 := by norm_num
    rw [heq]
    exact Real.rpow_natCast (criticalBubble y) 4
  rw [hpow] at hz
  exact hz

/-- Dilation of the critical Newton potential is Lipschitz in the fast norm. -/
theorem critical_potential_dilation :
    ∃ C : ℝ, 0 < C ∧ ∀ κ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ q : Core, ∀ x : E3,
      (1 + ‖x‖) *
        |newton (fun y => criticalBubble y ^ 4 * decodeCore q y) (κ • x) -
          newton (fun y => criticalBubble y ^ 4 * decodeCore q y) x| ≤
            C * |κ - 1| * ‖q‖ := by
  obtain ⟨D, hD, hbound⟩ := weighted_newton_bounds 5 (by norm_num)
  let a : ℝ := Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨4 * D * a ^ 5, by positivity, ?_⟩
  intro κ hκ q x
  let f : E3 → ℝ := fun y => criticalBubble y ^ 4 * decodeCore q y
  let M : ℝ := a ^ 5 * ‖q‖
  have hM : 0 ≤ M := by unfold M; positivity
  have hf : Continuous f :=
    (criticalBubble_smooth.continuous.pow 4).mul (decodeCore_continuous q)
  have hm (y : E3) : |f y| ≤ M * (1 + ‖y‖) ^ (-(5 : ℝ)) := by
    have hp := criticalBubble_pos y
    have hy : 0 < 1 + ‖y‖ := by positivity
    have hpow : (1 + ‖y‖) ^ (-(5 : ℝ)) = ((1 + ‖y‖) ^ (5 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hy.le]
      exact congrArg (fun r : ℝ => r⁻¹) (Real.rpow_natCast (1 + ‖y‖) 5)
    change |criticalBubble y ^ 4 * decodeCore q y| ≤ _
    rw [abs_mul, abs_of_nonneg (pow_nonneg hp.le 4)]
    calc
      _ ≤ criticalBubble y ^ 4 * (‖q‖ * criticalBubble y) :=
        mul_le_mul_of_nonneg_left (decodeCore_bound q y) (pow_nonneg hp.le 4)
      _ = ‖q‖ * criticalBubble y ^ 5 := by ring
      _ ≤ ‖q‖ * (a / (1 + ‖y‖)) ^ 5 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hp.le (criticalBubble_bounds y).2 5) (norm_nonneg q)
      _ = _ := by
        rw [hpow, div_pow]
        unfold M
        ring
  have hi : Integrable f := by
    have hdec : Integrable (fun y : E3 => (1 + ‖y‖) ^ (-(5 : ℝ))) :=
      integrable_one_add_norm (by norm_num [E3])
    refine (hdec.const_mul M).mono' hf.aestronglyMeasurable ?_
    filter_upwards [] with y
    rw [Real.norm_eq_abs]
    exact hm y
  have hF := (newton_contDiff_one hf hi).differentiable_one
  let g : ℝ → ℝ := fun t => newton f (t • x)
  have hd (t : ℝ) : HasDerivAt g (fderiv ℝ (newton f) (t • x) x) t := by
    have hline : HasDerivAt (fun s : ℝ => s • x) x t := by
      have hline' : HasDerivAt (fun s : ℝ => s • x) ((1 : ℝ) • x) t :=
        (hasDerivAt_id' t).smul_const x
      rwa [one_smul] at hline'
    exact (hF (t • x)).hasFDerivAt.comp_hasDerivAt t hline
  have hw : 0 < 1 + ‖x‖ := by positivity
  have hgrad (t : ℝ) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) :
      ‖deriv g t‖ ≤ 4 * D * M / (1 + ‖x‖) := by
    rw [(hd t).deriv]
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hden : (1 + ‖x‖) / 2 ≤ 1 + ‖t • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1) (norm_nonneg x)]
    have hden2 := pow_le_pow_left₀ (by positivity : 0 ≤ (1 + ‖x‖) / 2) hden 2
    calc
      _ ≤ ‖fderiv ℝ (newton f) (t • x)‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (D * M / (1 + ‖t • x‖) ^ 2) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (hbound M hM f hf hm (t • x)).2 (norm_nonneg x)
      _ ≤ (D * M / ((1 + ‖x‖) / 2) ^ 2) * (1 + ‖x‖) := by
        apply mul_le_mul
        · exact div_le_div_of_nonneg_left (mul_nonneg hD.le hM) (by positivity) hden2
        · linarith
        · exact norm_nonneg x
        · positivity
      _ = _ := by field_simp [hw.ne']; ring
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := g) (s := Set.Icc (1 / 2 : ℝ) 2)
    (fun t _ => (hd t).differentiableAt) hgrad (convex_Icc _ _)
    (by norm_num : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2) hκ
  change ‖newton f (κ • x) - newton f ((1 : ℝ) • x)‖ ≤ _ at hmv
  rw [one_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  change (1 + ‖x‖) * |newton f (κ • x) - newton f x| ≤ _
  calc
    _ ≤ (1 + ‖x‖) * (4 * D * M / (1 + ‖x‖) * |κ - 1|) :=
      mul_le_mul_of_nonneg_left hmv hw.le
    _ = 4 * D * a ^ 5 * |κ - 1| * ‖q‖ := by
      unfold M
      field_simp [hw.ne']

/-- The critical Newton source is continuous and integrable for every core input. -/
theorem critical_weighted_source_integrable (q : Core) :
    Continuous (fun y => criticalBubble y ^ 4 * decodeCore q y) ∧
      Integrable (fun y => criticalBubble y ^ 4 * decodeCore q y) := by
  refine ⟨(criticalBubble_smooth.continuous.pow 4).mul (decodeCore_continuous q), ?_⟩
  have hi := relativeProfileSource_integrable 5 criticalProfile criticalProfile_isFastProfile q
  have he : relativeProfileSource 5 criticalProfile q =
      fun y => criticalBubble y ^ 4 * decodeCore q y := by
    funext y
    unfold relativeProfileSource
    rw [coreSplitting_critical_profile_value]
    change criticalBubble y ^ (5 : ℝ) * q y =
      criticalBubble y ^ 4 * (criticalBubble y * q y)
    have hpow : criticalBubble y ^ (5 : ℝ) = criticalBubble y ^ (5 : ℕ) :=
      Real.rpow_natCast (criticalBubble y) 5
    rw [hpow]
    ring
  rw [he] at hi
  exact hi

/-- The critical potential has the expected weighted bound in physical coordinates. -/
theorem critical_weighted_potential_le (q : Core) (x : E3) :
    (1 + ‖x‖) * |newton (fun y => criticalBubble y ^ 4 * decodeCore q y) x| ≤
      (Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) * ‖q‖ := by
  let g : E3 → ℝ := fun y => criticalBubble y ^ 4 * decodeCore q y
  let a : ℝ := Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)
  have hw : 0 < 1 + ‖x‖ := by positivity
  have h := criticalValue_bound q x
  rw [Real.norm_eq_abs] at h
  change |5 * newton g x / criticalBubble x| ≤ 5 * ‖q‖ at h
  rw [abs_div, abs_mul, abs_of_pos (criticalBubble_pos x),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)] at h
  have hh := (div_le_iff₀ (criticalBubble_pos x)).mp h
  have hn : |newton g x| ≤ ‖q‖ * criticalBubble x := by linarith only [hh]
  have hQ : criticalBubble x * (1 + ‖x‖) ≤ a :=
    (le_div_iff₀ hw).mp (criticalBubble_bounds x).2
  change (1 + ‖x‖) * |newton g x| ≤ a * ‖q‖
  calc
    _ ≤ (1 + ‖x‖) * (‖q‖ * criticalBubble x) :=
      mul_le_mul_of_nonneg_left hn hw.le
    _ = (criticalBubble x * (1 + ‖x‖)) * ‖q‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hQ (norm_nonneg _)

/-- A weighted coefficient error controls the fourth-power decay of the source error. -/
theorem weighted_coefficient_source_le (p : ℝ) (P : ProfileData) (η : ℝ)
    (hη : 0 ≤ η) (hcoef : ∀ y : E3, (1 + ‖y‖) ^ 3 *
      |profileValue P y ^ (p - 1) - criticalBubble y ^ 4| ≤ η)
    (q : Core) (y : E3) :
    |(profileValue P y ^ (p - 1) - criticalBubble y ^ 4) * decodeCore q y| ≤
      (η * (Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)) * ‖q‖) *
        (1 + ‖y‖) ^ (-(4 : ℝ)) := by
  let a : ℝ := Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)
  let W : ℝ := 1 + ‖y‖
  have hW : 0 < W := by unfold W; positivity
  have hcoef' : |profileValue P y ^ (p - 1) - criticalBubble y ^ 4| ≤ η / W ^ 3 := by
    apply (le_div_iff₀ (pow_pos hW 3)).mpr
    rw [mul_comm]
    exact hcoef y
  have hq : |decodeCore q y| ≤ ‖q‖ * (a / W) :=
    (decodeCore_bound q y).trans
      (mul_le_mul_of_nonneg_left (criticalBubble_bounds y).2 (norm_nonneg _))
  rw [abs_mul]
  change _ ≤ (η * a * ‖q‖) * W ^ (-(4 : ℝ))
  calc
    _ ≤ (η / W ^ 3) * (‖q‖ * (a / W)) :=
      mul_le_mul hcoef' hq (abs_nonneg _) (div_nonneg hη (pow_nonneg hW.le _))
    _ = _ := by
      rw [Real.rpow_neg hW.le]
      have hpow : W ^ (4 : ℝ) = W ^ (4 : ℕ) := Real.rpow_natCast W 4
      rw [hpow]
      field_simp [hW.ne']

/-- Uniform coefficient, dilation and prefactor errors control the operator norm. -/
theorem profile_operator_error_bound :
    ∃ H : ℝ, 0 < H ∧ ∀ (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
      (η : ℝ), 0 ≤ η → η ≤ 1 / 2 →
        |P.ratio - 1| ≤ η → |p * P.ratio ^ alpha p - 5| ≤ η →
        (∀ y : E3, (1 + ‖y‖) ^ 3 *
          |profileValue P y ^ (p - 1) - criticalBubble y ^ 4| ≤ η) →
        ‖fixedCoreOperator p P hP - criticalOperator‖ ≤ H * η := by
  obtain ⟨D, hD, hbound⟩ := weighted_newton_bounds 4 (by norm_num)
  obtain ⟨L, hL, hdil⟩ := critical_potential_dilation
  let a : ℝ := Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ)
  let b : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  let J : ℝ := 12 * D * a + 6 * L + a
  let H : ℝ := J / b
  have hJ : 0 < J := by unfold J; positivity
  have hH : 0 < H := div_pos hJ hb
  refine ⟨H, hH, ?_⟩
  intro p P hP η hη hη1 hκerr hkerr hcoef
  let κ := P.ratio
  let k := p * P.ratio ^ alpha p
  have hκ : κ ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    have hh := abs_le.mp hκerr
    exact ⟨by linarith only [hh.1, hη1], by linarith only [hh.2, hη1]⟩
  have hk : |k| ≤ 6 := by
    have hh := abs_le.mp hkerr
    exact abs_le.mpr ⟨by linarith only [hh.1, hη1], by linarith only [hh.2, hη1]⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hH.le hη)
  intro q
  apply (core_norm_characterization _ _ (mul_nonneg (mul_nonneg hH.le hη)
    (norm_nonneg q))).mpr
  intro x
  let W : ℝ := 1 + ‖x‖
  have hW : 0 < W := by unfold W; positivity
  let g : E3 → ℝ := fun y => criticalBubble y ^ 4 * decodeCore q y
  let f : E3 → ℝ :=
    fun y => (profileValue P y ^ (p - 1) - criticalBubble y ^ 4) * decodeCore q y
  let M : ℝ := η * a * ‖q‖
  have hM : 0 ≤ M := by unfold M; positivity
  have hf : Continuous f :=
    (((Real.continuous_rpow_const (by linarith [hP.exponent_gt_three])).comp
      hP.contDiff.continuous).sub (criticalBubble_smooth.continuous.pow 4)).mul
        (decodeCore_continuous q)
  have hfg := critical_weighted_source_integrable q
  have hdec (y : E3) : |f y| ≤ M * (1 + ‖y‖) ^ (-(4 : ℝ)) :=
    weighted_coefficient_source_le p P η hη hcoef q y
  have hi : Integrable f := by
    have hh : Integrable (fun y : E3 => (1 + ‖y‖) ^ (-(4 : ℝ))) :=
      integrable_one_add_norm (by norm_num [E3])
    refine (hh.const_mul M).mono' hf.aestronglyMeasurable ?_
    filter_upwards [] with y
    rw [Real.norm_eq_abs]
    exact hdec y
  have hκ0 : 0 ≤ κ := hP.ratio_pos.le
  have hden : W / 2 ≤ 1 + ‖κ • x‖ := by
    unfold W
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ0]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hκ.1) (norm_nonneg x)]
  have hn : W * |newton f (κ • x)| ≤ 2 * D * M := by
    calc
      _ ≤ W * (D * M / (1 + ‖κ • x‖)) :=
        mul_le_mul_of_nonneg_left (hbound M hM f hf hdec (κ • x)).1 hW.le
      _ ≤ W * (D * M / (W / 2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (mul_nonneg hD.le hM) (by positivity) hden) hW.le
      _ = _ := by field_simp [hW.ne']
  have hg : W * |newton g (κ • x) - newton g x| ≤ L * η * ‖q‖ :=
    (hdil κ hκ q x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκerr hL.le)
        (norm_nonneg _))
  have hg0 : W * |newton g x| ≤ a * ‖q‖ := critical_weighted_potential_le q x
  have hs : (fun y => profileValue P y ^ (p - 1) * decodeCore q y) =
      fun y => f y + g y := by
    funext y
    unfold f g
    ring
  have hc : decodeCore (criticalOperator q) x = 5 * newton g x := by
    change criticalBubble x * (5 * newton g x / criticalBubble x) = _
    field_simp [(criticalBubble_pos x).ne']
  have heq : decodeCore ((fixedCoreOperator p P hP - criticalOperator) q) x =
      k * newton f (κ • x) + k * (newton g (κ • x) - newton g x) +
        (k - 5) * newton g x := by
    have hsub : decodeCore ((fixedCoreOperator p P hP - criticalOperator) q) x =
        decodeCore (fixedCoreOperator p P hP q) x - decodeCore (criticalOperator q) x := by
      change criticalBubble x * ((fixedCoreOperator p P hP q) x -
        (criticalOperator q) x) = criticalBubble x * (fixedCoreOperator p P hP q) x -
        criticalBubble x * (criticalOperator q) x
      ring
    rw [hsub, fixedCoreOperator_formula, hc, hs,
      coreSplitting_newton_add hf hi hfg.1 hfg.2]
    change k * (newton f (κ • x) + newton g (κ • x)) - 5 * newton g x = _
    ring
  have habs : |decodeCore ((fixedCoreOperator p P hP - criticalOperator) q) x| ≤
      |k| * |newton f (κ • x)| + |k| * |newton g (κ • x) - newton g x| +
        |k - 5| * |newton g x| := by
    rw [heq]
    calc
      _ ≤ |k * newton f (κ • x) + k * (newton g (κ • x) - newton g x)| +
          |(k - 5) * newton g x| := abs_add_le _ _
      _ ≤ |k * newton f (κ • x)| + |k * (newton g (κ • x) - newton g x)| +
          |(k - 5) * newton g x| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ = _ := by simp only [abs_mul]
  have hweight : W * |decodeCore ((fixedCoreOperator p P hP - criticalOperator) q) x| ≤
      J * η * ‖q‖ := calc
    _ ≤ W * (|k| * |newton f (κ • x)| +
      |k| * |newton g (κ • x) - newton g x| + |k - 5| * |newton g x|) :=
      mul_le_mul_of_nonneg_left habs hW.le
    _ = |k| * (W * |newton f (κ • x)|) +
      |k| * (W * |newton g (κ • x) - newton g x|) +
        |k - 5| * (W * |newton g x|) := by ring
    _ ≤ 6 * (2 * D * M) + 6 * (L * η * ‖q‖) + η * (a * ‖q‖) :=
      add_le_add (add_le_add
        (mul_le_mul hk hn (by positivity) (by norm_num))
        (mul_le_mul hk hg (by positivity) (by norm_num)))
          (mul_le_mul hkerr hg0 (by positivity) hη)
    _ = _ := by unfold J M; ring
  have hQ : b ≤ criticalBubble x * W :=
    (div_le_iff₀ hW).mp (criticalBubble_bounds x).1
  have ht : J * η * ‖q‖ ≤ W * (H * η * ‖q‖ * criticalBubble x) := calc
    _ = (H * η * ‖q‖) * b := by unfold H; field_simp [hb.ne']
    _ ≤ (H * η * ‖q‖) * (criticalBubble x * W) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = _ := by ring
  by_contra! hn
  exact (not_lt_of_ge (hweight.trans ht)) (mul_lt_mul_of_pos_left hn hW)

/-- The profile linearizations converge in operator norm on the fixed core space. -/
theorem fixedCoreOperator_limit (B : ProfileBranch) (hB : IsProfileBranch B) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℝ, ∀ hp : p ∈ Set.Ioo (5 - B.radius) (5 + B.radius),
        |p - 5| < δ →
          ‖fixedCoreOperator p (B.profile p) (hB.fast p hp) - criticalOperator‖ < ε := by
  intro ε hε
  obtain ⟨H, hH, hbound⟩ := profile_operator_error_bound
  let η : ℝ := min (1 / 2) (ε / (2 * H))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  obtain ⟨d, hd, hcoef⟩ := profile_coefficient_limit B hB η hη
  have h5 : (5 : ℝ) ∈ fowlerBranchInterval (profileFowlerBranch B) := by
    change 5 - B.radius < 5 ∧ (5 : ℝ) < 5 + B.radius
    constructor <;> linarith only [hB.radius_pos]
  have hlog : ContinuousAt B.logRatio 5 :=
    (hB.fowler.logRatio_contDiff.continuousOn 5 h5).continuousAt
      (isOpen_Ioo.mem_nhds h5)
  have hα : ContinuousAt alpha 5 := by
    unfold alpha
    exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by norm_num)
  let k : ℝ → ℝ := fun p => p * Real.exp (B.logRatio p * alpha p)
  have hk : ContinuousAt k 5 :=
    continuousAt_id.mul (Real.continuous_exp.continuousAt.comp (hlog.mul hα))
  have hκ : ContinuousAt (fun p => Real.exp (B.logRatio p)) 5 :=
    Real.continuous_exp.continuousAt.comp hlog
  obtain ⟨e, he, hnearκ⟩ := Metric.continuousAt_iff.mp hκ η hη
  obtain ⟨f, hf, hneark⟩ := Metric.continuousAt_iff.mp hk η hη
  let δ : ℝ := min d (min e f)
  refine ⟨δ, lt_min hd (lt_min he hf), ?_⟩
  intro p hp hpd
  have hpB : p ∈ profileBranchInterval B := hp
  have hpe : dist p 5 < e := by
    rw [Real.dist_eq]
    exact hpd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hpf : dist p 5 < f := by
    rw [Real.dist_eq]
    exact hpd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlog5 : B.logRatio 5 = 0 := hB.fowler.logRatio_critical
  have hκerr := hnearκ hpe
  change dist (Real.exp (B.logRatio p)) (Real.exp (B.logRatio 5)) < η at hκerr
  rw [hlog5, Real.exp_zero, Real.dist_eq, ← hB.ratio_eq_exp p hpB] at hκerr
  have hkerr := hneark hpf
  change dist (k p) (k 5) < η at hkerr
  have hk5 : k 5 = 5 := by unfold k; rw [hlog5, zero_mul, Real.exp_zero, mul_one]
  have hkp : k p = p * (B.profile p).ratio ^ alpha p := by
    unfold k
    rw [hB.ratio_eq_exp p hpB, Real.exp_mul]
  rw [Real.dist_eq, hk5, hkp] at hkerr
  have h := hbound p (B.profile p) (hB.fast p hpB) η hη.le hη1
    hκerr.le hkerr.le (fun y => (hcoef p (hpd.trans_le (min_le_left _ _)) y).le)
  have hhalf : H * η ≤ ε / 2 := calc
    _ ≤ H * (ε / (2 * H)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hH.le
    _ = _ := by field_simp [hH.ne']
  exact h.trans_lt (hhalf.trans_lt (by linarith only [hε]))

/-- Decoding a dilation mode recovers its physical derivative expression. -/
theorem coreSplitting_decode_dilation (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (x : E3) :
    decodeCore (dilationCore p P hP) x = radialDilationMode p P x := by
  change criticalBubble x * (dilationValue p P x / criticalBubble x) =
    dilationValue p P x
  field_simp [(criticalBubble_pos x).ne']

/-- Decoding a translation mode recovers the radial translation expression. -/
theorem coreSplitting_decode_translation (p : ℝ) (P : ProfileData)
    (hP : IsFastProfile p P) (i : Fin 3) (x : E3) :
    decodeCore (translationCore p P hP i) x = radialTranslationMode P i x := by
  unfold radialTranslationMode
  change criticalBubble x * (translationValue P i x / criticalBubble x) = _
  unfold translationValue
  rw [coreSplitting_coordinate_eq]
  field_simp [(criticalBubble_pos x).ne']

/-- A weighted uniform physical difference bounds the norm of the core difference. -/
theorem coreSplitting_weighted_difference (q r : Core) (e : ℝ) (he : 0 ≤ e)
    (h : ∀ x : E3, (1 + ‖x‖) * |decodeCore q x - decodeCore r x| ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * e) : ‖q - r‖ ≤ e := by
  apply (core_norm_characterization (q - r) e he).mpr
  intro x
  have hw : 0 < 1 + ‖x‖ := by positivity
  have hb := (div_le_iff₀ hw).mp (criticalBubble_bounds x).1
  have hdiff : decodeCore (q - r) x = decodeCore q x - decodeCore r x := by
    change criticalBubble x * (q x - r x) =
      criticalBubble x * q x - criticalBubble x * r x
    ring
  have hu := h x
  rw [← hdiff] at hu
  have hh : (3 : ℝ) ^ (1 / 4 : ℝ) * e ≤
      (1 + ‖x‖) * (e * criticalBubble x) := calc
    _ ≤ (criticalBubble x * (1 + ‖x‖)) * e :=
      mul_le_mul_of_nonneg_right hb he
    _ = _ := by ring
  by_contra! hn
  exact (not_lt_of_ge (hu.trans hh))
    (mul_lt_mul_of_pos_left hn hw)

/-- The five exact modes converge to their critical values in the fixed core norm. -/
theorem profileMode_limit (B : ProfileBranch) (hB : IsProfileBranch B) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℝ, ∀ hp : p ∈ Set.Ioo (5 - B.radius) (5 + B.radius),
        |p - 5| < δ → ∀ i : Fin 5,
          ‖profileMode p (B.profile p) (hB.fast p hp) i - criticalMode i‖ < ε := by
  intro ε hε
  let b : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨d₀, hd₀, h₀⟩ := Metric.tendsto_nhds_nhds.mp hB.core_tendsto ε hε
  obtain ⟨d₁, hd₁, h₁⟩ :=
    profileBranch_dilation_convergence B hB (b * (ε / 2)) (by positivity)
  obtain ⟨d₂, hd₂, h₂⟩ :=
    profileBranch_translation_convergence B hB (b * (ε / 2)) (by positivity)
  let hQ := criticalProfile_isFastProfile
  have hc := critical_profile_modes hQ
  refine ⟨min d₀ (min d₁ d₂), lt_min hd₀ (lt_min hd₁ hd₂), ?_⟩
  intro p hp hp' i
  have hp₀ : |p - 5| < d₀ := hp'.trans_le (min_le_left _ _)
  have hp₁ : |p - 5| < d₁ :=
    hp'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hp₂ : |p - 5| < d₂ :=
    hp'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdil : ‖dilationCore p (B.profile p) (hB.fast p hp) -
      dilationCore 5 criticalProfile hQ‖ < ε := by
    have hh : ‖dilationCore p (B.profile p) (hB.fast p hp) -
        dilationCore 5 criticalProfile hQ‖ ≤ ε / 2 := by
      apply coreSplitting_weighted_difference _ _ _ (by positivity)
      intro x
      rw [coreSplitting_decode_dilation, coreSplitting_decode_dilation]
      exact (h₁ p hp₁ x).le
    exact hh.trans_lt (by linarith)
  have htrans (j : Fin 3) : ‖translationCore p (B.profile p) (hB.fast p hp) j -
      translationCore 5 criticalProfile hQ j‖ < ε := by
    have hh : ‖translationCore p (B.profile p) (hB.fast p hp) j -
        translationCore 5 criticalProfile hQ j‖ ≤ ε / 2 := by
      apply coreSplitting_weighted_difference _ _ _ (by positivity)
      intro x
      rw [coreSplitting_decode_translation, coreSplitting_decode_translation]
      exact (h₂ p hp₂ j x).le
    exact hh.trans_lt (by linarith)
  fin_cases i
  · change ‖(B.profile p).core - (1 : Core)‖ < ε
    have hdist : dist p 5 < d₀ := by rw [Real.dist_eq]; exact hp₀
    have hh := h₀ hdist
    rw [dist_eq_norm] at hh
    exact hh
  · change ‖dilationCore p (B.profile p) (hB.fast p hp) -
      (-1 / 2 : ℝ) • criticalCoordinate 3‖ < ε
    rw [← hc.1]
    exact hdil
  · change ‖translationCore p (B.profile p) (hB.fast p hp) 0 -
      (-1 / 2 : ℝ) • criticalCoordinate (0 : Fin 4)‖ < ε
    have hh := hc.2 (0 : Fin 3)
    change translationCore 5 criticalProfile hQ 0 =
      (-1 / 2 : ℝ) • criticalCoordinate (0 : Fin 4) at hh
    rw [← hh]
    exact htrans 0
  · change ‖translationCore p (B.profile p) (hB.fast p hp) 1 -
      (-1 / 2 : ℝ) • criticalCoordinate (1 : Fin 4)‖ < ε
    have hh := hc.2 (1 : Fin 3)
    change translationCore 5 criticalProfile hQ 1 =
      (-1 / 2 : ℝ) • criticalCoordinate (1 : Fin 4) at hh
    rw [← hh]
    exact htrans 1
  · change ‖translationCore p (B.profile p) (hB.fast p hp) 2 -
      (-1 / 2 : ℝ) • criticalCoordinate (2 : Fin 4)‖ < ε
    have hh := hc.2 (2 : Fin 3)
    change translationCore 5 criticalProfile hQ 2 =
      (-1 / 2 : ℝ) • criticalCoordinate (2 : Fin 4) at hh
    rw [← hh]
    exact htrans 2

/-- Telescoping ordered powers in an arbitrary, possibly noncommutative ring. -/
theorem coreSplitting_power_difference_ring {R : Type*} [Ring R] (B B₀ : R) (m : ℕ) :
    B ^ m - B₀ ^ m =
      ∑ k ∈ Finset.range m, B₀ ^ (m - 1 - k) * (B - B₀) * B ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hs : (∑ k ∈ Finset.range m, B₀ ^ (m + 1 - 1 - k) * (B - B₀) * B ^ k) =
        B₀ * (∑ k ∈ Finset.range m, B₀ ^ (m - 1 - k) * (B - B₀) * B ^ k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have he : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
      rw [he, pow_succ']
      simp only [mul_assoc]
    rw [hs, ← ih, pow_succ' B m, pow_succ' B₀ m]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [mul_sub, sub_mul]
    abel

section OperatorPowers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The noncommutative telescoping identity for a difference of operator powers. -/
theorem operator_power_difference (B B₀ : X →L[ℝ] X) (m : ℕ) :
    B ^ m - B₀ ^ m =
      ∑ k ∈ Finset.range m, B₀ ^ (m - 1 - k) * (B - B₀) * B ^ k := by
  exact coreSplitting_power_difference_ring B B₀ m

/-- The finite geometric convolution identity. -/
theorem geometric_convolution (r q : ℝ) (m : ℕ) :
    (q - r) * (∑ k ∈ Finset.range m, r ^ (m - 1 - k) * q ^ k) =
      q ^ m - r ^ m := by
  calc
    (q - r) * (∑ k ∈ Finset.range m, r ^ (m - 1 - k) * q ^ k) =
        ∑ k ∈ Finset.range m, r ^ (m - 1 - k) * (q - r) * q ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = q ^ m - r ^ m := (coreSplitting_power_difference_ring q r m).symm

/-- A geometric operator-power bound persists under a quantified perturbation. -/
theorem operator_power_perturbation (B₀ B : X →L[ℝ] X) (C₀ r q : ℝ)
    (hC : 1 ≤ C₀) (hr : 0 < r) (hrq : r < q) (hq : q < 1)
    (hB₀ : ∀ m : ℕ, ‖B₀ ^ m‖ ≤ C₀ * r ^ m)
    (hclose : ‖B - B₀‖ * C₀ ≤ q - r) :
    ∀ m : ℕ, ‖B ^ m‖ ≤ C₀ * q ^ m := by
  have hC0 : 0 ≤ C₀ := by linarith
  have hq0 : 0 < q := hr.trans hrq
  have hcoef : ‖B - B₀‖ * C₀ ^ 2 ≤ C₀ * (q - r) := calc
    _ = (‖B - B₀‖ * C₀) * C₀ := by ring
    _ ≤ (q - r) * C₀ := mul_le_mul_of_nonneg_right hclose hC0
    _ = _ := by ring
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let s : ℝ := ∑ k ∈ Finset.range m, r ^ (m - 1 - k) * q ^ k
    have hs : 0 ≤ s := by
      dsimp [s]
      exact Finset.sum_nonneg (fun k _ => mul_nonneg
        (pow_nonneg hr.le _) (pow_nonneg hq0.le _))
    have hdiff : ‖B ^ m - B₀ ^ m‖ ≤ (‖B - B₀‖ * C₀ ^ 2) * s := by
      rw [operator_power_difference]
      dsimp only [s]
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro k hk
      have hk' := ih k (Finset.mem_range.mp hk)
      calc
        ‖B₀ ^ (m - 1 - k) * (B - B₀) * B ^ k‖ ≤
            (‖B₀ ^ (m - 1 - k)‖ * ‖B - B₀‖) * ‖B ^ k‖ :=
          (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (C₀ * r ^ (m - 1 - k) * ‖B - B₀‖) * (C₀ * q ^ k) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (hB₀ _) (norm_nonneg _)) hk'
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hgeom : (q - r) * s = q ^ m - r ^ m := geometric_convolution r q m
    calc
      ‖B ^ m‖ = ‖B ^ m - B₀ ^ m + B₀ ^ m‖ := by rw [sub_add_cancel]
      _ ≤ ‖B ^ m - B₀ ^ m‖ + ‖B₀ ^ m‖ := norm_add_le _ _
      _ ≤ (‖B - B₀‖ * C₀ ^ 2) * s + C₀ * r ^ m :=
        add_le_add hdiff (hB₀ m)
      _ ≤ (C₀ * (q - r)) * s + C₀ * r ^ m :=
        add_le_add (mul_le_mul_of_nonneg_right hcoef hs) le_rfl
      _ = C₀ * q ^ m := by rw [mul_assoc C₀, hgeom]; ring

end OperatorPowers

section InvariantGraph

variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The explicit operator series for an invariant stable graph. -/
def invariantGraph (Dinv : X →L[ℝ] X) (C : Y →L[ℝ] X) (B : Y →L[ℝ] Y) :
    Y →L[ℝ] X :=
  -(∑' m : ℕ, (Dinv ^ (m + 1)).comp (C.comp (B ^ m)))

omit [CompleteSpace Y] in
/-- The graph series is summable when the stable and inverse-unstable rates multiply below one. -/
theorem invariantGraph_summable (Dinv : X →L[ℝ] X)
    (C : Y →L[ℝ] X) (B : Y →L[ℝ] Y) (C₀ κ q : ℝ)
    (_hC₀ : 0 ≤ C₀) (hκ : 0 < κ) (hq : 0 ≤ q) (hrate : κ * q < 1)
    (hD : ‖Dinv‖ ≤ κ) (hB : ∀ m : ℕ, ‖B ^ m‖ ≤ C₀ * q ^ m) :
    Summable (fun m : ℕ => (Dinv ^ (m + 1)).comp (C.comp (B ^ m))) := by
  have hs : Summable (fun m : ℕ => (κ * q) ^ m) :=
    summable_geometric_of_lt_one (mul_nonneg hκ.le hq) hrate
  have hs' : Summable (fun m : ℕ => (κ * ‖C‖ * C₀) * (κ * q) ^ m) :=
    hs.mul_left (κ * ‖C‖ * C₀)
  refine hs'.of_norm_bounded ?_
  intro m
  have hpow : ‖Dinv ^ (m + 1)‖ ≤ κ ^ (m + 1) :=
    (norm_pow_le' Dinv (Nat.succ_pos m)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hD _)
  calc
    ‖(Dinv ^ (m + 1)).comp (C.comp (B ^ m))‖ ≤
        ‖Dinv ^ (m + 1)‖ * (‖C‖ * ‖B ^ m‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _))
    _ ≤ κ ^ (m + 1) * (‖C‖ * (C₀ * q ^ m)) := by
      exact mul_le_mul hpow
        (mul_le_mul_of_nonneg_left (hB m) (norm_nonneg _)) (by positivity) (by positivity)
    _ = _ := by rw [pow_succ, mul_pow]; ring

omit [CompleteSpace Y] in
/-- Reindexing the graph series gives the Sylvester equation. -/
theorem invariantGraph_equation (D Dinv : X →L[ℝ] X)
    (C : Y →L[ℝ] X) (B : Y →L[ℝ] Y) (C₀ κ q : ℝ)
    (hleft : D * Dinv = 1) (_hright : Dinv * D = 1)
    (hC₀ : 0 ≤ C₀) (hκ : 0 < κ) (hq : 0 ≤ q) (hrate : κ * q < 1)
    (hD : ‖Dinv‖ ≤ κ) (hB : ∀ m : ℕ, ‖B ^ m‖ ≤ C₀ * q ^ m) :
    D.comp (invariantGraph Dinv C B) -
      (invariantGraph Dinv C B).comp B = -C := by
  let F : ℕ → (Y →L[ℝ] X) :=
    fun m => (Dinv ^ (m + 1)).comp (C.comp (B ^ m))
  have hs : Summable F :=
    invariantGraph_summable Dinv C B C₀ κ q hC₀ hκ hq hrate hD hB
  let post : (Y →L[ℝ] X) →L[ℝ] (Y →L[ℝ] X) :=
    ContinuousLinearMap.compL ℝ Y X X D
  let pre : (Y →L[ℝ] X) →L[ℝ] (Y →L[ℝ] X) :=
    (ContinuousLinearMap.compL ℝ Y Y X).flip B
  have hpost (m : ℕ) : post (F m) = (Dinv ^ m).comp (C.comp (B ^ m)) := by
    have hd : D * Dinv ^ (m + 1) = Dinv ^ m := by
      rw [pow_succ', ← mul_assoc, hleft, one_mul]
    apply ContinuousLinearMap.ext
    intro y
    change (D * Dinv ^ (m + 1)) (C ((B ^ m) y)) = (Dinv ^ m) (C ((B ^ m) y))
    rw [hd]
  have hhead : post (F 0) = C := by
    rw [hpost]
    apply ContinuousLinearMap.ext
    intro y
    rfl
  have htail (m : ℕ) : post (F (m + 1)) = pre (F m) := by
    rw [hpost]
    apply ContinuousLinearMap.ext
    intro y
    change (Dinv ^ (m + 1)) (C ((B ^ (m + 1)) y)) =
      (Dinv ^ (m + 1)) (C ((B ^ m) (B y)))
    rw [pow_succ B m, mul_apply_eq_comp]
  have hsum : post (∑' m, F m) = C + pre (∑' m, F m) := by
    rw [post.map_tsum hs, (hs.hasSum.mapL post).summable.tsum_eq_zero_add,
      hhead, pre.map_tsum hs]
    congr 1
    exact tsum_congr htail
  change post (-(∑' m, F m)) - pre (-(∑' m, F m)) = -C
  simp only [map_neg, hsum]
  abel

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The invariant graph shear is a bounded isomorphism with an explicit inverse. -/
theorem graph_shear_exists (L : Y →L[ℝ] X) :
    ∃ S : (X × Y) ≃L[ℝ] (X × Y),
      (∀ x y, S (x, y) = (x + L y, y)) ∧
        ∀ x y, S.symm (x, y) = (x - L y, y) := by
  let S : (X × Y) ≃L[ℝ] (X × Y) :=
    { toLinearEquiv :=
        { toFun := fun z => (z.1 + L z.2, z.2)
          invFun := fun z => (z.1 - L z.2, z.2)
          left_inv := by
            rintro ⟨x, y⟩
            change (x + L y - L y, y) = (x, y)
            simp
          right_inv := by
            rintro ⟨x, y⟩
            change (x - L y + L y, y) = (x, y)
            simp
          map_add' := by
            rintro ⟨x, y⟩ ⟨u, v⟩
            change (x + u + L (y + v), y + v) =
              (x + L y + (u + L v), y + v)
            rw [map_add]
            congr 1
            abel
          map_smul' := by
            rintro c ⟨x, y⟩
            change (c • x + L (c • y), c • y) = (c • (x + L y), c • y)
            simp [smul_add] }
      continuous_toFun :=
        (continuous_fst.add (L.continuous.comp continuous_snd)).prodMk continuous_snd
      continuous_invFun :=
        (continuous_fst.sub (L.continuous.comp continuous_snd)).prodMk continuous_snd }
  exact ⟨S, fun _ _ => rfl, fun _ _ => rfl⟩

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The graph equation eliminates the upper-right block by the explicit shear. -/
theorem graph_shear_identity (D : X →L[ℝ] X) (C : Y →L[ℝ] X)
    (B : Y →L[ℝ] Y) (L : Y →L[ℝ] X)
    (hL : D.comp L - L.comp B = -C) (x : X) (y : Y) :
    D (x + L y) + C y = D x + L (B y) := by
  have h := congrArg (fun T : Y →L[ℝ] X => T y) hL
  change D (L y) - L (B y) = -C y at h
  have ha : D (L y) + C y = L (B y) := calc
    _ = (D (L y) - L (B y)) + C y + L (B y) := by abel
    _ = _ := by rw [h]; abel
  rw [map_add, add_assoc, ha]

end InvariantGraph

/-- A common constant for all powers of the critical stable operator. -/
def stablePowerConstant : ℝ := 1 + 35 * Real.pi / 8

/-- The diagonal operator for the five exact eigenvalues, with the maximum norm. -/
def fiveDiagonal (p κ : ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearMap.pi
    (fun i => coreEigenvalue p κ i • ContinuousLinearMap.proj i)

/-- The explicit diagonal inverse on the five exact modes. -/
def fiveDiagonalInverse (p κ : ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearMap.pi
    (fun i => (coreEigenvalue p κ i)⁻¹ • ContinuousLinearMap.proj i)

/-- The finite diagonal inverse is a two-sided inverse. -/
theorem fiveDiagonal_inverse (p κ : ℝ) (hp : p ≠ 0) (hκ : κ ≠ 0) :
    fiveDiagonal p κ * fiveDiagonalInverse p κ = 1 ∧
      fiveDiagonalInverse p κ * fiveDiagonal p κ = 1 := by
  have hn (i : Fin 5) : coreEigenvalue p κ i ≠ 0 := by
    unfold coreEigenvalue
    split_ifs <;> simp [hp, hκ]
  constructor
  · apply ContinuousLinearMap.ext
    intro c
    funext i
    change coreEigenvalue p κ i * ((coreEigenvalue p κ i)⁻¹ * c i) = c i
    rw [← mul_assoc, mul_inv_cancel₀ (hn i), one_mul]
  · apply ContinuousLinearMap.ext
    intro c
    funext i
    change (coreEigenvalue p κ i)⁻¹ * (coreEigenvalue p κ i * c i) = c i
    rw [← mul_assoc, inv_mul_cancel₀ (hn i), one_mul]

/-- The diagonal inverse has maximum-norm operator norm equal to the dilation ratio. -/
theorem fiveDiagonalInverse_norm (p κ : ℝ) (hp : 4 < p) (hκ : 1 < κ) :
    ‖fiveDiagonalInverse p κ‖ = κ := by
  have hp0 : 0 < p := by linarith
  have hκ0 : 0 < κ := by linarith
  have he (i : Fin 5) : ‖(coreEigenvalue p κ i)⁻¹‖ ≤ κ := by
    by_cases h0 : i = 0
    · rw [coreEigenvalue, if_pos h0, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0)]
      have h : p⁻¹ ≤ 1 := by
        rw [← one_div]
        exact (div_le_iff₀ hp0).2 (by linarith)
      exact h.trans hκ.le
    · by_cases h1 : i = 1
      · simp [coreEigenvalue, h1, hκ.le]
      · simp [coreEigenvalue, h0, h1, Real.norm_eq_abs, abs_of_pos hκ0]
  apply le_antisymm
  · apply (fiveDiagonalInverse p κ).opNorm_le_bound hκ0.le
    intro c
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hκ0.le (norm_nonneg c))).2
    intro i
    change ‖(coreEigenvalue p κ i)⁻¹ * c i‖ ≤ κ * ‖c‖
    rw [norm_mul]
    exact mul_le_mul (he i) (norm_le_pi_norm c i) (norm_nonneg _) hκ0.le
  · let c : Fin 5 → ℝ := Pi.single 2 1
    have hc : ‖c‖ = 1 := by
      dsimp [c]
      rw [Pi.norm_single, norm_one]
    have hv : fiveDiagonalInverse p κ c (2 : Fin 5) = κ := by
      change (coreEigenvalue p κ 2)⁻¹ * c 2 = κ
      have he2 : coreEigenvalue p κ (2 : Fin 5) = κ⁻¹ := by
        unfold coreEigenvalue
        rw [if_neg (by decide : (2 : Fin 5) ≠ 0),
          if_neg (by decide : (2 : Fin 5) ≠ 1)]
      rw [he2, inv_inv]
      simp [c]
    have h := norm_le_pi_norm (fiveDiagonalInverse p κ c) (2 : Fin 5)
    rw [hv, Real.norm_eq_abs, abs_of_pos hκ0] at h
    exact h.trans (by simpa only [hc, mul_one] using (fiveDiagonalInverse p κ).le_opNorm c)

/-- The finite-mode synthesis map is bounded because its domain is finite dimensional. -/
def coreSplitting_synthesis (v : Fin 5 → Core) : (Fin 5 → ℝ) →L[ℝ] Core where
  toLinearMap := Fintype.linearCombination ℝ v
  cont := LinearMap.continuous_of_finiteDimensional _

/-- Synthesis sends the finite coordinates to their linear combination. -/
theorem coreSplitting_synthesis_apply (v : Fin 5 → Core) (c : Fin 5 → ℝ) :
    coreSplitting_synthesis v c = ∑ i : Fin 5, c i • v i := rfl

/-- Synthesis together with stable inclusion gives a bounded map from the product. -/
def coreSplitting_coordinate_map (v : Fin 5 → Core) :
    ((Fin 5 → ℝ) × StableCore) →L[ℝ] Core :=
  (coreSplitting_synthesis v).coprod coreLowProjection.ker.subtypeL

/-- The coordinate map adds the finite-mode synthesis and stable part. -/
theorem coreSplitting_coordinate_apply (v : Fin 5 → Core) (c : Fin 5 → ℝ)
    (f : StableCore) :
    coreSplitting_coordinate_map v (c, f) = (∑ i : Fin 5, c i • v i) + (f : Core) :=
  rfl

/-- The low projection fixes its entire range. -/
theorem coreLowProjection_apply_of_mem_range (x : Core)
    (hx : x ∈ LinearMap.range coreLowProjection.toLinearMap) :
    coreLowProjection x = x := by
  obtain ⟨y, hy⟩ := hx
  change coreLowProjection y = x at hy
  rw [← hy]
  have h := congrArg (fun A : Core →L[ℝ] Core => A y) coreLowProjection_idempotent
  exact h

/-- The critical core is the bounded direct sum of its five modes and stable kernel. -/
theorem critical_direct_sum :
    ∃ S : ((Fin 5 → ℝ) × StableCore) ≃L[ℝ] Core,
      ∀ c f, S (c, f) = (∑ i : Fin 5, c i • criticalMode i) + (f : Core) := by
  let F := coreSplitting_synthesis criticalMode
  let T := coreSplitting_coordinate_map criticalMode
  have hF (c : Fin 5 → ℝ) : coreLowProjection (F c) = F c := by
    apply coreLowProjection_apply_of_mem_range
    rw [coreLowProjection_range, ← Fintype.range_linearCombination]
    exact ⟨c, rfl⟩
  have hi : Function.Injective T := by
    rintro ⟨c, f⟩ ⟨d, g⟩ he
    change F c + (f : Core) = F d + (g : Core) at he
    have hf : coreLowProjection (f : Core) = 0 := f.property
    have hg : coreLowProjection (g : Core) = 0 := g.property
    have hh := congrArg coreLowProjection he
    simp only [map_add, hF, hf, hg, add_zero] at hh
    have hcd : c = d :=
      criticalMode_linearIndependent.fintypeLinearCombination_injective hh
    subst d
    have hfg : f = g := Subtype.ext (add_left_cancel he)
    rw [hfg]
  have hs : Function.Surjective T := by
    intro x
    have hr : coreLowProjection x ∈ Submodule.span ℝ (Set.range criticalMode) := by
      rw [← coreLowProjection_range]
      exact ⟨x, rfl⟩
    rw [← Fintype.range_linearCombination] at hr
    obtain ⟨c, hc⟩ := hr
    change (∑ i : Fin 5, c i • criticalMode i) = coreLowProjection x at hc
    have hfixed : coreLowProjection (coreLowProjection x) = coreLowProjection x :=
      coreLowProjection_apply_of_mem_range _ ⟨x, rfl⟩
    let f : StableCore := ⟨x - coreLowProjection x, by
      change coreLowProjection (x - coreLowProjection x) = 0
      rw [map_sub, hfixed, sub_self]⟩
    refine ⟨(c, f), ?_⟩
    rw [coreSplitting_coordinate_apply, hc]
    change coreLowProjection x + (x - coreLowProjection x) = x
    abel
  refine ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), ?_⟩
  intro c f
  rw [ContinuousLinearEquiv.coeFn_ofBijective]
  exact coreSplitting_coordinate_apply criticalMode c f

/-- Nearby choices of the five vectors retain a bounded coordinate isomorphism. -/
theorem nearby_mode_coordinates :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin 5 → Core,
      (∀ i, ‖v i - criticalMode i‖ < δ) →
        ∃ S : ((Fin 5 → ℝ) × StableCore) ≃L[ℝ] Core,
          ∀ c f, S (c, f) = (∑ i : Fin 5, c i • v i) + (f : Core) := by
  obtain ⟨S, hS⟩ := critical_direct_sum
  let X := (Fin 5 → ℝ) × StableCore
  let U : X →L[ℝ] Core := S.toContinuousLinearMap
  let V : Core →L[ℝ] X := S.symm.toContinuousLinearMap
  let δ : ℝ := 1 / (10 * (‖V‖ + 1))
  have hden : 0 < 10 * (‖V‖ + 1) := by positivity
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_⟩
  intro v hv
  let T : X →L[ℝ] Core := coreSplitting_coordinate_map v
  have hd : ‖U - T‖ ≤ 5 * δ := by
    apply (U - T).opNorm_le_bound (by positivity)
    rintro ⟨c, f⟩
    change ‖S (c, f) - coreSplitting_coordinate_map v (c, f)‖ ≤ _
    rw [hS, coreSplitting_coordinate_apply]
    have he : (∑ i : Fin 5, c i • criticalMode i) + (f : Core) -
        ((∑ i : Fin 5, c i • v i) + (f : Core)) =
        ∑ i : Fin 5, c i • (criticalMode i - v i) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [he]
    calc
      _ ≤ ∑ i : Fin 5, ‖c i • (criticalMode i - v i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 5, ‖(c, f)‖ * δ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        have hc : ‖c i‖ ≤ ‖(c, f)‖ := by
          rw [Prod.norm_def]
          exact (norm_le_pi_norm c i).trans (le_max_left _ _)
        have hvi : ‖criticalMode i - v i‖ ≤ δ := by
          rw [norm_sub_rev]
          exact (hv i).le
        exact mul_le_mul hc hvi (norm_nonneg _) (norm_nonneg _)
      _ = 5 * δ * ‖(c, f)‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num; ring
  let W : X →L[ℝ] X := V.comp (U - T)
  have hW : ‖W‖ < 1 := calc
    ‖W‖ ≤ ‖V‖ * ‖U - T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖V‖ * (5 * δ) := mul_le_mul_of_nonneg_left hd (norm_nonneg V)
    _ = (5 * ‖V‖) / (10 * (‖V‖ + 1)) := by unfold δ; ring
    _ < 1 := (div_lt_iff₀ hden).mpr (by linarith [norm_nonneg V])
  have hcomp : V.comp T = 1 - W := by
    apply ContinuousLinearMap.ext
    intro z
    change V (T z) = z - V (U z - T z)
    rw [map_sub]
    have hVU : V (U z) = z := S.symm_apply_apply z
    rw [hVU]
    abel
  have hbij : Function.Bijective (V.comp T) := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mp
    rw [hcomp]
    exact isUnit_one_sub_of_norm_lt_one hW
  have hi : Function.Injective T := by
    intro x y hxy
    exact hbij.1 (congrArg V hxy)
  have hs : Function.Surjective T := by
    intro x
    obtain ⟨z, hz⟩ := hbij.2 (V x)
    have hz' : V (T z) = V x := hz
    exact ⟨z, S.symm.injective hz'⟩
  refine ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), ?_⟩
  intro c f
  rw [ContinuousLinearEquiv.coeFn_ofBijective]
  exact coreSplitting_coordinate_apply v c f

/-- Endomorphisms of the stable core carry their standard operator norm. -/
instance stableCoreOperatorNorm : Norm (StableCore →L[ℝ] StableCore) :=
  ContinuousLinearMap.hasOpNorm

/-- Restriction of the critical operator to its invariant stable subspace. -/
def criticalStableLinearOperator : StableCore →L[ℝ] StableCore :=
  (criticalOperator.comp coreLowProjection.ker.subtypeL).codRestrict
    coreLowProjection.ker (fun f => criticalOperator_preserves_stable f f.property)

/-- Stable iterates agree with the ambient critical iterates. -/
theorem criticalStableLinearOperator_pow_apply (m : ℕ) (f : StableCore) :
    (((criticalStableLinearOperator ^ m) f : StableCore) : Core) =
      (criticalOperator ^ m) (f : Core) := by
  induction m with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ m ih =>
    rw [pow_succ' criticalStableLinearOperator, pow_succ' criticalOperator,
      mul_apply_eq_comp, mul_apply_eq_comp]
    change criticalOperator (((criticalStableLinearOperator ^ m) f : StableCore) : Core) = _
    rw [ih]

/-- The stable power constant is at least one. -/
theorem stablePowerConstant_ge_one : 1 ≤ stablePowerConstant := by
  unfold stablePowerConstant
  linarith [Real.pi_pos]

/-- The critical stable restriction satisfies the geometric operator norm bound. -/
theorem criticalStableLinearOperator_pow_bound (m : ℕ) :
    ‖criticalStableLinearOperator ^ m‖ ≤ stablePowerConstant * (3 / 7 : ℝ) ^ m := by
  cases m with
  | zero =>
    simp only [pow_zero, mul_one]
    exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := StableCore)).trans
      stablePowerConstant_ge_one
  | succ m =>
    have hC : 0 ≤ stablePowerConstant := zero_le_one.trans stablePowerConstant_ge_one
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (by positivity))
    intro f
    change ‖(((criticalStableLinearOperator ^ (m + 1)) f : StableCore) : Core)‖ ≤ _
    rw [criticalStableLinearOperator_pow_apply]
    calc
      _ ≤ 15 * Real.pi / 8 * (3 / 7 : ℝ) ^ ((m + 1) - 1) * ‖f‖ :=
        critical_stable_power f (m + 1) (by omega)
      _ ≤ stablePowerConstant * (3 / 7 : ℝ) ^ (m + 1) * ‖f‖ := by
        simp only [Nat.add_sub_cancel, pow_succ]
        have h : 15 * Real.pi / 8 ≤ stablePowerConstant * (3 / 7 : ℝ) := by
          unfold stablePowerConstant
          linarith
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 7) m))
          (norm_nonneg f)
        nlinarith only [hh]

/-- Perturbing the five finite vectors controls the coordinate map pointwise. -/
theorem modeCoordinate_difference_le
    (S₀ S : ((Fin 5 → ℝ) × StableCore) ≃L[ℝ] Core)
    (v : Fin 5 → Core) (δ : ℝ) (_hδ : 0 ≤ δ)
    (hS₀ : ∀ c f, S₀ (c, f) = (∑ i : Fin 5, c i • criticalMode i) + (f : Core))
    (hS : ∀ c f, S (c, f) = (∑ i : Fin 5, c i • v i) + (f : Core))
    (hv : ∀ i, ‖v i - criticalMode i‖ ≤ δ) (z : (Fin 5 → ℝ) × StableCore) :
    ‖S₀ z - S z‖ ≤ 5 * δ * ‖z‖ := by
  rcases z with ⟨c, f⟩
  rw [hS₀, hS]
  have he : (∑ i : Fin 5, c i • criticalMode i) + (f : Core) -
      ((∑ i : Fin 5, c i • v i) + (f : Core)) =
        ∑ i : Fin 5, c i • (criticalMode i - v i) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [he]
  calc
    _ ≤ ∑ i : Fin 5, ‖c i • (criticalMode i - v i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 5, ‖(c, f)‖ * δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have hc : ‖c i‖ ≤ ‖(c, f)‖ := by
        rw [Prod.norm_def]
        exact (norm_le_pi_norm c i).trans (le_max_left _ _)
      have hi : ‖criticalMode i - v i‖ ≤ δ := by rw [norm_sub_rev]; exact hv i
      exact mul_le_mul hc hi (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num; ring

/-- A sufficiently close coordinate map has a uniformly bounded inverse. -/
theorem modeCoordinate_inverse_norm_le
    (S₀ S : ((Fin 5 → ℝ) × StableCore) ≃L[ℝ] Core)
    (N δ : ℝ) (hN : 0 ≤ N)
    (hV : ‖S₀.symm.toContinuousLinearMap‖ ≤ N)
    (hsmall : N * (5 * δ) ≤ 1 / 2)
    (hclose : ∀ z, ‖S₀ z - S z‖ ≤ 5 * δ * ‖z‖) :
    ‖S.symm.toContinuousLinearMap‖ ≤ 2 * N := by
  have hz (z : (Fin 5 → ℝ) × StableCore) : ‖z‖ ≤ 2 * N * ‖S z‖ := by
    have h₁ : ‖z‖ ≤ N * ‖S₀ z‖ := calc
      _ = ‖S₀.symm (S₀ z)‖ := by rw [S₀.symm_apply_apply]
      _ ≤ ‖S₀.symm.toContinuousLinearMap‖ * ‖S₀ z‖ :=
        S₀.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right hV (norm_nonneg _)
    have h₂ : ‖S₀ z‖ ≤ ‖S z‖ + 5 * δ * ‖z‖ := calc
      _ = ‖S z + (S₀ z - S z)‖ := by congr 1; abel
      _ ≤ ‖S z‖ + ‖S₀ z - S z‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl (hclose z)
    have h₃ : ‖z‖ ≤ N * ‖S z‖ + (1 / 2 : ℝ) * ‖z‖ := calc
      _ ≤ N * (‖S z‖ + 5 * δ * ‖z‖) :=
        h₁.trans (mul_le_mul_of_nonneg_left h₂ hN)
      _ = N * ‖S z‖ + (N * (5 * δ)) * ‖z‖ := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall (norm_nonneg z))
    linarith only [h₃]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hh := hz (S.symm x)
  rw [S.apply_symm_apply] at hh
  exact hh

/-- Synthesis fixes stable vectors and maps each unit coordinate to its mode. -/
theorem modeCoordinate_stable_and_single
    (S : ((Fin 5 → ℝ) × StableCore) ≃L[ℝ] Core) (v : Fin 5 → Core)
    (hS : ∀ c f, S (c, f) = (∑ i : Fin 5, c i • v i) + (f : Core)) :
    (∀ f : StableCore, S (0, f) = (f : Core)) ∧
      ∀ i : Fin 5, S (Pi.single i 1, 0) = v i := by
  constructor
  · intro f
    rw [hS]
    simp
  · intro i
    rw [hS]
    simp only [Submodule.coe_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

/-- The two blocks obtained by applying the inverse coordinates to a stable input. -/
theorem modeCoordinate_triangular
    (S : ((Fin 5 → ℝ) × StableCore) ≃L[ℝ] Core) (v : Fin 5 → Core)
    (hS : ∀ c f, S (c, f) = (∑ i : Fin 5, c i • v i) + (f : Core))
    (p κ : ℝ) (A : Core →L[ℝ] Core)
    (hv : ∀ i, A (v i) = coreEigenvalue p κ i • v i) :
    ∃ C : StableCore →L[ℝ] (Fin 5 → ℝ), ∃ B : StableCore →L[ℝ] StableCore,
      (∀ c f, A (S (c, f)) = S (fiveDiagonal p κ c + C f, B f)) ∧
      ∀ f : StableCore, B f = (S.symm (A (f : Core))).2 := by
  let T := S.symm.toContinuousLinearMap.comp (A.comp coreLowProjection.ker.subtypeL)
  let C := (ContinuousLinearMap.fst ℝ (Fin 5 → ℝ) StableCore).comp T
  let B := (ContinuousLinearMap.snd ℝ (Fin 5 → ℝ) StableCore).comp T
  have hstable := (modeCoordinate_stable_and_single S v hS).1
  have h₁ (c : Fin 5 → ℝ) : A (S (c, 0)) = S (fiveDiagonal p κ c, 0) := by
    rw [hS c 0, hS (fiveDiagonal p κ c) 0]
    simp only [Submodule.coe_zero, add_zero, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv i, smul_smul]
    change (c i * coreEigenvalue p κ i) • v i =
      (coreEigenvalue p κ i * c i) • v i
    rw [mul_comm (c i)]
  have h₂ (f : StableCore) : A (S (0, f)) = S (C f, B f) := by
    rw [hstable f]
    change A (f : Core) = S (S.symm (A (f : Core)))
    rw [S.apply_symm_apply]
  refine ⟨C, B, ?_, fun _ => rfl⟩
  intro c f
  have he : (c, f) = ((c, 0) : (Fin 5 → ℝ) × StableCore) + (0, f) := by simp
  calc
    A (S (c, f)) = A (S ((c, 0) + (0, f))) := congrArg (fun z => A (S z)) he
    _ = A (S (c, 0)) + A (S (0, f)) := by simp only [map_add]
    _ = S (fiveDiagonal p κ c, 0) + S (C f, B f) := by rw [h₁, h₂]
    _ = _ := by
      rw [← map_add]
      congr 1
      simp

/-- The stable block error is bounded by the ambient error times the inverse coordinate norm. -/
theorem modeCoordinate_stable_error_le
    (S : ((Fin 5 → ℝ) × StableCore) ≃L[ℝ] Core)
    (hS : ∀ f : StableCore, S (0, f) = (f : Core))
    (A : Core →L[ℝ] Core) (B : StableCore →L[ℝ] StableCore)
    (hB : ∀ f : StableCore, B f = (S.symm (A (f : Core))).2) :
    ‖B - criticalStableLinearOperator‖ ≤
      ‖S.symm.toContinuousLinearMap‖ * ‖A - criticalOperator‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have he : S.symm (criticalOperator (f : Core)) = (0, criticalStableLinearOperator f) := by
    apply S.injective
    rw [S.apply_symm_apply, hS]; rfl
  have hd : (B - criticalStableLinearOperator) f =
      (S.symm ((A - criticalOperator) (f : Core))).2 := by
    change B f - criticalStableLinearOperator f =
      (S.symm (A (f : Core) - criticalOperator (f : Core))).2
    rw [hB, map_sub, he]; rfl
  rw [hd]
  calc
    _ ≤ ‖S.symm ((A - criticalOperator) (f : Core))‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    _ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖(A - criticalOperator) (f : Core)‖ :=
      S.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖S.symm.toContinuousLinearMap‖ * (‖A - criticalOperator‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left ((A - criticalOperator).le_opNorm (f : Core))
        S.symm.toContinuousLinearMap.opNorm_nonneg
    _ = _ := by ring

/-- A uniform neighborhood of the critical operator admits the exact stable splitting. -/
theorem nearby_invariant_splitting :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p κ : ℝ) (A : Core →L[ℝ] Core)
      (v : Fin 5 → Core),
      4 < p → p < 5 → 1 < κ → κ < 4 / 3 →
      |p - 5| < δ → |κ - 1| < δ → ‖A - criticalOperator‖ < δ →
      (∀ i, ‖v i - criticalMode i‖ < δ) →
      (∀ i, A (v i) = coreEigenvalue p κ i • v i) →
        ∃ S : ((Fin 5 → ℝ) × StableCore) ≃L[ℝ] Core,
          ∃ B : StableCore →L[ℝ] StableCore,
            (∀ c f, A (S (c, f)) = S (fiveDiagonal p κ c, B f)) ∧
              (∀ i, S (Pi.single i 1, 0) = v i) ∧
                ∀ m : ℕ, ‖B ^ m‖ ≤ stablePowerConstant * (2 / 3 : ℝ) ^ m := by
  obtain ⟨S₀, hS₀⟩ := critical_direct_sum
  obtain ⟨d, hd, hnear⟩ := nearby_mode_coordinates
  let N : ℝ := ‖S₀.symm.toContinuousLinearMap‖ + 1
  have hN : 0 < N := by unfold N; positivity
  have hV : ‖S₀.symm.toContinuousLinearMap‖ ≤ N := by
    unfold N
    exact le_add_of_nonneg_right zero_le_one
  have hC := stablePowerConstant_ge_one
  have hC0 : 0 < stablePowerConstant := zero_lt_one.trans_le hC
  let δ : ℝ := min d (min (1 / (10 * N)) (1 / (20 * N * stablePowerConstant)))
  have hδ : 0 < δ := lt_min hd (lt_min (by positivity) (by positivity))
  have hδd : δ ≤ d := min_le_left _ _
  have hδN : δ ≤ 1 / (10 * N) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδC : δ ≤ 1 / (20 * N * stablePowerConstant) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : N * (5 * δ) ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 10 * N)).mp hδN
    nlinarith only [hh]
  refine ⟨δ, hδ, ?_⟩
  intro p κ A v hp hp5 hκ hκ4 hpδ hκδ hA hv heigen
  obtain ⟨S, hS⟩ := hnear v (fun i => (hv i).trans_le hδd)
  have hclose := modeCoordinate_difference_le S₀ S v δ hδ.le hS₀ hS
    (fun i => (hv i).le)
  have hSinv := modeCoordinate_inverse_norm_le S₀ S N δ hN.le hV hsmall hclose
  obtain ⟨C, B, htri, hB⟩ := modeCoordinate_triangular S v hS p κ A heigen
  have hstable := modeCoordinate_stable_and_single S v hS
  have hdiff := modeCoordinate_stable_error_le S hstable.1 A B hB
  have hpert : ‖B - criticalStableLinearOperator‖ * stablePowerConstant ≤
      (2 / 3 : ℝ) - 3 / 7 := by
    have hb : ‖B - criticalStableLinearOperator‖ ≤ 2 * N * δ :=
      hdiff.trans (mul_le_mul hSinv hA.le
        (A - criticalOperator).opNorm_nonneg (mul_nonneg (by norm_num) hN.le))
    have hc := (le_div_iff₀ (by positivity : 0 < 20 * N * stablePowerConstant)).mp hδC
    calc
      _ ≤ (2 * N * δ) * stablePowerConstant :=
        mul_le_mul_of_nonneg_right hb hC0.le
      _ ≤ (1 / 10 : ℝ) := by nlinarith only [hc]
      _ ≤ _ := by norm_num
  have hpow : ∀ m : ℕ, ‖B ^ m‖ ≤ stablePowerConstant * (2 / 3 : ℝ) ^ m :=
    operator_power_perturbation criticalStableLinearOperator B stablePowerConstant
      (3 / 7) (2 / 3) hC (by norm_num) (by norm_num) (by norm_num)
      criticalStableLinearOperator_pow_bound hpert
  let D := fiveDiagonal p κ
  let I := fiveDiagonalInverse p κ
  have hp0 : p ≠ 0 := by linarith only [hp]
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hinv := fiveDiagonal_inverse p κ hp0 hκ0.ne'
  have hInorm : ‖I‖ ≤ κ := (fiveDiagonalInverse_norm p κ hp hκ).le
  let G := invariantGraph I C B
  have hG : D.comp G - G.comp B = -C :=
    invariantGraph_equation D I C B stablePowerConstant κ (2 / 3)
      hinv.1 hinv.2 hC0.le hκ0 (by norm_num) (by linarith only [hκ4]) hInorm hpow
  obtain ⟨T, hT, _⟩ := graph_shear_exists G
  refine ⟨T.trans S, B, ?_, ?_, hpow⟩
  · intro c f
    change A (S (T (c, f))) = S (T (D c, B f))
    rw [hT c f, hT (D c) (B f), htri]
    change S (D (c + G f) + C f, B f) = S (D c + G (B f), B f)
    rw [graph_shear_identity D C B G hG]
  · intro i
    change S (T (Pi.single i 1, 0)) = v i
    rw [hT, map_zero, add_zero]
    exact hstable.2 i

/-- The rank-one amplitude projection in profile-relative coordinates. -/
def amplitudeProjection (ell : Core →L[ℝ] ℝ) : Core →L[ℝ] Core :=
  ell.smulRight (1 : Core)

/-- The precise bounded complementary-power input for the cascade. -/
structure IsCoreSplitting (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
    (ell : Core →L[ℝ] ℝ) (K : ℝ) : Prop where
  /-- The complementary-power bound is at least one. -/
  bound_one : 1 ≤ K
  /-- The amplitude functional is normalized on the relative profile. -/
  amplitude_one : ell (1 : Core) = 1
  /-- The amplitude functional is a left eigenvector with eigenvalue p. -/
  amplitude_eigen : ∀ q : Core, ell (relativeCoreOperator p P hP q) = p * ell q
  /-- Every complementary iterate is bounded by the same constant. -/
  powers : ∀ m : ℕ,
    ‖((relativeCoreOperator p P hP) ^ m).comp
      (ContinuousLinearMap.id ℝ Core - amplitudeProjection ell)‖ ≤ K

/-- On the complement of the amplitude coordinate all diagonal powers are nonexpansive. -/
theorem coreSplitting_diagonal_complement (p κ : ℝ) (hκ : 1 < κ)
    (c : Fin 5 → ℝ) (hc : c 0 = 0) (m : ℕ) :
    ‖(fiveDiagonal p κ ^ m) c‖ ≤ ‖c‖ := by
  have he (i : Fin 5) :
      ((fiveDiagonal p κ ^ m) c) i = coreEigenvalue p κ i ^ m * c i := by
    induction m with
    | zero => simp only [pow_zero, one_apply_eq_self, one_mul]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change coreEigenvalue p κ i * ((fiveDiagonal p κ ^ n) c) i =
        coreEigenvalue p κ i ^ (n + 1) * c i
      rw [ih, pow_succ']
      ring
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr
  intro i
  rw [he]
  by_cases hi : i = 0
  · subst i
    rw [hc, mul_zero, norm_zero]
    exact norm_nonneg c
  · have hEig : 0 ≤ coreEigenvalue p κ i ∧ coreEigenvalue p κ i ≤ 1 := by
      unfold coreEigenvalue
      rw [if_neg hi]
      by_cases h1 : i = 1
      · simp [h1]
      · rw [if_neg h1]
        have hp : 0 < κ := zero_lt_one.trans hκ
        refine ⟨(inv_pos.mpr hp).le, ?_⟩
        rw [← one_div]
        apply (div_le_iff₀ hp).mpr
        simpa only [one_mul] using hκ.le
    rw [norm_mul, norm_pow, Real.norm_eq_abs (coreEigenvalue p κ i),
      abs_of_nonneg hEig.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hEig.1 hEig.2)).trans
      (norm_le_pi_norm c i)

/-- A block diagonalization supplies the amplitude functional and bounded complementary powers. -/
theorem coreSplitting_of_blocks (p : ℝ) (P : ProfileData) (hP : IsFastProfile p P)
    (hκ : 1 < P.ratio)
    (S : ((Fin 5 → ℝ) × StableCore) ≃L[ℝ] Core)
    (B : StableCore →L[ℝ] StableCore)
    (hS : ∀ c f, fixedCoreOperator p P hP (S (c, f)) =
      S (fiveDiagonal p P.ratio c, B f))
    (h0 : S (Pi.single 0 1, 0) = P.core)
    (hB : ∀ m : ℕ, ‖B ^ m‖ ≤ stablePowerConstant * (2 / 3 : ℝ) ^ m) :
    ∃ ell : Core →L[ℝ] ℝ, ∃ K : ℝ, IsCoreSplitting p P hP ell K := by
  let X := (Fin 5 → ℝ) × StableCore
  let A := relativeCoreOperator p P hP
  let M := ContinuousLinearMap.mul ℝ Core P.core
  let R := ContinuousLinearMap.mul ℝ Core (reciprocalCore p P hP)
  let U : X →L[ℝ] Core := R.comp S.toContinuousLinearMap
  let V : Core →L[ℝ] X := S.symm.toContinuousLinearMap.comp M
  let D := fiveDiagonal p P.ratio
  have hMR (q : Core) : M (R q) = q :=
    congrArg (fun L : Core →L[ℝ] Core => L q) (profileMultipliers_inverse p P hP).1
  have hRM (q : Core) : R (M q) = q :=
    congrArg (fun L : Core →L[ℝ] Core => L q) (profileMultipliers_inverse p P hP).2
  have hUV (q : Core) : U (V q) = q := by
    change R (S (S.symm (M q))) = q
    rw [S.apply_symm_apply, hRM]
  have hVU (z : X) : V (U z) = z := by
    change S.symm (M (R (S z))) = z
    rw [hMR, S.symm_apply_apply]
  have hstep (z : X) : A (U z) = U (D z.1, B z.2) := by
    rcases z with ⟨c, f⟩
    change A (R (S (c, f))) = R (S (fiveDiagonal p P.ratio c, B f))
    rw [← hS c f]
    change A (R (S (c, f))) = R (M (A (R (S (c, f)))))
    rw [hRM]
  have hVstep (q : Core) : V (A q) = (D (V q).1, B (V q).2) := by
    have hh := congrArg V (hstep (V q))
    rw [hUV, hVU] at hh
    exact hh
  let ell : Core →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 5)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 5 → ℝ) StableCore).comp V)
  have hUone : U ((Pi.single (0 : Fin 5) (1 : ℝ)), 0) = (1 : Core) := by
    change R (S (Pi.single 0 1, 0)) = 1
    rw [h0]
    apply BoundedContinuousFunction.ext
    intro x
    change (P.core x)⁻¹ * P.core x = 1
    exact inv_mul_cancel₀ (profileCore_pos p P hP x).ne'
  have hone : ell (1 : Core) = 1 := by
    change (V (1 : Core)).1 0 = 1
    rw [← hUone, hVU]
    simp
  have heigen (q : Core) : ell (A q) = p * ell q := by
    change (V (A q)).1 0 = p * (V q).1 0
    rw [hVstep]
    rfl
  let H : Core →L[ℝ] Core := ContinuousLinearMap.id ℝ Core - amplitudeProjection ell
  have hzero (q : Core) : (V (H q)).1 0 = 0 := by
    change ell (q - ell q • (1 : Core)) = 0
    rw [map_sub, map_smul, hone, smul_eq_mul, mul_one, sub_self]
  have hiter (m : ℕ) (q : Core) :
      V ((A ^ m) q) = ((D ^ m) (V q).1, (B ^ m) (V q).2) := by
    induction m with
    | zero =>
      simp only [pow_zero, one_apply_eq_self]
      rfl
    | succ n ih =>
      simp only [pow_succ', mul_apply_eq_comp, hVstep, ih]
  have hC : 1 ≤ stablePowerConstant := by
    unfold stablePowerConstant
    have := Real.pi_pos
    linarith
  have hC0 : 0 ≤ stablePowerConstant := zero_le_one.trans hC
  have hstable (m : ℕ) (f : StableCore) :
      ‖(B ^ m) f‖ ≤ stablePowerConstant * ‖f‖ := by
    have hp : (2 / 3 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hnorm : ‖B ^ m‖ ≤ stablePowerConstant :=
      (hB m).trans (mul_le_of_le_one_right hC0 hp)
    exact ((B ^ m).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg f))
  have hblock (m : ℕ) (q : Core) :
      ‖V ((A ^ m) (H q))‖ ≤ stablePowerConstant * ‖V (H q)‖ := by
    rw [hiter, Prod.norm_def]
    apply max_le
    · have hc := coreSplitting_diagonal_complement p P.ratio hκ
        (V (H q)).1 (hzero q) m
      calc
        _ ≤ ‖(V (H q)).1‖ := hc
        _ ≤ ‖V (H q)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        _ ≤ stablePowerConstant * ‖V (H q)‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (norm_nonneg _)
    · calc
        _ ≤ stablePowerConstant * ‖(V (H q)).2‖ := hstable m _
        _ ≤ stablePowerConstant * ‖V (H q)‖ := by
          apply mul_le_mul_of_nonneg_left _ hC0
          rw [Prod.norm_def]
          exact le_max_right _ _
  let K : ℝ := 1 + ‖U‖ * stablePowerConstant * ‖V‖ * ‖H‖
  have hK : 1 ≤ K := by
    dsimp [K]
    have h := mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg U) hC0)
      (norm_nonneg V)) (norm_nonneg H)
    linarith
  refine ⟨ell, K, ⟨hK, hone, heigen, ?_⟩⟩
  intro m
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hK)
  intro q
  change ‖(A ^ m) (H q)‖ ≤ K * ‖q‖
  have hv : ‖V (H q)‖ ≤ ‖V‖ * (‖H‖ * ‖q‖) :=
    (V.le_opNorm (H q)).trans (mul_le_mul_of_nonneg_left (H.le_opNorm q) (norm_nonneg V))
  calc
    ‖(A ^ m) (H q)‖ = ‖U (V ((A ^ m) (H q)))‖ := by rw [hUV]
    _ ≤ ‖U‖ * ‖V ((A ^ m) (H q))‖ := U.le_opNorm _
    _ ≤ ‖U‖ * (stablePowerConstant * ‖V (H q)‖) :=
      mul_le_mul_of_nonneg_left (hblock m q) (norm_nonneg U)
    _ ≤ ‖U‖ * (stablePowerConstant * (‖V‖ * (‖H‖ * ‖q‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hC0) (norm_nonneg U)
    _ = (‖U‖ * stablePowerConstant * ‖V‖ * ‖H‖) * ‖q‖ := by ring
    _ ≤ K * ‖q‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg q)
      dsimp [K]
      linarith

/-- Profiles on a common subcritical interval admit the exact core splitting. -/
theorem exists_core_splitting (B : ProfileBranch) (hB : IsProfileBranch B) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 / 2 ∧ σ ≤ B.radius ∧
      ∀ p ∈ Set.Ioo (5 - σ) 5,
        ∃ hP : IsFastProfile p (B.profile p),
          1 < (B.profile p).ratio ∧ (B.profile p).ratio < 4 / 3 ∧
            ∃ ell : Core →L[ℝ] ℝ, ∃ K : ℝ,
              IsCoreSplitting p (B.profile p) hP ell K := by
  obtain ⟨δ, hδ, hnear⟩ := nearby_invariant_splitting
  obtain ⟨r, hr, hrB, hratio⟩ := profileBranch_ratio_bounds_left B hB
  obtain ⟨dA, hdA, hA⟩ := fixedCoreOperator_limit B hB δ hδ
  obtain ⟨dv, hdv, hv⟩ := profileMode_limit B hB δ hδ
  have hfive : (5 : ℝ) ∈ fowlerBranchInterval (profileFowlerBranch B) := by
    change 5 - B.radius < 5 ∧ (5 : ℝ) < 5 + B.radius
    constructor <;> linarith [hB.radius_pos]
  have hlog : ContinuousAt B.logRatio 5 := by
    have h := hB.fowler.logRatio_contDiff.continuousOn
    exact (h 5 hfive).continuousAt (isOpen_Ioo.mem_nhds hfive)
  have hexp : ContinuousAt (fun p : ℝ => Real.exp (B.logRatio p)) 5 :=
    Real.continuous_exp.continuousAt.comp hlog
  obtain ⟨de, hde, he⟩ := Metric.continuousAt_iff.mp hexp δ hδ
  let σ : ℝ := min (min (1 / 4) B.radius) (min (min r δ) (min de (min dA dv)))
  have hσ : 0 < σ := by
    unfold σ
    exact lt_min (lt_min (by norm_num) hB.radius_pos)
      (lt_min (lt_min hr hδ) (lt_min hde (lt_min hdA hdv)))
  have hσ₁ : σ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hσB : σ ≤ B.radius := (min_le_left _ _).trans (min_le_right _ _)
  have hσrδ : σ ≤ min r δ := (min_le_right _ _).trans (min_le_left _ _)
  have hσrest : σ ≤ min de (min dA dv) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨σ, hσ, by linarith, hσB, ?_⟩
  intro p hp
  have hpabs : |p - 5| < σ := by rw [abs_of_neg (sub_neg.mpr hp.2)]; linarith [hp.1]
  have hpr : p ∈ Set.Ioo (5 - r) 5 :=
    ⟨by linarith [hp.1, hσrδ.trans (min_le_left r δ)], hp.2⟩
  have hpB : p ∈ profileBranchInterval B := by
    refine ⟨?_, ?_⟩
    · linarith [hp.1]
    · linarith [hp.2, hB.radius_pos]
  have hP := hB.fast p hpB
  have hκ := hratio p hpr
  have hp4 : 4 < p := by linarith [hp.1]
  have hpδ := hpabs.trans_le (hσrδ.trans (min_le_right r δ))
  have hpde := hpabs.trans_le (hσrest.trans (min_le_left de (min dA dv)))
  have hpA := hpabs.trans_le (hσrest.trans ((min_le_right _ _).trans (min_le_left dA dv)))
  have hpv := hpabs.trans_le (hσrest.trans ((min_le_right _ _).trans (min_le_right dA dv)))
  have hκδ : |(B.profile p).ratio - 1| < δ := by
    have hdist : dist p 5 < de := by rw [Real.dist_eq]; exact hpde
    have hh := he hdist
    change dist (Real.exp (B.logRatio p)) (Real.exp (B.logRatio 5)) < δ at hh
    have hc : B.logRatio 5 = 0 := hB.fowler.logRatio_critical
    rw [hc, Real.exp_zero, Real.dist_eq] at hh
    rw [hB.ratio_eq_exp p hpB]
    exact hh
  obtain ⟨S, T, hS, hmode, hpow⟩ :=
    hnear p (B.profile p).ratio (fixedCoreOperator p (B.profile p) hP)
      (profileMode p (B.profile p) hP) hp4 hp.2 hκ.1 hκ.2 hpδ hκδ
      (hA p hpB hpA) (hv p hpB hpv) (profileMode_eigen p (B.profile p) hP)
  refine ⟨hP, hκ.1, hκ.2, ?_⟩
  apply coreSplitting_of_blocks p (B.profile p) hP hκ.1 S T hS _ hpow
  exact hmode 0

/-- A geometrically decaying sequence of powers gives an inverse of one minus the operator. -/
theorem stable_one_sub_bijective (T : StableCore →L[ℝ] StableCore)
    (hT : ∀ m : ℕ, ‖T ^ m‖ ≤ stablePowerConstant * (2 / 3 : ℝ) ^ m) :
    Function.Bijective (1 - T : StableCore →L[ℝ] StableCore) := by
  have hs : Summable (fun m : ℕ => T ^ m) := by
    have hh : Summable (fun m : ℕ => (2 / 3 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (hh.mul_left stablePowerConstant).of_norm_bounded hT
  let U : StableCore →L[ℝ] StableCore := ∑' m : ℕ, T ^ m
  have hleft : T * U = ∑' m : ℕ, T ^ (m + 1) := by
    change T * (∑' m : ℕ, T ^ m) = _
    rw [← hs.tsum_mul_left T]
    apply tsum_congr
    intro m
    rw [pow_succ']
  have hright : U * T = ∑' m : ℕ, T ^ (m + 1) := by
    change (∑' m : ℕ, T ^ m) * T = _
    rw [← hs.tsum_mul_right T]
    apply tsum_congr
    intro m
    rw [pow_succ]
  have hsum : U = 1 + ∑' m : ℕ, T ^ (m + 1) := by
    simpa only [U, pow_zero] using hs.tsum_eq_zero_add
  have hl : (1 - T) * U = 1 := by
    rw [sub_mul, one_mul, hleft, hsum]
    abel
  have hr : U * (1 - T) = 1 := by
    rw [mul_sub, mul_one, hright, hsum]
    abel
  exact ContinuousLinearMap.isUnit_iff_bijective.mp ⟨⟨1 - T, U, hl, hr⟩, rfl⟩

/-- All finite coordinates except dilation have nonzero one-minus-eigenvalue. -/
theorem coreEigenvalue_one_sub_ne_zero (p κ : ℝ) (hp : 4 < p) (hκ : 1 < κ)
    (i : Fin 5) (hi : i ≠ 1) : 1 - coreEigenvalue p κ i ≠ 0 := by
  unfold coreEigenvalue
  by_cases h0 : i = 0
  · rw [if_pos h0]
    intro h
    linarith only [hp, h]
  · rw [if_neg h0, if_neg hi]
    have hκ0 : 0 < κ := zero_lt_one.trans hκ
    have hinv : κ⁻¹ < 1 := by
      rw [← one_div]
      exact (div_lt_iff₀ hκ0).mpr (by simpa only [one_mul] using hκ)
    exact (sub_pos.mpr hinv).ne'

/-- The finite diagonal kernel is the single dilation coordinate. -/
theorem fiveDiagonal_one_sub_kernel (p κ : ℝ) (hp : 4 < p) (hκ : 1 < κ)
    (c : Fin 5 → ℝ) (hc : c - fiveDiagonal p κ c = 0) :
    c = c 1 • Pi.single (1 : Fin 5) (1 : ℝ) := by
  funext i
  by_cases hi : i = 1
  · subst i
    simp
  · have hh := congrFun hc i
    change c i - coreEigenvalue p κ i * c i = 0 at hh
    have hm : (1 - coreEigenvalue p κ i) * c i = 0 := by linear_combination hh
    have hz : c i = 0 :=
      (mul_eq_zero.mp hm).resolve_left (coreEigenvalue_one_sub_ne_zero p κ hp hκ i hi)
    simp [hi, hz]

/-- The finite diagonal range consists of the vectors with zero dilation coordinate. -/
theorem fiveDiagonal_one_sub_range (p κ : ℝ) (hp : 4 < p) (hκ : 1 < κ)
    (c : Fin 5 → ℝ) (hc : c 1 = 0) :
    ∃ d : Fin 5 → ℝ, d - fiveDiagonal p κ d = c := by
  let d : Fin 5 → ℝ := fun i =>
    if i = 1 then 0 else c i / (1 - coreEigenvalue p κ i)
  refine ⟨d, ?_⟩
  funext i
  change d i - coreEigenvalue p κ i * d i = c i
  by_cases hi : i = 1
  · subst i
    change d 1 - (1 : ℝ) * d 1 = c 1
    rw [hc]
    ring
  · dsimp only [d]
    rw [if_neg hi]
    field_simp [coreEigenvalue_one_sub_ne_zero p κ hp hκ i hi]

/-- A block diagonal operator has precisely the dilation kernel and a one-dimensional quotient. -/
theorem modeBlock_kernel_cokernel (p κ : ℝ) (hp : 4 < p) (hκ : 1 < κ)
    (A : Core →L[ℝ] Core) (v : Fin 5 → Core)
    (S : ((Fin 5 → ℝ) × StableCore) ≃L[ℝ] Core)
    (T : StableCore →L[ℝ] StableCore)
    (hS : ∀ c f, A (S (c, f)) = S (fiveDiagonal p κ c, T f))
    (hv : ∀ i, S (Pi.single i 1, 0) = v i)
    (hT : ∀ m : ℕ, ‖T ^ m‖ ≤ stablePowerConstant * (2 / 3 : ℝ) ^ m) :
    LinearMap.ker (1 - A).toLinearMap = Submodule.span ℝ {v 1} ∧
      Module.finrank ℝ (Core ⧸ LinearMap.range (1 - A).toLinearMap) = 1 := by
  have hbij := stable_one_sub_bijective T hT
  have hsub (c : Fin 5 → ℝ) (f : StableCore) :
      (1 - A) (S (c, f)) = S (c - fiveDiagonal p κ c, f - T f) := by
    change S (c, f) - A (S (c, f)) = _
    rw [hS, ← map_sub]; rfl
  constructor
  · apply le_antisymm
    · intro x hx
      obtain ⟨⟨c, f⟩, rfl⟩ := S.surjective x
      change (1 - A) (S (c, f)) = 0 at hx
      rw [hsub, ← S.map_zero] at hx
      have hz := S.injective hx
      have hc : c - fiveDiagonal p κ c = 0 := congrArg Prod.fst hz
      have hf : f - T f = 0 := congrArg Prod.snd hz
      have hf0 : f = 0 := by
        apply hbij.1
        change f - T f = 0 - T 0
        rw [map_zero, sub_zero]
        exact hf
      rw [hf0]
      apply Submodule.mem_span_singleton.mpr
      refine ⟨c 1, ?_⟩
      rw [← hv 1, ← map_smul]
      congr 1
      apply Prod.ext
      · exact (fiveDiagonal_one_sub_kernel p κ hp hκ c hc).symm
      · simp
    · apply Submodule.span_le.mpr
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      change (1 - A) (v 1) = 0
      rw [← hv 1, hsub]
      have he : fiveDiagonal p κ (Pi.single (1 : Fin 5) (1 : ℝ)) =
          Pi.single (1 : Fin 5) (1 : ℝ) := by
        funext i
        change coreEigenvalue p κ i * (Pi.single (1 : Fin 5) (1 : ℝ) : Fin 5 → ℝ) i = _
        by_cases hi : i = 1
        · subst i
          change (1 : ℝ) * (Pi.single (1 : Fin 5) (1 : ℝ) : Fin 5 → ℝ) 1 = _
          rw [one_mul]
        · simp [hi]
      simp [he]
  · let E : Core →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (1 : Fin 5)).comp
        ((ContinuousLinearMap.fst ℝ (Fin 5 → ℝ) StableCore).comp
          S.symm.toContinuousLinearMap)
    have hE : Function.Surjective E.toLinearMap := by
      intro a
      refine ⟨S (Pi.single 1 a, 0), ?_⟩
      change (S.symm (S (Pi.single 1 a, 0))).1 1 = a
      rw [S.symm_apply_apply]
      simp
    have hRange : LinearMap.range (1 - A).toLinearMap = LinearMap.ker E.toLinearMap := by
      apply le_antisymm
      · rintro x ⟨y, hy⟩
        obtain ⟨⟨c, f⟩, rfl⟩ := S.surjective y
        change (1 - A) (S (c, f)) = x at hy
        rw [← hy, hsub]
        change (S.symm (S (c - fiveDiagonal p κ c, f - T f))).1 1 = 0
        rw [S.symm_apply_apply]
        change c 1 - (1 : ℝ) * c 1 = 0
        ring
      · intro x hx
        obtain ⟨⟨c, f⟩, rfl⟩ := S.surjective x
        change (S.symm (S (c, f))).1 1 = 0 at hx
        rw [S.symm_apply_apply] at hx
        obtain ⟨d, hd⟩ := fiveDiagonal_one_sub_range p κ hp hκ c hx
        obtain ⟨g, hg⟩ := hbij.2 f
        change g - T g = f at hg
        refine ⟨S (d, g), ?_⟩
        change (1 - A) (S (d, g)) = S (c, f)
        rw [hsub, hd, hg]
    rw [hRange]
    simpa using (E.toLinearMap.quotKerEquivOfSurjective hE).finrank_eq

/-- Only the dilation mode remains in the kernel, and the range has codimension one. -/
theorem core_kernel_and_cokernel (B : ProfileBranch) (hB : IsProfileBranch B) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 / 2 ∧ σ ≤ B.radius ∧
      ∀ p ∈ Set.Ioo (5 - σ) 5,
        ∃ hP : IsFastProfile p (B.profile p),
          LinearMap.ker (1 - fixedCoreOperator p (B.profile p) hP).toLinearMap =
            Submodule.span ℝ {dilationCore p (B.profile p) hP} ∧
          Module.finrank ℝ
            (Core ⧸ LinearMap.range
              (1 - fixedCoreOperator p (B.profile p) hP).toLinearMap) = 1 := by
  obtain ⟨δ, hδ, hnear⟩ := nearby_invariant_splitting
  obtain ⟨r, hr, hrB, hratio⟩ := profileBranch_ratio_bounds_left B hB
  obtain ⟨dA, hdA, hA⟩ := fixedCoreOperator_limit B hB δ hδ
  obtain ⟨dv, hdv, hv⟩ := profileMode_limit B hB δ hδ
  have hfive : (5 : ℝ) ∈ fowlerBranchInterval (profileFowlerBranch B) := by
    change 5 - B.radius < 5 ∧ (5 : ℝ) < 5 + B.radius
    constructor <;> linarith [hB.radius_pos]
  have hlog : ContinuousAt B.logRatio 5 := by
    have h := hB.fowler.logRatio_contDiff.continuousOn
    exact (h 5 hfive).continuousAt (isOpen_Ioo.mem_nhds hfive)
  have hexp : ContinuousAt (fun p : ℝ => Real.exp (B.logRatio p)) 5 :=
    Real.continuous_exp.continuousAt.comp hlog
  obtain ⟨de, hde, he⟩ := Metric.continuousAt_iff.mp hexp δ hδ
  let σ : ℝ := min (min (1 / 4) B.radius) (min (min r δ) (min de (min dA dv)))
  have hσ : 0 < σ := by
    unfold σ
    exact lt_min (lt_min (by norm_num) hB.radius_pos)
      (lt_min (lt_min hr hδ) (lt_min hde (lt_min hdA hdv)))
  have hσ₁ : σ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hσB : σ ≤ B.radius := (min_le_left _ _).trans (min_le_right _ _)
  have hσrδ : σ ≤ min r δ := (min_le_right _ _).trans (min_le_left _ _)
  have hσrest : σ ≤ min de (min dA dv) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨σ, hσ, by linarith, hσB, ?_⟩
  intro p hp
  have hpabs : |p - 5| < σ := by rw [abs_of_neg (sub_neg.mpr hp.2)]; linarith [hp.1]
  have hpr : p ∈ Set.Ioo (5 - r) 5 :=
    ⟨by linarith [hp.1, hσrδ.trans (min_le_left r δ)], hp.2⟩
  have hpB : p ∈ profileBranchInterval B := by
    refine ⟨?_, ?_⟩
    · linarith [hp.1]
    · linarith [hp.2, hB.radius_pos]
  have hP := hB.fast p hpB
  have hκ := hratio p hpr
  have hp4 : 4 < p := by linarith [hp.1]
  have hpδ := hpabs.trans_le (hσrδ.trans (min_le_right r δ))
  have hpde := hpabs.trans_le (hσrest.trans (min_le_left de (min dA dv)))
  have hpA := hpabs.trans_le (hσrest.trans ((min_le_right _ _).trans (min_le_left dA dv)))
  have hpv := hpabs.trans_le (hσrest.trans ((min_le_right _ _).trans (min_le_right dA dv)))
  have hκδ : |(B.profile p).ratio - 1| < δ := by
    have hdist : dist p 5 < de := by rw [Real.dist_eq]; exact hpde
    have hh := he hdist
    change dist (Real.exp (B.logRatio p)) (Real.exp (B.logRatio 5)) < δ at hh
    have hc : B.logRatio 5 = 0 := hB.fowler.logRatio_critical
    rw [hc, Real.exp_zero, Real.dist_eq] at hh
    rw [hB.ratio_eq_exp p hpB]
    exact hh
  obtain ⟨S, T, hS, hmode, hpow⟩ :=
    hnear p (B.profile p).ratio (fixedCoreOperator p (B.profile p) hP)
      (profileMode p (B.profile p) hP) hp4 hp.2 hκ.1 hκ.2 hpδ hκδ
      (hA p hpB hpA) (hv p hpB hpv) (profileMode_eigen p (B.profile p) hP)
  have h := modeBlock_kernel_cokernel p (B.profile p).ratio hp4 hκ.1
    (fixedCoreOperator p (B.profile p) hP) (profileMode p (B.profile p) hP)
    S T hS hmode hpow
  exact ⟨hP, h.1, h.2⟩

end QED.E109
end

end

section
-- source module QED.E109.TrainSpace

/-!
# Scaled packets and the bilateral correction space

The correction space is the Banach space of bounded continuous functions on the
product of the discrete integers with Euclidean three-space. Physical corrections
are decoded by multiplication by their prescribed positive packet weights.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators BoundedContinuousFunction
open MeasureTheory

namespace QED.E109

/-- The exponent, dilation, and positive profile conditions for the packet train. -/
def TrainAdmissible (p : ℝ) (P : ProfileData) : Prop :=
  ((9 / 2 : ℝ) < p ∧ p < 5) ∧
    (1 < P.ratio ∧ P.ratio < (4 / 3 : ℝ)) ∧ IsFastProfile p P

/-- The exponent in the backward correction weight. -/
def trainTheta : ℝ := 3 / 4

/-- The singularity exponent used in off-cell estimates. -/
def trainSingularity : ℝ := 1 / 3

/-- The cap exponent used to gain a small power of the physical scale. -/
def trainZeta : ℝ := 1 / 4

/-- The geometric weight of the forward correction sequence. -/
def trainEta (p : ℝ) (P : ProfileData) : ℝ :=
  P.ratio ^ (-(alpha p) / 8)

/-- The identities and inequalities between the fixed scaling exponents. -/
theorem train_exponent_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    (1 / 2 : ℝ) < alpha p ∧ alpha p < 2 / 3 ∧
    (1 / 3 : ℝ) < beta p ∧ beta p < 1 / 2 ∧
    1 < tau p ∧ tau p < 2 ∧
    alpha p * p = alpha p + 2 ∧ beta p * (p - 1) = tau p ∧
    trainTheta + trainSingularity - 1 = 1 / 12 ∧
    trainSingularity * p < 5 / 3 ∧ p - trainZeta > 3 := by
  have hp : 1 < p := by linarith [hT.1.1]
  have hd : 0 < p - 1 := by linarith
  have ha : 1 / 2 < alpha p := by
    unfold alpha
    apply (lt_div_iff₀ hd).2
    linarith [hT.1.2]
  have hb : alpha p < 2 / 3 := by
    unfold alpha
    apply (div_lt_iff₀ hd).2
    linarith [hT.1.1]
  obtain ⟨h₁, h₂, h₃⟩ := scaling_identities p hp
  have he : alpha p * p = alpha p + 2 := by linarith
  have he' : beta p * (p - 1) = tau p := by
    calc
      _ = beta p * p - beta p := by ring
      _ = _ := h₃
  refine ⟨ha, hb, ?_, ?_, ?_, ?_, he, he', ?_, ?_, ?_⟩
  · linarith
  · linarith
  · unfold tau; linarith [hT.1.1]
  · unfold tau; linarith [hT.1.2]
  · norm_num [trainTheta, trainSingularity]
  · unfold trainSingularity; linarith [hT.1.2]
  · unfold trainZeta; linarith [hT.1.1]

/-- The forward weight dominates the three geometric decay thresholds. -/
theorem train_eta_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    max (1 / p) (max (P.ratio ^ (-tau p)) (P.ratio ^ (-alpha p / 4))) <
      trainEta p P ∧ trainEta p P < 1 := by
  obtain ⟨ha, ha', hb, hb', ht, ht', _⟩ := train_exponent_bounds p P hT
  have hκ := hT.2.1.1
  have hκ' := hT.2.1.2
  have hp : 0 < p := by linarith [hT.1.1]
  have hκp : 0 < P.ratio := by linarith
  have h₁ : P.ratio ^ (-1 : ℝ) < trainEta p P := by
    unfold trainEta
    exact Real.rpow_lt_rpow_of_exponent_lt hκ (by linarith)
  have h₂ : 1 / p < P.ratio ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_lt_one_div_of_lt hκp (by linarith [hT.1.1])
  refine ⟨max_lt (h₂.trans h₁) (max_lt ?_ ?_), ?_⟩
  · unfold trainEta
    exact Real.rpow_lt_rpow_of_exponent_lt hκ (by linarith)
  · unfold trainEta
    exact Real.rpow_lt_rpow_of_exponent_lt hκ (by linarith)
  · unfold trainEta
    rw [← Real.rpow_zero P.ratio]
    exact Real.rpow_lt_rpow_of_exponent_lt hκ (by linarith)

/-- Superexponential damping absorbs geometric and polynomial factors. -/
theorem summable_superexponential (p c b q : ℝ)
    (hp : 1 < p) (hc : 0 < c) (hb : 0 < b) (hq : 0 ≤ q) :
    Summable (fun m : ℕ =>
      Real.exp (-c * p ^ m) * b ^ m * (1 + (m : ℝ)) ^ q) := by
  let F : ℕ → ℝ := fun m => Real.exp (-c * p ^ m) * b ^ m * (1 + (m : ℝ)) ^ q
  change Summable F
  have hp₀ : 0 < p := by linarith
  let D : ℝ := b * (2 : ℝ) ^ q
  have hD : 0 < D := by dsimp [D]; positivity
  have hcp : 0 < c * (p - 1) := mul_pos hc (sub_pos.mpr hp)
  have hlim := tendsto_pow_atTop_atTop_of_one_lt hp
  have hlarge : ∀ᶠ m : ℕ in Filter.atTop,
      (Real.log (2 * D)) / (c * (p - 1)) ≤ p ^ m :=
    (Filter.tendsto_atTop.1 hlim) _
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hlarge] with m hm
  have hlog : Real.log (2 * D) ≤ c * (p - 1) * p ^ m := by
    have h := (div_le_iff₀ hcp).1 hm
    linarith [mul_comm (p ^ m) (c * (p - 1))]
  have hsmall : Real.exp (-(c * (p - 1) * p ^ m)) ≤ (2 * D)⁻¹ := by
    calc
      _ ≤ Real.exp (-Real.log (2 * D)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hpoly : (1 + ((m + 1 : ℕ) : ℝ)) ^ q ≤
      (2 : ℝ) ^ q * (1 + (m : ℝ)) ^ q := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hq
    push_cast
    linarith
  have hpos (n : ℕ) : 0 ≤ F n := by dsimp [F]; positivity
  rw [Real.norm_eq_abs (F (m + 1)), abs_of_nonneg (hpos (m + 1)),
    Real.norm_eq_abs (F m), abs_of_nonneg (hpos m)]
  dsimp [F]
  have hexponent :
      -c * (p ^ m * p) = -c * p ^ m + -(c * (p - 1) * p ^ m) := by ring
  rw [pow_succ p m, pow_succ b m, hexponent, Real.exp_add]
  calc
    _ ≤ (Real.exp (-c * p ^ m) * (2 * D)⁻¹) * (b ^ m * b) *
        ((2 : ℝ) ^ q * (1 + (m : ℝ)) ^ q) := by
      gcongr
    _ = _ := by
      dsimp [D]
      field_simp [hb.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) q).ne']

/-- A decaying geometric sequence has every nonnegative polynomial moment. -/
theorem summable_geometric_moment (r q : ℝ)
    (hr : 0 < r ∧ r < 1) (_hq : 0 ≤ q) :
    Summable (fun m : ℕ => r ^ m * (1 + (m : ℝ)) ^ q) := by
  obtain ⟨k : ℕ, hk⟩ := exists_nat_ge q
  have hr₀ : 0 < r := hr.1
  have hr' : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr₀]
    exact hr.2
  have hs : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ k * r ^ (m + 1))) :=
    (summable_pow_mul_geometric_of_norm_lt_one k hr').comp_injective
      (fun a b h => Nat.succ.inj h)
  have hmajor : Summable (fun m : ℕ => r⁻¹ *
      (((m + 1 : ℕ) : ℝ) ^ k * r ^ (m + 1))) := hs.mul_left _
  apply hmajor.of_norm_bounded
  intro m
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (pow_nonneg hr₀.le m) (Real.rpow_nonneg (by positivity) q)),
    pow_succ r m]
  have he : r⁻¹ * (((m + 1 : ℕ) : ℝ) ^ k * (r ^ m * r)) =
      r ^ m * (1 + (m : ℝ)) ^ k := by
    push_cast
    field_simp [hr.1.ne']; ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr₀.le m)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) hk

/-- The superexponentially damped amplitude at an integer packet index. -/
def trainAmplitude (p : ℝ) (j : ℤ) : ℝ :=
  Real.exp (-(p ^ (-j)))

/-- The physical dilation of a packet. -/
def trainScale (P : ProfileData) (ε : ℝ) (j : ℤ) : ℝ :=
  ε * P.ratio ^ (-j)

/-- The center of a packet. -/
def trainCenter (j : ℤ) : E3 := (j : ℝ) • shift

/-- The positive weight of an integer correction component. -/
def trainWeight (p : ℝ) (P : ProfileData) (j : ℤ) : ℝ :=
  if 0 ≤ j then trainEta p P ^ j else trainAmplitude p j ^ trainTheta

/-- Normalized coordinates about a packet center. -/
def trainNormalize (P : ProfileData) (ε : ℝ) (j : ℤ) (x : E3) : E3 :=
  (trainScale P ε j)⁻¹ • (x - trainCenter j)

/-- Physical coordinates associated with a normalized packet coordinate. -/
def trainDenormalize (P : ProfileData) (ε : ℝ) (j : ℤ) (z : E3) : E3 :=
  trainCenter j + trainScale P ε j • z

/-- The undamped scaled profile at an integer packet index. -/
def trainCore (p : ℝ) (P : ProfileData) (ε : ℝ) (j : ℤ) (x : E3) : ℝ :=
  trainScale P ε j ^ (-alpha p) * profileValue P (trainNormalize P ε j x)

/-- The damped packet at an integer index. -/
def trainPacket (p : ℝ) (P : ProfileData) (ε : ℝ) (j : ℤ) (x : E3) : ℝ :=
  trainAmplitude p j * trainCore p P ε j x

/-- Admissibility implies positivity of the exponent and of the profile ratio. -/
theorem train_base_pos (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P) :
    0 < p ∧ 0 < P.ratio :=
  ⟨by linarith [hT.1.1], by linarith [hT.2.1.1]⟩

/-- The positive amplitude never exceeds one. -/
theorem train_amplitude_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) :
    0 < trainAmplitude p j ∧ trainAmplitude p j ≤ 1 := by
  have hp := (train_base_pos p P hT).1
  unfold trainAmplitude
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zpow_nonneg hp.le _))⟩

/-- The forward geometric weight is positive. -/
theorem train_eta_pos (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P) :
    0 < trainEta p P := by
  unfold trainEta
  exact Real.rpow_pos_of_pos (train_base_pos p P hT).2 _

/-- At a nonnegative integer index the amplitude is bounded below by its value at zero. -/
theorem train_amplitude_ge_zero_index (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) (hj : 0 ≤ j) :
    trainAmplitude p 0 ≤ trainAmplitude p j := by
  have hp : 1 ≤ p := by linarith [hT.1.1]
  have hz : p ^ (-j) ≤ 1 := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp (by exact_mod_cast (neg_nonpos.mpr hj))
  unfold trainAmplitude
  simp only [neg_zero, zpow_zero]
  exact Real.exp_le_exp.mpr (by linarith)

/-- For nonnegative indices the prescribed correction weight is an ordinary natural power. -/
theorem train_weight_nat (p : ℝ) (P : ProfileData) (n : ℕ) :
    trainWeight p P (n : ℤ) = trainEta p P ^ n := by
  simp [trainWeight]

/-- The exact recurrences for packet amplitudes and physical dilations. -/
theorem train_coefficient_recurrences (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (j : ℤ) :
    trainAmplitude p (j - 1) = trainAmplitude p j ^ p ∧
    trainScale P ε (j - 1) = P.ratio * trainScale P ε j := by
  have hp := (train_base_pos p P hT).1
  have hκ := (train_base_pos p P hT).2
  have hj : -(j - 1) = -j + 1 := by omega
  constructor
  · unfold trainAmplitude
    rw [hj, zpow_add₀ hp.ne', zpow_one, ← Real.exp_mul]
    congr 1
    ring
  · unfold trainScale
    rw [hj, zpow_add₀ hκ.ne', zpow_one]
    ring

/-- Packet amplitudes, correction weights, and physical scales are positive. -/
theorem train_coefficients_positive (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) :
    0 < trainAmplitude p j ∧ 0 < trainWeight p P j ∧ 0 < trainScale P ε j := by
  have hp := (train_base_pos p P hT).1
  have hκ := (train_base_pos p P hT).2
  refine ⟨(train_amplitude_bounds p P hT j).1, ?_, ?_⟩
  · unfold trainWeight
    split
    · exact zpow_pos (train_eta_pos p P hT) _
    · exact Real.rpow_pos_of_pos (train_amplitude_bounds p P hT j).1 _
  · unfold trainScale
    exact mul_pos hε (zpow_pos hκ _)

/-- The normalizing affine map and the denormalizing affine map are inverse maps. -/
theorem train_normalize_denormalize (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) (z : E3) :
    trainNormalize P ε j (trainDenormalize P ε j z) = z := by
  have hs := (train_coefficients_positive p P hT ε hε j).2.2.ne'
  unfold trainNormalize trainDenormalize
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- The denormalizing map also cancels normalization in physical coordinates. -/
theorem train_denormalize_normalize (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3) :
    trainDenormalize P ε j (trainNormalize P ε j x) = x := by
  have hs := (train_coefficients_positive p P hT ε hε j).2.2.ne'
  unfold trainDenormalize trainNormalize
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  abel

/-- A physical undamped core is strictly positive at every point. -/
theorem train_core_pos (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3) :
    0 < trainCore p P ε j x := by
  unfold trainCore
  exact mul_pos
    (Real.rpow_pos_of_pos (train_coefficients_positive p P hT ε hε j).2.2 _)
    (hT.2.2.positive _)

/-- A physical core is continuous at each fixed index. -/
theorem train_core_continuous (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (j : ℤ) : Continuous (trainCore p P ε j) := by
  unfold trainCore
  apply continuous_const.mul
  apply hT.2.2.contDiff.continuous.comp
  unfold trainNormalize
  fun_prop

/-- Positive dilations give the inverse scaling law of the Newtonian kernel. -/
theorem train_kernel_smul (a : ℝ) (ha : 0 < a) (v : E3) :
    kernel (a • v) = a⁻¹ * kernel v := by
  unfold kernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  by_cases hv : ‖v‖ = 0
  · simp [hv]
  · field_simp [ha.ne', hv, Real.pi_ne_zero]

/-- Newtonian integration under an affine dilation in dimension three. -/
theorem train_newton_affine (f : E3 → ℝ) (hf : Continuous f) (hi : Integrable f)
    (a : ℝ) (ha : 0 < a) (c x : E3) :
    newton (fun y => f (a⁻¹ • (y - c))) x =
      a ^ 2 * newton f (a⁻¹ • (x - c)) := by
  let z := a⁻¹ • (x - c)
  let g : E3 → ℝ := fun v => kernel (z - v) * f v
  have hg : Integrable g := (newton_integrable hf hi z).1
  have hga : Integrable (fun y : E3 => g (a⁻¹ • y)) :=
    hg.comp_smul (inv_ne_zero ha.ne')
  have hgt : Integrable (fun y : E3 => g (a⁻¹ • (y - c))) := by
    simpa only [sub_eq_add_neg] using hga.comp_add_right (-c)
  have hchange : (∫ y : E3, g (a⁻¹ • (y - c))) = a ^ 3 * (∫ v, g v) := by
    simp only [sub_eq_add_neg]
    rw [integral_add_right_eq_self (fun y : E3 => g (a⁻¹ • y)) (-c)]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume g ha.le]
    have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    rw [hdim, smul_eq_mul]
  have he (y : E3) : x - y = a • (z - a⁻¹ • (y - c)) := by
    dsimp [z]
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    abel
  unfold newton
  calc
    _ = ∫ y : E3, a⁻¹ * g (a⁻¹ • (y - c)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        dsimp [g]
        rw [he y, train_kernel_smul a ha]
        ring
    _ = _ := by
      rw [integral_const_mul, hchange]
      change a⁻¹ * (a ^ 3 * (∫ v : E3, g v)) = a ^ 2 * (∫ v : E3, g v)
      field_simp [ha.ne']

/-- Consecutive packet coordinates absorb the unit shift into the profile dilation. -/
theorem train_normalize_shift (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3) :
    trainNormalize P ε j (x + shift) =
      P.ratio • trainNormalize P ε (j - 1) x := by
  have ha := (train_coefficients_positive p P hT ε hε j).2.2
  have hr := hT.2.2.ratio_pos
  have hc : trainCenter j = trainCenter (j - 1) + shift := by
    unfold trainCenter
    push_cast
    rw [sub_smul, one_smul, sub_add_cancel]
  have he : P.ratio * (P.ratio * trainScale P ε j)⁻¹ =
      (trainScale P ε j)⁻¹ := by
    field_simp [hr.ne', ha.ne']
  unfold trainNormalize
  rw [(train_coefficient_recurrences p P hT ε j).2, hc, smul_smul, he]
  congr 1
  abel

/-- The critical scaling exponent cancels the Jacobian and kernel dilation. -/
theorem train_scaled_source_potential (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3)
    (f : E3 → ℝ) (hf : Continuous f) (hi : Integrable f) :
    shiftedNewton (fun y => trainScale P ε j ^ (-alpha p * p) *
        f (trainNormalize P ε j y)) x =
      trainScale P ε j ^ (-alpha p) *
        newton f (P.ratio • trainNormalize P ε (j - 1) x) := by
  let a := trainScale P ε j
  have ha : 0 < a := (train_coefficients_positive p P hT ε hε j).2.2
  have he : a ^ (-alpha p * p) * a ^ (2 : ℕ) = a ^ (-alpha p) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]
    congr 1
    have h := (train_exponent_bounds p P hT).2.2.2.2.2.2.1
    push_cast
    linarith only [h]
  unfold shiftedNewton
  rw [coreSplitting_newton_const_mul]
  calc
    _ = a ^ (-alpha p * p) * (a ^ 2 *
        newton f (trainNormalize P ε j (x + shift))) := by
      change a ^ (-alpha p * p) *
        newton (fun y => f (a⁻¹ • (y - trainCenter j))) (x + shift) = _
      rw [train_newton_affine f hf hi a ha (trainCenter j) (x + shift)]
      simp only [trainNormalize, a]
    _ = _ := by rw [← mul_assoc, he, train_normalize_shift p P hT ε hε]

/-- The input and output scales cancel the relative-profile dilation factor. -/
theorem train_scale_dilation_cancel (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) :
    trainScale P ε (j - 1) ^ (-alpha p) * P.ratio ^ alpha p =
      trainScale P ε j ^ (-alpha p) := by
  have ha := (train_coefficients_positive p P hT ε hε j).2.2
  have hr := hT.2.2.ratio_pos
  rw [(train_coefficient_recurrences p P hT ε j).2, Real.mul_rpow hr.le ha.le]
  calc
    _ = (P.ratio ^ (-alpha p) * P.ratio ^ alpha p) *
        trainScale P ε j ^ (-alpha p) := by ring
    _ = _ := by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]

/-- The shifted potential transfers an undamped packet one index backward. -/
theorem train_core_potential (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3) :
    shiftedNewton (fun y => trainCore p P ε j y ^ p) x =
      trainCore p P ε (j - 1) x := by
  let f : E3 → ℝ := fun y => profileValue P y ^ p
  have hp := (train_base_pos p P hT).1
  have hc : Continuous f := hT.2.2.contDiff.continuous.rpow_const (fun _ => Or.inr hp.le)
  have hi : Integrable f := hT.2.2.integrable
  have ha := (train_coefficients_positive p P hT ε hε j).2.2
  have he (y : E3) : trainCore p P ε j y ^ p =
      trainScale P ε j ^ (-alpha p * p) * f (trainNormalize P ε j y) := by
    unfold trainCore
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (hT.2.2.positive _).le,
      ← Real.rpow_mul ha.le]
  simp_rw [he]
  rw [train_scaled_source_potential p P hT ε hε j x f hc hi]
  conv_rhs =>
    unfold trainCore
    rw [hT.2.2.potential (trainNormalize P ε (j - 1) x), ← mul_assoc,
      train_scale_dilation_cancel p P hT ε hε j]

/-- The shifted potential transfers a damped packet one index backward. -/
theorem train_packet_potential (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3) :
    shiftedNewton (fun y => trainPacket p P ε j y ^ p) x =
      trainPacket p P ε (j - 1) x := by
  have ha := (train_amplitude_bounds p P hT j).1
  have hcore := train_core_potential p P hT ε hε j x
  have he : (fun y => trainPacket p P ε j y ^ p) =
      fun y => trainAmplitude p j ^ p * trainCore p P ε j y ^ p := by
    funext y
    exact Real.mul_rpow ha.le (train_core_pos p P hT ε hε j y).le
  rw [he]
  have hlin : shiftedNewton
      (fun y => trainAmplitude p j ^ p * trainCore p P ε j y ^ p) x =
      trainAmplitude p j ^ p * shiftedNewton (fun y => trainCore p P ε j y ^ p) x := by
    unfold shiftedNewton newton
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by ring
  rw [hlin, hcore, ← (train_coefficient_recurrences p P hT ε j).1]
  rfl

/-- Uniform two-sided Newtonian envelopes for every packet scale and center. -/
theorem train_core_envelope (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (j : ℤ) (x : E3),
        c * trainScale P ε j ^ beta p /
            (trainScale P ε j + ‖x - trainCenter j‖) ≤ trainCore p P ε j x ∧
        trainCore p P ε j x ≤
          C * trainScale P ε j ^ beta p /
            (trainScale P ε j + ‖x - trainCenter j‖) := by
  obtain ⟨c, C, hc, hC, hprof⟩ := hT.2.2.fast_bounds
  refine ⟨c, C, hc, hC, ?_⟩
  intro ε hε _ j x
  let a := trainScale P ε j
  let d := ‖x - trainCenter j‖
  have ha : 0 < a := (train_coefficients_positive p P hT ε hε j).2.2
  have hd : 0 ≤ d := norm_nonneg _
  have hn : ‖trainNormalize P ε j x‖ = d / a := by
    unfold trainNormalize
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    change a⁻¹ * d = d / a
    ring
  have he : a ^ beta p = a ^ (-alpha p) * a := by
    unfold beta
    have he' : 1 - alpha p = -alpha p + 1 := by ring
    rw [he', Real.rpow_add ha, Real.rpow_one]
  have hmul (B : ℝ) :
      a ^ (-alpha p) * (B / (1 + d / a)) = B * a ^ beta p / (a + d) := by
    rw [he]
    have hs : 0 < a + d := add_pos_of_pos_of_nonneg ha hd
    have hden : 0 < 1 + d / a :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hd ha.le)
    field_simp [ha.ne', hs.ne', hden.ne']
  obtain ⟨hl, hu⟩ := hprof (trainNormalize P ε j x)
  rw [hn] at hl hu
  change c * a ^ beta p / (a + d) ≤
      a ^ (-alpha p) * profileValue P (trainNormalize P ε j x) ∧
      a ^ (-alpha p) * profileValue P (trainNormalize P ε j x) ≤
        C * a ^ beta p / (a + d)
  rw [← hmul c, ← hmul C]
  exact ⟨mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg ha.le _),
    mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg ha.le _)⟩

/-- The Banach space of bounded normalized correction components. -/
abbrev ErrorSpace := BoundedContinuousFunction (ℤ × E3) ℝ

/-- A normalized correction slice is continuous. -/
theorem error_slice_continuous (q : ErrorSpace) (j : ℤ) :
    Continuous (fun z : E3 => q (j, z)) := by
  exact q.continuous.comp (continuous_const.prodMk continuous_id)

/-- A normalized correction slice is bounded. -/
theorem error_slice_bounded (q : ErrorSpace) (j : ℤ) :
    ∃ C : ℝ, ∀ x y : E3, dist (q (j, x)) (q (j, y)) ≤ C := by
  exact ⟨2 * ‖q‖, fun x y => q.dist_le_two_norm (j, x) (j, y)⟩

/-- The bounded continuous normalized correction at a single packet. -/
def errorSlice (q : ErrorSpace) (j : ℤ) : Core where
  toFun z := q (j, z)
  continuous_toFun := error_slice_continuous q j
  map_bounded' := error_slice_bounded q j

/-- Taking one correction slice preserves addition. -/
theorem error_slice_add (j : ℤ) (q r : ErrorSpace) :
    errorSlice (q + r) j = errorSlice q j + errorSlice r j := by
  apply BoundedContinuousFunction.ext
  intro x
  rfl

/-- Taking one correction slice preserves scalar multiplication. -/
theorem error_slice_smul (j : ℤ) (c : ℝ) (q : ErrorSpace) :
    errorSlice (c • q) j = c • errorSlice q j := by
  apply BoundedContinuousFunction.ext
  intro x
  rfl

/-- Restriction to a slice does not increase the bounded-function norm. -/
theorem error_slice_norm_le (q : ErrorSpace) (j : ℤ) : ‖errorSlice q j‖ ≤ ‖q‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  exact q.norm_coe_le_norm (j, x)

/-- Taking one correction slice is continuous in the supremum norm. -/
theorem error_slice_map_continuous (j : ℤ) :
    Continuous (fun q : ErrorSpace => errorSlice q j) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro q r
  simp only [NNReal.coe_one, one_mul]
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro x
  exact BoundedContinuousFunction.dist_coe_le_dist (j, x)

/-- The bounded linear restriction to a normalized packet slice. -/
def errorSliceMap (j : ℤ) : ErrorSpace →L[ℝ] Core where
  toLinearMap :=
    { toFun := fun q => errorSlice q j
      map_add' := error_slice_add j
      map_smul' := error_slice_smul j }
  cont := error_slice_map_continuous j

/-- Decoding a normalized correction into its physical component. -/
def errorComponent (p : ℝ) (P : ProfileData) (ε : ℝ)
    (q : ErrorSpace) (j : ℤ) (x : E3) : ℝ :=
  trainWeight p P j * trainCore p P ε j x * q (j, trainNormalize P ε j x)

/-- The denominator in the physical error norm is strictly positive. -/
theorem train_error_denominator_pos (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3) :
    0 < trainWeight p P j * trainCore p P ε j x :=
  mul_pos (train_coefficients_positive p P hT ε hε j).2.1
    (train_core_pos p P hT ε hε j x)

/-- At a physical point the relative error quotient is the absolute normalized value. -/
theorem error_quotient_eq (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε) (q : ErrorSpace) (j : ℤ) (x : E3) :
    |errorComponent p P ε q j x| /
        (trainWeight p P j * trainCore p P ε j x) =
      |q (j, trainNormalize P ε j x)| := by
  have hd := train_error_denominator_pos p P hT ε hε j x
  unfold errorComponent
  rw [abs_mul, abs_of_pos hd]
  exact (div_eq_iff hd.ne').2 (mul_comm _ _)

/-- Continuity on the integer-product domain is checked on its open slices. -/
theorem train_continuous_of_slices (f : ℤ × E3 → ℝ)
    (hf : ∀ j : ℤ, Continuous (fun z : E3 => f (j, z))) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨j, z⟩
  have h : ContinuousAt (fun a : ℤ × E3 => f (j, a.2)) (j, z) :=
    ((hf j).comp continuous_snd).continuousAt
  apply h.congr
  have hj : ∀ᶠ a : ℤ × E3 in nhds (j, z), a.1 = j := by
    have hs : ({j} : Set ℤ) ∈ nhds j := by rw [nhds_discrete]; simp
    have hc : ContinuousAt (Prod.fst : ℤ × E3 → ℤ) (j, z) :=
      continuous_fst.continuousAt
    exact hc.preimage_mem_nhds hs
  filter_upwards [hj] with a ha
  rcases a with ⟨i, w⟩
  change i = j at ha
  subst i
  rfl

/-- The supremum norm equals the prescribed weighted physical error norm. -/
theorem error_norm_eq (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (q : ErrorSpace) :
    ‖q‖ = ⨆ j : ℤ, ⨆ x : E3,
      |errorComponent p P ε q j x| /
        (trainWeight p P j * trainCore p P ε j x) := by
  let F : ℤ → E3 → ℝ := fun j x => |errorComponent p P ε q j x| /
    (trainWeight p P j * trainCore p P ε j x)
  have hb (j : ℤ) (x : E3) : F j x ≤ ‖q‖ := by
    dsimp [F]
    rw [error_quotient_eq p P hT ε hε]
    exact q.norm_coe_le_norm _
  have hb' (j : ℤ) : BddAbove (Set.range (F j)) :=
    ⟨‖q‖, by rintro _ ⟨x, rfl⟩; exact hb j x⟩
  have hs (j : ℤ) : (⨆ x : E3, F j x) ≤ ‖q‖ := ciSup_le (hb j)
  have hs' : BddAbove (Set.range (fun j : ℤ => ⨆ x : E3, F j x)) :=
    ⟨‖q‖, by rintro _ ⟨j, rfl⟩; exact hs j⟩
  change ‖q‖ = ⨆ j : ℤ, ⨆ x : E3, F j x
  apply le_antisymm
  · apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    rintro ⟨j, z⟩
    have he := error_quotient_eq p P hT ε hε q j (trainDenormalize P ε j z)
    rw [train_normalize_denormalize p P hT ε hε] at he
    change |q (j, z)| ≤ _
    rw [← he]
    exact (le_ciSup (hb' j) (trainDenormalize P ε j z)).trans (le_ciSup hs' j)
  · exact ciSup_le hs

/-- Each physical correction obeys its packetwise weighted bound. -/
theorem error_component_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε)
    (q : ErrorSpace) (j : ℤ) (x : E3) :
    |errorComponent p P ε q j x| ≤
      ‖q‖ * trainWeight p P j * trainCore p P ε j x := by
  have hd := train_error_denominator_pos p P hT ε hε j x
  unfold errorComponent
  rw [abs_mul, abs_of_pos hd]
  calc
    _ ≤ (trainWeight p P j * trainCore p P ε j x) * ‖q‖ :=
      mul_le_mul_of_nonneg_left (q.norm_coe_le_norm _) hd.le
    _ = _ := by ring

/-- Every continuous family with finite weighted supremum has unique coordinates. -/
theorem error_decoding_surjective (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε)
    (f : ℤ → E3 → ℝ) (hf : ∀ j : ℤ, Continuous (f j))
    (hbound : ∃ C : ℝ, ∀ (j : ℤ) (x : E3),
      |f j x| ≤ C * trainWeight p P j * trainCore p P ε j x) :
    ∃! q : ErrorSpace, ∀ (j : ℤ) (x : E3),
      errorComponent p P ε q j x = f j x := by
  obtain ⟨C, hC⟩ := hbound
  let g : ℤ × E3 → ℝ := fun a =>
    f a.1 (trainDenormalize P ε a.1 a.2) /
      (trainWeight p P a.1 * trainCore p P ε a.1 (trainDenormalize P ε a.1 a.2))
  have hc : Continuous g := by
    apply train_continuous_of_slices
    intro j
    have ht : Continuous (trainDenormalize P ε j) := by
      unfold trainDenormalize
      fun_prop
    change Continuous (fun z : E3 =>
      f j (trainDenormalize P ε j z) /
        (trainWeight p P j * trainCore p P ε j (trainDenormalize P ε j z)))
    exact ((hf j).comp ht).div
      ((continuous_const : Continuous (fun _ : E3 => trainWeight p P j)).mul
        ((train_core_continuous p P hT ε j).comp ht))
      (fun z => (train_error_denominator_pos p P hT ε hε j
        (trainDenormalize P ε j z)).ne')
  have hb (a : ℤ × E3) : ‖g a‖ ≤ C := by
    have hd := train_error_denominator_pos p P hT ε hε a.1
      (trainDenormalize P ε a.1 a.2)
    change |g a| ≤ C
    dsimp [g]
    rw [abs_div, abs_of_pos hd]
    apply (div_le_iff₀ hd).2
    rw [← mul_assoc]
    exact hC a.1 (trainDenormalize P ε a.1 a.2)
  let q : ErrorSpace := BoundedContinuousFunction.ofNormedAddCommGroup g hc C hb
  have hq (j : ℤ) (x : E3) : errorComponent p P ε q j x = f j x := by
    have hd := train_error_denominator_pos p P hT ε hε j x
    change (trainWeight p P j * trainCore p P ε j x) * g (j, trainNormalize P ε j x) = _
    dsimp [g]
    rw [train_denormalize_normalize p P hT ε hε]
    exact (mul_comm _ _).trans (div_mul_cancel₀ _ hd.ne')
  refine ⟨q, hq, ?_⟩
  intro r hr
  apply BoundedContinuousFunction.ext
  rintro ⟨j, z⟩
  have he := hr j (trainDenormalize P ε j z)
  rw [← hq j (trainDenormalize P ε j z)] at he
  unfold errorComponent at he
  rw [train_normalize_denormalize p P hT ε hε] at he
  exact mul_left_cancel₀ (train_error_denominator_pos p P hT ε hε j _).ne' he

/-- Rescaling a physical correction recovers its relative profile coordinates. -/
theorem error_component_normalized (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε)
    (q : ErrorSpace) (j : ℤ) (z : E3) :
    trainScale P ε j ^ alpha p *
        errorComponent p P ε q j (trainDenormalize P ε j z) =
      trainWeight p P j * profileValue P z * q (j, z) := by
  have hs := (train_coefficients_positive p P hT ε hε j).2.2
  unfold errorComponent trainCore
  rw [train_normalize_denormalize p P hT ε hε]
  have he : trainScale P ε j ^ alpha p * trainScale P ε j ^ (-alpha p) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  calc
    _ = (trainScale P ε j ^ alpha p * trainScale P ε j ^ (-alpha p)) *
        (trainWeight p P j * profileValue P z * q (j, z)) := by ring
    _ = _ := by rw [he, one_mul]

/-- Absolute convergence uniformly on compact sets, expressed by finite tails. -/
def LocallyNormallySummable (f : ℤ → E3 → ℝ) : Prop :=
  ∀ K : Set E3, IsCompact K → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ s : Finset ℤ, (∀ j ∈ s, (N : ℤ) < |j|) →
      ∀ x ∈ K, ∑ j ∈ s, |f j x| < δ

/-- The sum of all damped packets. -/
def trainSum (p : ℝ) (P : ProfileData) (ε : ℝ) (x : E3) : ℝ :=
  ∑' j : ℤ, trainPacket p P ε j x

/-- The sum of the positive envelopes for all correction components. -/
def trainEnvelope (p : ℝ) (P : ProfileData) (ε : ℝ) (x : E3) : ℝ :=
  ∑' j : ℤ, trainWeight p P j * trainCore p P ε j x

/-- The sum of all physical correction components. -/
def errorSum (p : ℝ) (P : ProfileData) (ε : ℝ)
    (q : ErrorSpace) (x : E3) : ℝ :=
  ∑' j : ℤ, errorComponent p P ε q j x

/-- The integral formula for the finite-exponent Lebesgue norm. -/
def trainLpNorm (p : ℝ) (f : E3 → ℝ) : ℝ :=
  (∫ x, |f x| ^ p) ^ (1 / p)

/-- Real powers of the scale factor separate the physical scale and packet index. -/
theorem train_scale_power (P : ProfileData) (ε : ℝ) (hε : 0 < ε)
    (hr : 0 < P.ratio) (t : ℝ) (j : ℤ) :
    trainScale P ε j ^ t = ε ^ t * (P.ratio ^ t) ^ (-j) := by
  unfold trainScale
  rw [Real.mul_rpow hε.le (zpow_nonneg hr.le _),
    ← Real.rpow_intCast_mul hr.le (-j) t, mul_comm ((-j : ℤ) : ℝ) t,
    Real.rpow_mul_intCast hr.le]

/-- A common positive majorant for the packet amplitude and correction weight. -/
def trainCoefficientMajorant (p : ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ j then 1 else trainAmplitude p j ^ trainTheta

/-- Both packet coefficient families are bounded by the common majorant. -/
theorem train_coefficients_le_majorant (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) :
    trainAmplitude p j ≤ trainCoefficientMajorant p j ∧
      trainWeight p P j ≤ trainCoefficientMajorant p j := by
  have ha := train_amplitude_bounds p P hT j
  by_cases hj : 0 ≤ j
  · simp only [trainCoefficientMajorant, trainWeight, if_pos hj]
    exact ⟨ha.2, zpow_le_one₀ (train_eta_pos p P hT)
      (train_eta_bounds p P hT).2.le hj⟩
  · simp only [trainCoefficientMajorant, trainWeight, if_neg hj]
    refine ⟨?_, le_rfl⟩
    calc
      trainAmplitude p j = trainAmplitude p j ^ (1 : ℝ) :=
        (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2
        (by norm_num [trainTheta])

/-- Positive scale moments of the coefficient majorant are summable on both tails. -/
theorem train_coefficient_moment_summable (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun j : ℤ => trainCoefficientMajorant p j * trainScale P ε j ^ t) := by
  have hp : 1 < p := by linarith [hT.1.1]
  have hr := hT.2.2.ratio_pos
  have hb : 0 < P.ratio ^ t := Real.rpow_pos_of_pos hr _
  have hb1 : 1 < P.ratio ^ t := Real.one_lt_rpow hT.2.1.1 ht
  have hpos : Summable (fun n : ℕ => trainCoefficientMajorant p (n : ℤ) *
      trainScale P ε (n : ℤ) ^ t) := by
    have he (n : ℕ) : trainCoefficientMajorant p (n : ℤ) *
        trainScale P ε (n : ℤ) ^ t = ε ^ t * ((P.ratio ^ t)⁻¹) ^ n := by
      have hn : 0 ≤ (n : ℤ) := by positivity
      rw [trainCoefficientMajorant, if_pos hn, one_mul, train_scale_power P ε hε hr,
        zpow_neg, zpow_natCast, inv_pow]
    simp_rw [he]
    exact (summable_geometric_of_lt_one (inv_nonneg.mpr hb.le)
      ((inv_lt_one₀ hb).2 hb1)).mul_left _
  have hneg : Summable (fun n : ℕ => trainCoefficientMajorant p (-(n : ℤ)) *
      trainScale P ε (-(n : ℤ)) ^ t) := by
    let b := P.ratio ^ t
    have hs : Summable (fun n : ℕ =>
        ε ^ t * (Real.exp (-trainTheta * p ^ n) * b ^ n)) := by
      have h := summable_superexponential p trainTheta b 0 hp
        (by norm_num [trainTheta]) hb le_rfl
      simpa only [Real.rpow_zero, mul_one] using h.mul_left (ε ^ t)
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : ¬ 0 ≤ -(n : ℤ) := by omega
    have he : trainCoefficientMajorant p (-(n : ℤ)) =
        Real.exp (-trainTheta * p ^ n) := by
      simp only [trainCoefficientMajorant, if_neg hn', trainAmplitude, neg_neg,
        zpow_natCast, ← Real.exp_mul]
      congr 1
      ring
    rw [he, train_scale_power P ε hε hr, neg_neg, zpow_natCast,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp [b]
    exact le_of_eq (by ring)
  exact Summable.of_nat_of_neg hpos hneg

/-- Compact sets are eventually separated from all integer packet centers. -/
theorem train_centers_separated (K : Set E3) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ j : ℤ, (N : ℤ) < |j| → ∀ x ∈ K, 1 ≤ ‖x - trainCenter j‖ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
  obtain ⟨N, hN⟩ := exists_nat_ge (R + 1)
  refine ⟨N, ?_⟩
  intro j hj x hx
  have hx' : ‖x‖ ≤ R := by
    have h := Metric.mem_closedBall.mp (hR hx)
    simpa only [dist_zero_right] using h
  have hj' : (N : ℝ) < |(j : ℝ)| := by exact_mod_cast hj
  have hc : ‖trainCenter j‖ = |(j : ℝ)| := by
    have hs : ‖shift‖ = 1 := by simp [shift]
    rw [trainCenter, norm_smul, Real.norm_eq_abs, hs, mul_one]
  have htri : ‖trainCenter j‖ ≤ ‖x‖ + ‖x - trainCenter j‖ := by
    calc
      _ = ‖x - (x - trainCenter j)‖ := by
        congr 1
        abel
      _ ≤ _ := norm_sub_le _ _
  rw [hc] at htri
  linarith

/-- A summable positive scale moment controls all sufficiently distant compact tails. -/
theorem train_weighted_core_normal (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (w : ℤ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ j, w j ≤ trainCoefficientMajorant p j) :
    LocallyNormallySummable (fun j x => w j * trainCore p P ε j x) := by
  classical
  obtain ⟨_, C, _, hC, hcore⟩ := train_core_envelope p P hT
  have ht : 0 < beta p := by linarith [(train_exponent_bounds p P hT).2.2.1]
  let g : ℤ → ℝ := fun j => C * (trainCoefficientMajorant p j *
    trainScale P ε j ^ beta p)
  have hg : Summable g :=
    (train_coefficient_moment_summable p P hT ε hε.1 (beta p) ht).mul_left C
  have hgn (j : ℤ) : 0 ≤ g j := by
    have hw' := (hw j).trans (hb j)
    dsimp [g]
    exact mul_nonneg hC.le (mul_nonneg hw'
      (Real.rpow_nonneg (train_coefficients_positive p P hT ε hε.1 j).2.2.le _))
  intro K hK δ hδ
  obtain ⟨N, hN⟩ := train_centers_separated K hK
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hg δ hδ
  refine ⟨max N (s.sup Int.natAbs), ?_⟩
  intro t ht' x hx
  have hfar (j : ℤ) (hj : j ∈ t) : (N : ℤ) < |j| := by
    have he : (N : ℤ) ≤ ((max N (s.sup Int.natAbs) : ℕ) : ℤ) := by
      exact_mod_cast le_max_left N (s.sup Int.natAbs)
    exact he.trans_lt (ht' j hj)
  have hdis : Disjoint t s := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    have hle : j.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hj'
    have hle' : |j| ≤ ((max N (s.sup Int.natAbs) : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hle.trans (le_max_right N (s.sup Int.natAbs))
    exact (not_lt_of_ge hle') (ht' j hj)
  have htail := hs t hdis
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => hgn j)] at htail
  calc
    _ ≤ ∑ j ∈ t, g j := by
      apply Finset.sum_le_sum
      intro j hj
      have ha := (train_coefficients_positive p P hT ε hε.1 j).2.2
      have hd := hN j (hfar j hj) x hx
      have hden : 1 ≤ trainScale P ε j + ‖x - trainCenter j‖ := by linarith
      have hB : trainCore p P ε j x ≤ C * trainScale P ε j ^ beta p := by
        refine (hcore ε hε.1 hε.2 j x).2.trans ?_
        apply (div_le_iff₀ (by linarith : 0 <
          trainScale P ε j + ‖x - trainCenter j‖)).2
        exact le_mul_of_one_le_right (by positivity) hden
      rw [abs_of_nonneg (mul_nonneg (hw j) (train_core_pos p P hT ε hε.1 j x).le)]
      calc
        _ ≤ w j * (C * trainScale P ε j ^ beta p) :=
          mul_le_mul_of_nonneg_left hB (hw j)
        _ ≤ trainCoefficientMajorant p j * (C * trainScale P ε j ^ beta p) :=
          mul_le_mul_of_nonneg_right (hb j) (by positivity)
        _ = g j := by dsimp [g]; ring
    _ < δ := htail

/-- Damped packets and error envelopes have locally uniform absolute sums. -/
theorem train_local_summability (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    LocallyNormallySummable (trainPacket p P ε) ∧
    LocallyNormallySummable
      (fun j x => trainWeight p P j * trainCore p P ε j x) := by
  exact ⟨train_weighted_core_normal p P hT ε hε (trainAmplitude p)
    (fun j => (train_amplitude_bounds p P hT j).1.le)
    (fun j => (train_coefficients_le_majorant p P hT j).1),
    train_weighted_core_normal p P hT ε hε (trainWeight p P)
      (fun j => (train_coefficients_positive p P hT ε hε.1 j).2.1.le)
      (fun j => (train_coefficients_le_majorant p P hT j).2)⟩

/-- The absolute value of the positive packet envelope is itself. -/
theorem train_envelope_term_nonneg (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3) :
    0 ≤ trainWeight p P j * trainCore p P ε j x :=
  (train_error_denominator_pos p P hT ε hε j x).le

/-- A damped packet is nonnegative. -/
theorem train_packet_nonneg (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3) :
    0 ≤ trainPacket p P ε j x := by
  unfold trainPacket
  exact mul_nonneg (train_amplitude_bounds p P hT j).1.le
    (train_core_pos p P hT ε hε j x).le

/-- Physical correction components have locally uniform absolute sums. -/
theorem error_local_summability (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) :
    LocallyNormallySummable (errorComponent p P ε q) := by
  intro K hK δ hδ
  have hq : 0 < ‖q‖ + 1 := by positivity
  obtain ⟨N, hN⟩ := (train_local_summability p P hT ε hε).2 K hK
    (δ / (‖q‖ + 1)) (div_pos hδ hq)
  refine ⟨N, ?_⟩
  intro t ht x hx
  have htail := hN t ht x hx
  simp only [abs_of_nonneg (train_envelope_term_nonneg p P hT ε hε.1 _ _)] at htail
  calc
    _ ≤ ∑ j ∈ t, (‖q‖ + 1) * (trainWeight p P j * trainCore p P ε j x) := by
      apply Finset.sum_le_sum
      intro j _
      refine (error_component_bound p P hT ε hε.1 q j x).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (train_envelope_term_nonneg p P hT ε hε.1 j x)
    _ = (‖q‖ + 1) * ∑ j ∈ t, trainWeight p P j * trainCore p P ε j x := by
      rw [Finset.mul_sum]
    _ < δ := by
      have h := (lt_div_iff₀ hq).1 htail
      linarith only [h, mul_comm (‖q‖ + 1)
        (∑ j ∈ t, trainWeight p P j * trainCore p P ε j x)]

/-- A finite-tail estimate on compact sets implies absolute pointwise summability. -/
theorem train_summable_of_normal (f : ℤ → E3 → ℝ)
    (hf : LocallyNormallySummable f) (x : E3) :
    Summable (fun j : ℤ => |f j x|) := by
  classical
  rw [summable_iff_vanishing_norm]
  intro δ hδ
  obtain ⟨N, hN⟩ := hf {x} isCompact_singleton δ hδ
  refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), ?_⟩
  intro t ht
  have hfar (j : ℤ) (hj : j ∈ t) : (N : ℤ) < |j| := by
    by_contra! h
    have hj' : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.mem_Icc.mpr (abs_le.mp h)
    exact Finset.disjoint_left.mp ht hj hj'
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
  exact hN t hfar x (Set.mem_singleton x)

/-- The three packet series are absolutely summable at every point. -/
theorem train_pointwise_summability (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (x : E3) :
    Summable (fun j : ℤ => |trainPacket p P ε j x|) ∧
    Summable (fun j : ℤ => trainWeight p P j * trainCore p P ε j x) ∧
    Summable (fun j : ℤ => |errorComponent p P ε q j x|) := by
  obtain ⟨hS, hE⟩ := train_local_summability p P hT ε hε
  have hq := error_local_summability p P hT ε hε q
  refine ⟨train_summable_of_normal _ hS x, ?_, train_summable_of_normal _ hq x⟩
  have h := train_summable_of_normal _ hE x
  simpa only [abs_of_nonneg (train_envelope_term_nonneg p P hT ε hε.1 _ _)] using h

/-- A normal family has a finite approximation uniform on each compact set. -/
theorem train_normal_sum_tail (f : ℤ → E3 → ℝ)
    (hf : LocallyNormallySummable f) (K : Set E3) (hK : IsCompact K)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset ℤ, ∀ y ∈ K,
      dist (∑' j : ℤ, f j y) (∑ j ∈ s, f j y) ≤ δ := by
  classical
  obtain ⟨N, hN⟩ := hf K hK δ hδ
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨s, ?_⟩
  intro y hy
  have ha := train_summable_of_normal f hf y
  have hs : Summable (fun j : ℤ => f j y) :=
    ha.of_norm_bounded (fun j => by rw [Real.norm_eq_abs])
  have hsub : Summable (fun j : {j : ℤ // j ∉ s} => |f j y|) := ha.subtype _
  have hbound : (∑' j : {j : ℤ // j ∉ s}, |f j y|) ≤ δ := by
    apply hsub.tsum_le_of_sum_le
    intro t
    let e : {j : ℤ // j ∉ s} ↪ ℤ := ⟨Subtype.val, Subtype.val_injective⟩
    have ht : ∀ j ∈ t.map e, (N : ℤ) < |j| := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
      by_contra! hk
      exact k.property (Finset.mem_Icc.mpr (abs_le.mp hk))
    calc
      _ = ∑ j ∈ t.map e, |f j y| := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl (fun _ _ => rfl)
      _ ≤ δ := (hN (t.map e) ht y hy).le
  have hn : Summable (fun j : {j : ℤ // j ∉ s} => ‖f j y‖) := by
    simpa only [Real.norm_eq_abs] using hsub
  have heq := hs.sum_add_tsum_subtype_compl s
  rw [Real.dist_eq, ← heq, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hn).trans hbound

/-- Local normal convergence of continuous real functions implies continuity of their sum. -/
theorem train_normal_sum_continuous (f : ℤ → E3 → ℝ)
    (hf : LocallyNormallySummable f) (hc : ∀ j, Continuous (f j)) :
    Continuous (fun x => ∑' j : ℤ, f j x) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro δ hδ
  obtain ⟨s, hs⟩ := train_normal_sum_tail f hf (Metric.closedBall x 1)
    (isCompact_closedBall x 1) (δ / 4) (by positivity)
  let g : E3 → ℝ := fun y => ∑ j ∈ s, f j y
  let F : E3 → ℝ := fun y => ∑' j : ℤ, f j y
  have hg : Continuous g := by
    unfold g
    fun_prop
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp hg.continuousAt
    (δ / 4) (by positivity)
  refine ⟨min r 1, lt_min hr zero_lt_one, ?_⟩
  intro y hy
  have hyK : y ∈ Metric.closedBall x 1 :=
    Metric.mem_closedBall.mpr (hy.le.trans (min_le_right _ _))
  have hxK : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall.mpr (by simp)
  have h1 : dist (F y) (g y) ≤ δ / 4 := hs y hyK
  have h2 : dist (F x) (g x) ≤ δ / 4 := hs x hxK
  have h3 : dist (g y) (g x) < δ / 4 := hnear (hy.trans_le (min_le_left _ _))
  change dist (F y) (F x) < δ
  calc
    dist (F y) (F x) ≤ dist (F y) (g y) + dist (g y) (F x) :=
      dist_triangle _ _ _
    _ ≤ dist (F y) (g y) + (dist (g y) (g x) + dist (g x) (F x)) :=
      add_le_add le_rfl (dist_triangle (g y) (g x) (F x))
    _ < δ := by
      rw [dist_comm (g x) (F x)]
      linarith only [h1, h2, h3, hδ]

/-- Packet sums, envelope sums, and correction sums are continuous. -/
theorem train_sums_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) :
    Continuous (trainSum p P ε) ∧ Continuous (trainEnvelope p P ε) ∧
      Continuous (errorSum p P ε q) := by
  obtain ⟨hS, hE⟩ := train_local_summability p P hT ε hε
  refine ⟨train_normal_sum_continuous _ hS ?_, train_normal_sum_continuous _ hE ?_,
    train_normal_sum_continuous _ (error_local_summability p P hT ε hε q) ?_⟩
  · intro j
    unfold trainPacket
    exact continuous_const.mul (train_core_continuous p P hT ε j)
  · intro j
    exact continuous_const.mul (train_core_continuous p P hT ε j)
  · intro j
    unfold errorComponent
    have hn : Continuous (trainNormalize P ε j) := by
      unfold trainNormalize
      fun_prop
    exact (continuous_const.mul (train_core_continuous p P hT ε j)).mul
      ((error_slice_continuous q j).comp hn)

/-- The finite-exponent seminorm agrees with the integral formula on integrable powers. -/
theorem train_memLp_norm_eq (p : ℝ) (hp : 0 < p) (f : E3 → ℝ)
    (hf : Continuous f) (hi : Integrable (fun x => |f x| ^ p)) :
    MemLp f (ENNReal.ofReal p) volume ∧
      eLpNorm f (ENNReal.ofReal p) volume = ENNReal.ofReal (trainLpNorm p f) := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : MemLp f (ENNReal.ofReal p) volume := by
    apply (integrable_norm_rpow_iff hf.aestronglyMeasurable hp₀ hp_top).mp
    simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using hi
  refine ⟨hm, ?_⟩
  rw [MemLp.eLpNorm_eq_integral_rpow_norm hp₀ hp_top hm]
  simp only [trainLpNorm, ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs, one_div]

/-- A scaled profile contributes its coefficient times the beta-over-p scale moment. -/
theorem train_scaled_lp_norm (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε)
    (j : ℤ) (w : ℝ) (hw : 0 ≤ w) :
    Integrable (fun x => |w * trainCore p P ε j x| ^ p) ∧
      trainLpNorm p (fun x => w * trainCore p P ε j x) =
        w * trainScale P ε j ^ (beta p / p) * trainLpNorm p (profileValue P) := by
  let a := trainScale P ε j
  let c := trainCenter j
  let F : E3 → ℝ := fun x => profileValue P x ^ p
  let J : ℝ := ∫ x, F x
  have hp := (train_base_pos p P hT).1
  have ha : 0 < a := (train_coefficients_positive p P hT ε hε j).2.2
  have hF : Integrable F := hT.2.2.integrable
  have hJ : 0 ≤ J := integral_nonneg fun x => Real.rpow_nonneg (hT.2.2.positive x).le p
  have hi : Integrable (fun x : E3 => F (a⁻¹ • (x - c))) := by
    have h := hF.comp_smul (inv_ne_zero ha.ne')
    simpa only [sub_eq_add_neg] using h.comp_add_right (-c)
  have hchange : (∫ x : E3, F (a⁻¹ • (x - c))) = a ^ 3 * J := by
    simp only [sub_eq_add_neg]
    rw [integral_add_right_eq_self (fun x : E3 => F (a⁻¹ • x)) (-c)]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume F ha.le]
    have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    rw [hdim, smul_eq_mul]
  have he : (fun x => |w * trainCore p P ε j x| ^ p) =
      fun x : E3 => (w ^ p * a ^ (-alpha p * p)) * F (a⁻¹ • (x - c)) := by
    funext x
    rw [abs_of_nonneg (mul_nonneg hw (train_core_pos p P hT ε hε j x).le)]
    change (w * (a ^ (-alpha p) * profileValue P (a⁻¹ • (x - c)))) ^ p = _
    have hpos : 0 ≤ profileValue P (a⁻¹ • (x - c)) := (hT.2.2.positive _).le
    have hap := Real.rpow_nonneg ha.le (-alpha p)
    rw [Real.mul_rpow hw (mul_nonneg hap hpos), Real.mul_rpow hap hpos,
      ← Real.rpow_mul ha.le]
    dsimp [F]
    ring
  have hint : Integrable (fun x => |w * trainCore p P ε j x| ^ p) := by
    rw [he]
    exact hi.const_mul _
  refine ⟨hint, ?_⟩
  have hscale : a ^ (-alpha p * p) * a ^ (3 : ℕ) = a ^ beta p := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_add ha]
    congr 1
    have hs := (train_exponent_bounds p P hT).2.2.2.2.2.2.1
    unfold beta
    push_cast
    linarith
  have hprofile : trainLpNorm p (profileValue P) = J ^ (1 / p) := by
    unfold trainLpNorm
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change |profileValue P x| ^ p = profileValue P x ^ p
      rw [abs_of_pos (hT.2.2.positive x)]
  unfold trainLpNorm
  change (∫ x, |w * trainCore p P ε j x| ^ p) ^ (1 / p) =
    w * a ^ (beta p / p) * trainLpNorm p (profileValue P)
  rw [he, integral_const_mul, hchange, hprofile]
  have hprod : w ^ p * a ^ (-alpha p * p) * (a ^ 3 * J) =
      w ^ p * (a ^ beta p * J) := by
    rw [← hscale]
    ring
  rw [hprod, Real.mul_rpow (Real.rpow_nonneg hw _) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg ha.le _) hJ, ← Real.rpow_mul hw,
    ← Real.rpow_mul ha.le]
  have hexp : p * (1 / p) = 1 := by field_simp [hp.ne']
  have hexp' : beta p * (1 / p) = beta p / p := by ring
  rw [hexp, Real.rpow_one, hexp']
  ring

/-- A normally convergent sum with summable Lebesgue norm majorants has the same bound. -/
theorem train_lp_tsum_le (p : ℝ) (hp : 1 ≤ p) (f : ℤ → E3 → ℝ)
    (hc : ∀ j, Continuous (f j)) (hn : LocallyNormallySummable f)
    (hi : ∀ j, Integrable (fun x => |f j x| ^ p)) (b : ℤ → ℝ)
    (hb : ∀ j, 0 ≤ b j) (hs : Summable b)
    (hbound : ∀ j, trainLpNorm p (f j) ≤ b j) :
    Integrable (fun x => |∑' j, f j x| ^ p) ∧
      trainLpNorm p (fun x => ∑' j, f j x) ≤ ∑' j, b j := by
  classical
  let e := ENNReal.ofReal p
  let G : E3 → ℝ := fun x => ∑' j, f j x
  let F : Finset ℤ → E3 → ℝ := fun s => ∑ j ∈ s, f j
  let D : ℝ := ∑' j, b j
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have he₀ : e ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have he_top : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have he₁ : 1 ≤ e := by
    change 1 ≤ ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hD : 0 ≤ D := tsum_nonneg hb
  have hmeas (s : Finset ℤ) : AEStronglyMeasurable (F s) (volume : Measure E3) := by
    have hcont : Continuous (F s) := by
      change Continuous (fun x => (∑ j ∈ s, f j) x)
      simpa only [Finset.sum_apply] using
        (continuous_finsetSum s fun j _ => hc j)
    exact hcont.aestronglyMeasurable
  have hfin (s : Finset ℤ) : eLpNorm (F s) e volume ≤ ENNReal.ofReal D := by
    calc
      _ ≤ ∑ j ∈ s, eLpNorm (f j) e volume :=
        eLpNorm_sum_le (fun j _ => (hc j).aestronglyMeasurable) he₁
      _ ≤ ∑ j ∈ s, ENNReal.ofReal (b j) := by
        apply Finset.sum_le_sum
        intro j _
        change eLpNorm (f j) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (b j)
        rw [(train_memLp_norm_eq p hp₀ (f j) (hc j) (hi j)).2]
        exact ENNReal.ofReal_le_ofReal (hbound j)
      _ = ENNReal.ofReal (∑ j ∈ s, b j) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => hb j).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hs.sum_le_tsum s fun j _ => hb j)
  have hlim : ∀ᵐ x : E3 ∂(volume : Measure E3),
      Filter.Tendsto (fun s : Finset ℤ => F s x) Filter.atTop (nhds (G x)) := by
    filter_upwards [] with x
    have h := train_summable_of_normal f hn x
    have hsum : Summable (fun j => f j x) :=
      h.of_norm_bounded (fun j => by rw [Real.norm_eq_abs])
    simpa only [HasSum, SummationFilter.unconditional, F, G, Finset.sum_apply]
      using hsum.hasSum
  have hG : eLpNorm G e volume ≤ ENNReal.ofReal D :=
    MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto (u := Filter.atTop) (f := F) (g := G)
      (Filter.Eventually.of_forall hfin) hmeas hlim
  have hGc : Continuous G := train_normal_sum_continuous f hn hc
  have hmem : MemLp G e volume :=
    ⟨hGc.aestronglyMeasurable, hG.trans_lt ENNReal.ofReal_lt_top⟩
  have hGi : Integrable (fun x => |G x| ^ p) := by
    simpa only [e, ENNReal.toReal_ofReal hp₀.le, Real.norm_eq_abs] using
      hmem.integrable_norm_rpow he₀ he_top
  refine ⟨hGi, ?_⟩
  change eLpNorm G (ENNReal.ofReal p) volume ≤ ENNReal.ofReal D at hG
  rw [(train_memLp_norm_eq p hp₀ G hGc hGi).2] at hG
  exact (ENNReal.ofReal_le_ofReal_iff hD).mp hG

/-- The common coefficient moment controls the sum for every dominated family. -/
theorem train_weighted_lp_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (w : ℤ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ j, w j ≤ trainCoefficientMajorant p j) :
    Integrable (fun x => |∑' j, w j * trainCore p P ε j x| ^ p) ∧
      trainLpNorm p (fun x => ∑' j, w j * trainCore p P ε j x) ≤
        (trainLpNorm p (profileValue P) *
          (∑' j : ℤ, trainCoefficientMajorant p j *
            trainScale P 1 j ^ (beta p / p))) * ε ^ (beta p / p) := by
  let t := beta p / p
  let D := trainLpNorm p (profileValue P)
  let b : ℤ → ℝ := fun j => trainCoefficientMajorant p j * trainScale P 1 j ^ t
  let B := D * ε ^ t
  have hp : 0 < p := (train_base_pos p P hT).1
  have ht : 0 < t := div_pos
    (by linarith [(train_exponent_bounds p P hT).2.2.1]) hp
  have hD : 0 ≤ D := Real.rpow_nonneg (integral_nonneg fun x =>
    Real.rpow_nonneg (abs_nonneg (profileValue P x)) p) _
  have hB : 0 ≤ B := mul_nonneg hD (Real.rpow_nonneg hε.1.le _)
  have hbn (j : ℤ) : 0 ≤ b j :=
    mul_nonneg ((hw j).trans (hb j))
      (Real.rpow_nonneg (train_coefficients_positive p P hT 1 zero_lt_one j).2.2.le _)
  have hbs : Summable b :=
    train_coefficient_moment_summable p P hT 1 zero_lt_one t ht
  have hnorm (j : ℤ) : trainLpNorm p (fun x => w j * trainCore p P ε j x) ≤
      B * b j := by
    rw [(train_scaled_lp_norm p P hT ε hε.1 j (w j) (hw j)).2]
    have hscale : trainScale P ε j ^ t = ε ^ t * trainScale P 1 j ^ t := by
      rw [train_scale_power P ε hε.1 hT.2.2.ratio_pos,
        train_scale_power P 1 zero_lt_one hT.2.2.ratio_pos, Real.one_rpow, one_mul]
    change w j * trainScale P ε j ^ t * D ≤ B * b j
    rw [hscale]
    calc
      _ ≤ trainCoefficientMajorant p j * (ε ^ t * trainScale P 1 j ^ t) * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb j)
          (mul_nonneg (Real.rpow_nonneg hε.1.le t)
            (Real.rpow_nonneg
              (train_coefficients_positive p P hT 1 zero_lt_one j).2.2.le t))) hD
      _ = _ := by dsimp [B, b]; ring
  have h := train_lp_tsum_le p (by linarith [hT.1.1])
    (fun j x => w j * trainCore p P ε j x)
    (fun j => continuous_const.mul (train_core_continuous p P hT ε j))
    (train_weighted_core_normal p P hT ε hε w hw hb)
    (fun j => (train_scaled_lp_norm p P hT ε hε.1 j (w j) (hw j)).1)
    (fun j => B * b j) (fun j => mul_nonneg hB (hbn j)) (hbs.mul_left B) hnorm
  refine ⟨h.1, ?_⟩
  refine h.2.trans_eq ?_
  rw [tsum_mul_left]
  change (D * ε ^ t) * (∑' j, b j) = (D * (∑' j, b j)) * ε ^ t
  ring

/-- Packet and envelope sums have uniform Lebesgue norm estimates. -/
theorem train_lp_bound (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun x => |trainSum p P ε x| ^ p) ∧
      Integrable (fun x => |trainEnvelope p P ε x| ^ p) ∧
      trainLpNorm p (trainSum p P ε) + trainLpNorm p (trainEnvelope p P ε) ≤
        C * ε ^ (beta p / p) := by
  let D := trainLpNorm p (profileValue P) *
    (∑' j : ℤ, trainCoefficientMajorant p j * trainScale P 1 j ^ (beta p / p))
  have hD : 0 ≤ D := by
    apply mul_nonneg
    · unfold trainLpNorm
      exact Real.rpow_nonneg (integral_nonneg fun x =>
        Real.rpow_nonneg (abs_nonneg (profileValue P x)) p) _
    · apply tsum_nonneg
      intro j
      exact mul_nonneg ((train_amplitude_bounds p P hT j).1.le.trans
        (train_coefficients_le_majorant p P hT j).1)
        (Real.rpow_nonneg (train_coefficients_positive p P hT 1 zero_lt_one j).2.2.le _)
  refine ⟨2 * D + 1, by linarith, ?_⟩
  intro ε hε hε'
  have hS := train_weighted_lp_bound p P hT ε ⟨hε, hε'⟩ (trainAmplitude p)
    (fun j => (train_amplitude_bounds p P hT j).1.le)
    (fun j => (train_coefficients_le_majorant p P hT j).1)
  have hE := train_weighted_lp_bound p P hT ε ⟨hε, hε'⟩ (trainWeight p P)
    (fun j => (train_coefficients_positive p P hT ε hε j).2.1.le)
    (fun j => (train_coefficients_le_majorant p P hT j).2)
  refine ⟨hS.1, hE.1, ?_⟩
  calc
    _ ≤ D * ε ^ (beta p / p) + D * ε ^ (beta p / p) := add_le_add hS.2 hE.2
    _ ≤ (2 * D + 1) * ε ^ (beta p / p) := by
      nlinarith only [Real.rpow_nonneg hε.le (beta p / p)]

/-- An absolutely summable real family is controlled by a summable majorant. -/
theorem abs_tsum_le_mul_tsum_of_bound {f g : ℤ → ℝ} (C : ℝ)
    (hf : Summable (fun j : ℤ => |f j|)) (hg : Summable g)
    (h : ∀ j : ℤ, |f j| ≤ C * g j) :
    |∑' j : ℤ, f j| ≤ C * ∑' j : ℤ, g j := by
  have hn : Summable (fun j : ℤ => ‖f j‖) := by
    exact hf
  have ht : |∑' j : ℤ, f j| ≤ ∑' j : ℤ, |f j| :=
    norm_tsum_le_tsum_norm hn
  have hm : Summable (fun j : ℤ => C * g j) := hg.mul_left C
  calc
    _ ≤ ∑' j : ℤ, |f j| := ht
    _ ≤ ∑' j : ℤ, C * g j := Summable.tsum_le_tsum h hf hm
    _ = _ := by rw [tsum_mul_left]

/-- The total correction is controlled by its norm and the envelope. -/
theorem error_sum_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (x : E3) :
    |errorSum p P ε q x| ≤ ‖q‖ * trainEnvelope p P ε x := by
  obtain ⟨_, hE, hq⟩ := train_pointwise_summability p P hT ε hε q x
  have hb (j : ℤ) : |errorComponent p P ε q j x| ≤
      ‖q‖ * (trainWeight p P j * trainCore p P ε j x) := by
    rw [← mul_assoc]
    exact error_component_bound p P hT ε hε.1 q j x
  exact abs_tsum_le_mul_tsum_of_bound
    (f := fun j => errorComponent p P ε q j x)
    (g := fun j => trainWeight p P j * trainCore p P ε j x)
    ‖q‖ hq hE hb

/-- Every correction sum has integrable absolute pth power. -/
theorem error_sum_integrable (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) :
    Integrable (fun x => |errorSum p P ε q x| ^ p) := by
  obtain ⟨C, hC, hLp⟩ := train_lp_bound p P hT
  obtain ⟨_, hE, _⟩ := hLp ε hε.1 hε.2
  have hp : 0 < p := (train_base_pos p P hT).1
  have he (x : E3) : 0 ≤ trainEnvelope p P ε x := by
    unfold trainEnvelope
    exact tsum_nonneg fun j => train_envelope_term_nonneg p P hT ε hε.1 j x
  have hc := (train_sums_continuous p P hT ε hε q).2.2.abs.rpow_const
    (fun _ => Or.inr hp.le)
  refine (hE.const_mul (‖q‖ ^ p)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [] with x
  change ‖|errorSum p P ε q x| ^ p‖ ≤ ‖q‖ ^ p * |trainEnvelope p P ε x| ^ p
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (he x),
    ← Real.mul_rpow (norm_nonneg q) (he x)]
  exact Real.rpow_le_rpow (abs_nonneg _) (error_sum_bound p P hT ε hε q x) hp.le

/-- Mixed packet and envelope sources satisfy Young's pointwise majorant. -/
theorem train_mixed_integrability (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (m : ℝ) (hm : 0 ≤ m ∧ m ≤ p) :
    (∀ x : E3, trainSum p P ε x ^ (p - m) * trainEnvelope p P ε x ^ m ≤
      trainSum p P ε x ^ p + trainEnvelope p P ε x ^ p) ∧
    Integrable (fun x => trainSum p P ε x ^ (p - m) *
      trainEnvelope p P ε x ^ m) := by
  have hp := (train_base_pos p P hT).1
  have hS (x : E3) : 0 ≤ trainSum p P ε x := by
    unfold trainSum
    exact tsum_nonneg fun j => train_packet_nonneg p P hT ε hε.1 j x
  have hE (x : E3) : 0 ≤ trainEnvelope p P ε x := by
    unfold trainEnvelope
    exact tsum_nonneg fun j => train_envelope_term_nonneg p P hT ε hε.1 j x
  have hmix (x : E3) :
      trainSum p P ε x ^ (p - m) * trainEnvelope p P ε x ^ m ≤
        trainSum p P ε x ^ p + trainEnvelope p P ε x ^ p := by
    have he : 0 ≤ p - m := sub_nonneg.mpr hm.2
    rcases le_total (trainSum p P ε x) (trainEnvelope p P ε x) with h | h
    · calc
        _ ≤ trainEnvelope p P ε x ^ (p - m) * trainEnvelope p P ε x ^ m :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hS x) h he)
            (Real.rpow_nonneg (hE x) m)
        _ = trainEnvelope p P ε x ^ p := by
          rw [← Real.rpow_add_of_nonneg (hE x) he hm.1, sub_add_cancel]
        _ ≤ _ := by
          have hn := Real.rpow_nonneg (hS x) p
          linarith
    · calc
        _ ≤ trainSum p P ε x ^ (p - m) * trainSum p P ε x ^ m :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hE x) h hm.1)
            (Real.rpow_nonneg (hS x) (p - m))
        _ = trainSum p P ε x ^ p := by
          rw [← Real.rpow_add_of_nonneg (hS x) he hm.1, sub_add_cancel]
        _ ≤ _ := by
          have hn := Real.rpow_nonneg (hE x) p
          linarith
  refine ⟨hmix, ?_⟩
  obtain ⟨_, _, hLp⟩ := train_lp_bound p P hT
  obtain ⟨hiS, hiE, _⟩ := hLp ε hε.1 hε.2
  have hi := hiS.add hiE
  obtain ⟨hcS, hcE, _⟩ := train_sums_continuous p P hT ε hε (0 : ErrorSpace)
  have hc := (hcS.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hm.2))).mul
    (hcE.rpow_const fun _ => Or.inr hm.1)
  refine hi.mono' hc.aestronglyMeasurable ?_
  filter_upwards [] with x
  change ‖trainSum p P ε x ^ (p - m) * trainEnvelope p P ε x ^ m‖ ≤
    |trainSum p P ε x| ^ p + |trainEnvelope p P ε x| ^ p
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hS x) _)
      (Real.rpow_nonneg (hE x) _)), abs_of_nonneg (hS x), abs_of_nonneg (hE x)]
  exact hmix x

/-- The value of the ideal transfer in unweighted relative coordinates. -/
def idealValue (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (q : ErrorSpace) (a : ℤ × E3) : ℝ :=
  trainAmplitude p (a.1 + 1) ^ (p - 1) *
    (trainWeight p P (a.1 + 1) / trainWeight p P a.1) *
    relativeCoreOperator p P hT.2.2 (errorSlice q (a.1 + 1)) a.2

/-- A strictly negative backward weight ratio simplifies using the amplitude recurrence. -/
theorem train_backward_coefficient_eq (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) (hj : j ≤ -2) :
    p * trainAmplitude p (j + 1) ^ (p - 1) *
      trainWeight p P (j + 1) / trainWeight p P j =
        p * trainAmplitude p (j + 1) ^ ((p - 1) / 4) := by
  have hrec := (train_coefficient_recurrences p P hT 1 (j + 1)).1
  have hj' : j + 1 - 1 = j := by omega
  rw [hj'] at hrec
  have ha := (train_amplitude_bounds p P hT (j + 1)).1
  rw [trainWeight, if_neg (by omega : ¬ 0 ≤ j + 1),
    trainWeight, if_neg (by omega : ¬ 0 ≤ j), hrec]
  unfold trainTheta
  rw [← Real.rpow_mul ha.le]
  rw [mul_assoc, ← Real.rpow_add ha, mul_div_assoc, ← Real.rpow_sub ha]
  congr 2
  ring

/-- The strict backward scalar coefficient is less than one half. -/
theorem train_backward_coefficient_small (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) (hj : j ≤ -2) :
    p * trainAmplitude p (j + 1) ^ ((p - 1) / 4) < 1 / 2 := by
  have hp : 1 < p := by linarith [hT.1.1]
  have hp₀ := (train_base_pos p P hT).1
  have hz : p ≤ p ^ (-(j + 1)) := by
    calc
      p = p ^ (1 : ℝ) := (Real.rpow_one p).symm
      _ ≤ p ^ ((-(j + 1) : ℤ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hp.le
        (by exact_mod_cast (by omega : (1 : ℤ) ≤ -(j + 1)))
      _ = _ := Real.rpow_intCast _ _
  have hh : 3 ≤ p ^ (-(j + 1)) * ((p - 1) / 4) := by
    calc
      (3 : ℝ) ≤ (9 / 2) * (7 / 8) := by norm_num
      _ ≤ p ^ (-(j + 1)) * ((p - 1) / 4) := by
        apply mul_le_mul (by linarith [hT.1.1, hz]) (by linarith [hT.1.1])
          (by norm_num) (by positivity)
  have hexp : 10 < Real.exp 3 := by
    have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      (10 : ℝ) < (5 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hsmall : Real.exp (-3) < 1 / 10 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp
  unfold trainAmplitude
  rw [← Real.exp_mul]
  have hdec : Real.exp (-(p ^ (-(j + 1))) * ((p - 1) / 4)) ≤ Real.exp (-3) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ 5 * Real.exp (-3) := mul_le_mul (le_of_lt hT.1.2) hdec
      (Real.exp_pos _).le (by norm_num)
    _ < 1 / 2 := by linarith

/-- At the single interface the weight recurrence has its exceptional exponent. -/
theorem train_interface_coefficient_eq (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    p * trainAmplitude p 0 ^ (p - 1) *
      trainWeight p P 0 / trainWeight p P (-1) =
        p * trainAmplitude p 0 ^ (p / 4 - 1) := by
  have hrec := (train_coefficient_recurrences p P hT 1 0).1
  norm_num at hrec
  have ha := (train_amplitude_bounds p P hT 0).1
  rw [trainWeight, if_pos (le_refl (0 : ℤ)), zpow_zero, mul_one,
    trainWeight, if_neg (by norm_num : ¬ (0 : ℤ) ≤ -1), hrec]
  unfold trainTheta
  rw [← Real.rpow_mul ha.le, mul_div_assoc, ← Real.rpow_sub ha]
  congr 2
  ring

/-- The interface coefficient is strictly less than five. -/
theorem train_interface_coefficient_small (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    p * trainAmplitude p 0 ^ (p / 4 - 1) < 5 := by
  have ha := train_amplitude_bounds p P hT 0
  have he := Real.rpow_le_one ha.1.le ha.2 (by linarith [hT.1.1] : 0 ≤ p / 4 - 1)
  calc
    _ ≤ p * 1 := mul_le_mul_of_nonneg_left he (train_base_pos p P hT).1.le
    _ < 5 := by linarith [hT.1.2]

/-- On the forward half-line the coefficient of the ideal transfer is at most five. -/
theorem train_forward_coefficient_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) (hj : 0 ≤ j) :
    p * trainAmplitude p (j + 1) ^ (p - 1) *
      trainWeight p P (j + 1) / trainWeight p P j ≤ 5 := by
  have hη := train_eta_pos p P hT
  have hη' := (train_eta_bounds p P hT).2
  have ha := train_amplitude_bounds p P hT (j + 1)
  have hp := (train_base_pos p P hT).1
  have hpow : trainAmplitude p (j + 1) ^ (p - 1) ≤ 1 :=
    Real.rpow_le_one ha.1.le ha.2 (by linarith [hT.1.1])
  rw [trainWeight, if_pos (by omega : 0 ≤ j + 1),
    trainWeight, if_pos hj, zpow_add₀ hη.ne', zpow_one]
  have he : p * trainAmplitude p (j + 1) ^ (p - 1) *
      (trainEta p P ^ j * trainEta p P) / trainEta p P ^ j =
        p * trainAmplitude p (j + 1) ^ (p - 1) * trainEta p P := by
    field_simp [(zpow_pos hη j).ne']
  rw [he]
  calc
    _ ≤ p * 1 * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_left hpow hp.le) hη'.le hη.le (by positivity)
    _ ≤ 5 := by linarith [hT.1.2]

/-- Every coefficient of the ideal transfer, including its operator norm factor, is bounded. -/
theorem train_ideal_coefficient_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) :
    p * trainAmplitude p (j + 1) ^ (p - 1) *
      trainWeight p P (j + 1) / trainWeight p P j ≤ 5 := by
  by_cases hj : 0 ≤ j
  · exact train_forward_coefficient_bound p P hT j hj
  by_cases hj' : j = -1
  · subst j
    have hj₀ : (-1 : ℤ) + 1 = 0 := by norm_num
    rw [hj₀, train_interface_coefficient_eq p P hT]
    exact (train_interface_coefficient_small p P hT).le
  have h := train_backward_coefficient_small p P hT j (by omega)
  rw [train_backward_coefficient_eq p P hT j (by omega)]
  linarith

/-- The ideal transfer is bounded pointwise by five times the correction norm. -/
theorem train_ideal_value_norm_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (q : ErrorSpace) (a : ℤ × E3) :
    ‖idealValue p P hT q a‖ ≤ 5 * ‖q‖ := by
  have h := train_coefficients_positive p P hT 1 zero_lt_one
  have ha := (h (a.1 + 1)).1
  have hw := (h (a.1 + 1)).2.1
  have hw' := (h a.1).2.1
  have hs : ‖relativeCoreOperator p P hT.2.2 (errorSlice q (a.1 + 1)) a.2‖ ≤
      p * ‖q‖ := by
    calc
      _ ≤ ‖relativeCoreOperator p P hT.2.2 (errorSlice q (a.1 + 1))‖ :=
        BoundedContinuousFunction.norm_coe_le_norm _ _
      _ ≤ ‖relativeCoreOperator p P hT.2.2‖ * ‖errorSlice q (a.1 + 1)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ p * ‖q‖ := by
        rw [relativeCoreOperator_norm p P hT.2.2]
        exact mul_le_mul_of_nonneg_left (error_slice_norm_le q _) (train_base_pos p P hT).1.le
  unfold idealValue
  rw [norm_mul, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
    Real.norm_of_nonneg (div_nonneg hw.le hw'.le)]
  calc
    _ ≤ trainAmplitude p (a.1 + 1) ^ (p - 1) *
        (trainWeight p P (a.1 + 1) / trainWeight p P a.1) * (p * ‖q‖) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (p * trainAmplitude p (a.1 + 1) ^ (p - 1) *
        trainWeight p P (a.1 + 1) / trainWeight p P a.1) * ‖q‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (train_ideal_coefficient_bound p P hT a.1)
      (norm_nonneg _)

/-- The ideal transfer has continuous values on the product domain. -/
theorem ideal_value_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (q : ErrorSpace) :
    Continuous (idealValue p P hT q) := by
  apply train_continuous_of_slices
  intro j
  let c : ℝ := trainAmplitude p (j + 1) ^ (p - 1) *
    (trainWeight p P (j + 1) / trainWeight p P j)
  change Continuous (fun z : E3 =>
    c * relativeCoreOperator p P hT.2.2 (errorSlice q (j + 1)) z)
  exact (continuous_const : Continuous (fun _ : E3 => c)).mul
    (relativeCoreOperator p P hT.2.2 (errorSlice q (j + 1))).continuous

/-- The ideal transfer has bounded values on the product domain. -/
theorem ideal_value_bounded (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (q : ErrorSpace) :
    ∃ C : ℝ, ∀ x y : ℤ × E3,
      dist (idealValue p P hT q x) (idealValue p P hT q y) ≤ C := by
  exact ⟨2 * (5 * ‖q‖),
    BoundedContinuousFunction.dist_le_two_norm' (train_ideal_value_norm_bound p P hT q)⟩

/-- The ideal transfer as a bounded continuous correction sequence. -/
def idealAction (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (q : ErrorSpace) : ErrorSpace where
  toFun := idealValue p P hT q
  continuous_toFun := ideal_value_continuous p P hT q
  map_bounded' := ideal_value_bounded p P hT q

/-- The ideal transfer preserves addition. -/
theorem ideal_action_add (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (q r : ErrorSpace) :
    idealAction p P hT (q + r) = idealAction p P hT q + idealAction p P hT r := by
  apply BoundedContinuousFunction.ext
  rintro ⟨j, z⟩
  change idealValue p P hT (q + r) (j, z) =
    idealValue p P hT q (j, z) + idealValue p P hT r (j, z)
  simp only [idealValue, error_slice_add, map_add, BoundedContinuousFunction.add_apply]
  ring

/-- The ideal transfer preserves scalar multiplication. -/
theorem ideal_action_smul (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (c : ℝ) (q : ErrorSpace) :
    idealAction p P hT (c • q) = c • idealAction p P hT q := by
  apply BoundedContinuousFunction.ext
  rintro ⟨j, z⟩
  change idealValue p P hT (c • q) (j, z) = c * idealValue p P hT q (j, z)
  simp only [idealValue, error_slice_smul, map_smul, BoundedContinuousFunction.smul_apply,
    smul_eq_mul]
  ring

/-- The ideal transfer is continuous in the correction norm. -/
theorem ideal_action_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    Continuous (idealAction p P hT) := by
  let L : ErrorSpace →ₗ[ℝ] ErrorSpace :=
    { toFun := idealAction p P hT
      map_add' := ideal_action_add p P hT
      map_smul' := ideal_action_smul p P hT }
  have hL (q : ErrorSpace) : ‖L q‖ ≤ 5 * ‖q‖ := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    exact train_ideal_value_norm_bound p P hT q
  exact (L.mkContinuous 5 hL).continuous

/-- The ideal bounded linear transfer, independent of the physical scale. -/
def idealOperator (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) : ErrorSpace →L[ℝ] ErrorSpace where
  toLinearMap :=
    { toFun := idealAction p P hT
      map_add' := ideal_action_add p P hT
      map_smul' := ideal_action_smul p P hT }
  cont := ideal_action_continuous p P hT

/-- Physical decoding identifies the ideal linearized packet transfer. -/
theorem ideal_operator_physical (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε)
    (q : ErrorSpace) (i : ℤ) (x : E3) :
    errorComponent p P ε (idealOperator p P hT q) (i - 1) x =
      p * shiftedNewton (fun y =>
        trainPacket p P ε i y ^ (p - 1) * errorComponent p P ε q i y) x := by
  let j := i - 1
  let z := trainNormalize P ε j x
  let a := trainScale P ε i
  let A := trainAmplitude p i
  let w := trainWeight p P i
  let W := trainWeight p P j
  let f := relativeProfileSource p P (errorSlice q i)
  let N := newton f (P.ratio • z)
  have ha : 0 < a := (train_coefficients_positive p P hT ε hε i).2.2
  have hA : 0 < A := (train_amplitude_bounds p P hT i).1
  have hW : 0 < W := (train_coefficients_positive p P hT ε hε j).2.1
  have hV := hT.2.2.positive z
  have hi : j + 1 = i := by dsimp [j]; omega
  have hf (y : E3) : trainPacket p P ε i y ^ (p - 1) *
        errorComponent p P ε q i y =
      (A ^ (p - 1) * w) * (a ^ (-alpha p * p) * f (trainNormalize P ε i y)) := by
    have hcore := train_core_pos p P hT ε hε i y
    unfold trainPacket errorComponent
    change (A * trainCore p P ε i y) ^ (p - 1) *
      (w * trainCore p P ε i y * q (i, trainNormalize P ε i y)) = _
    rw [Real.mul_rpow hA.le hcore.le]
    have he : trainCore p P ε i y ^ (p - 1) * trainCore p P ε i y =
        trainCore p P ε i y ^ p := by
      rw [← Real.rpow_add_one hcore.ne', sub_add_cancel]
    calc
      _ = (A ^ (p - 1) * w) * ((trainCore p P ε i y ^ (p - 1) *
        trainCore p P ε i y) * q (i, trainNormalize P ε i y)) := by ring
      _ = _ := by
        rw [he]
        unfold trainCore
        rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (hT.2.2.positive _).le,
          ← Real.rpow_mul ha.le]
        dsimp [f, relativeProfileSource, errorSlice, a]
        ring
  have hpot : shiftedNewton (fun y => trainPacket p P ε i y ^ (p - 1) *
      errorComponent p P ε q i y) x = (A ^ (p - 1) * w) * (a ^ (-alpha p) * N) := by
    simp_rw [hf]
    unfold shiftedNewton
    rw [coreSplitting_newton_const_mul]
    change _ * shiftedNewton (fun y => a ^ (-alpha p * p) *
      f (trainNormalize P ε i y)) x = _
    rw [train_scaled_source_potential p P hT ε hε i x f
      (relativeProfileSource_continuous p P hT.2.2 (errorSlice q i))
      (relativeProfileSource_integrable p P hT.2.2 (errorSlice q i))]
  rw [hpot]
  change W * trainCore p P ε j x *
      (trainAmplitude p (j + 1) ^ (p - 1) *
        (trainWeight p P (j + 1) / W) *
        relativeCoreOperator p P hT.2.2 (errorSlice q (j + 1)) z) = _
  rw [hi]
  change W * (trainScale P ε j ^ (-alpha p) * profileValue P z) *
      (A ^ (p - 1) * (w / W) * relativeCoreValue p P (errorSlice q i) z) = _
  rw [relativeCoreValue_eq p P hT.2.2]
  change W * (trainScale P ε j ^ (-alpha p) * profileValue P z) *
      (A ^ (p - 1) * (w / W) * (p * P.ratio ^ alpha p * N / profileValue P z)) = _
  calc
    _ = (trainScale P ε j ^ (-alpha p) * P.ratio ^ alpha p) *
        (p * A ^ (p - 1) * w * N) := by
      field_simp [hW.ne', hV.ne']
    _ = _ := by
      change (trainScale P ε (i - 1) ^ (-alpha p) * P.ratio ^ alpha p) *
        (p * A ^ (p - 1) * w * N) = _
      rw [train_scale_dilation_cancel p P hT ε hε i]
      dsimp [a]
      ring

/-- The scalar amplitude phase at the normalized zeroth component. -/
def amplitudePhase (ell : Core →L[ℝ] ℝ) : ErrorSpace →L[ℝ] ℝ :=
  ell.comp (errorSliceMap 0)

/-- The linear amplitude phase constraint. -/
def phaseSubspace (ell : Core →L[ℝ] ℝ) : Submodule ℝ ErrorSpace :=
  (amplitudePhase ell).ker

/-- The amplitude phase constraint is closed. -/
theorem phase_subspace_closed (ell : Core →L[ℝ] ℝ) :
    IsClosed (phaseSubspace ell : Set ErrorSpace) := by
  exact (amplitudePhase ell).isClosed_ker

/-- The amplitude phase subspace is complete in its inherited norm. -/
theorem phase_subspace_complete (ell : Core →L[ℝ] ℝ) :
    CompleteSpace (phaseSubspace ell) := by
  exact (phase_subspace_closed ell).completeSpace_coe

/-- The forward contribution to the explicit bilateral inverse estimate. -/
def forwardInverseBound (p : ℝ) (P : ProfileData)
    (ell : Core →L[ℝ] ℝ) (K : ℝ) : ℝ :=
  (trainAmplitude p 0)⁻¹ *
    (‖ell‖ / (p * trainEta p P - 1) + K / (1 - trainEta p P))

/-- The explicit bilateral inverse bound with the amplitude phase fixed. -/
def trainInverseBound (p : ℝ) (P : ProfileData)
    (ell : Core →L[ℝ] ℝ) (K : ℝ) : ℝ :=
  3 + 5 * forwardInverseBound p P ell K

/-- The explicit bilateral inverse estimate is at least one. -/
theorem train_inverse_bound_ge_one (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) :
    1 ≤ trainInverseBound p P ell K := by
  have hη := train_eta_pos p P hT
  have hη' := (train_eta_bounds p P hT).2
  have hp := (train_base_pos p P hT).1
  have hpη : 1 / p < trainEta p P :=
    (le_max_left _ _).trans_lt (train_eta_bounds p P hT).1
  have hden : 0 < p * trainEta p P - 1 := by
    have h := (div_lt_iff₀ hp).1 hpη
    linarith only [h, mul_comm p (trainEta p P)]
  have hK₀ : 0 ≤ K := by linarith [hK.bound_one]
  have ha := (train_amplitude_bounds p P hT 0).1
  have hF : 0 ≤ forwardInverseBound p P ell K := by
    unfold forwardInverseBound
    exact mul_nonneg (inv_nonneg.mpr ha.le)
      (add_nonneg (div_nonneg (norm_nonneg ell) hden.le)
        (div_nonneg hK₀ (sub_pos.mpr hη').le))
  unfold trainInverseBound
  linarith only [hF]

/-- The range, inverse identities, and norm bound of a phased bilateral inverse. -/
def HasTrainInverse (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ell : Core →L[ℝ] ℝ) (R : ErrorSpace →L[ℝ] ErrorSpace) (M : ℝ) : Prop :=
  (∀ f : ErrorSpace, amplitudePhase ell (R f) = 0) ∧
    ((ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT).comp R =
      ContinuousLinearMap.id ℝ ErrorSpace) ∧
    (∀ q : ErrorSpace, amplitudePhase ell q = 0 →
      R ((ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT) q) = q) ∧
    ‖R‖ ≤ M

/-- The forward scalar recurrence has the prescribed weighted bound. -/
theorem train_forward_amplitude_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (G : ℝ) (hG : 0 ≤ G)
    (g : ℕ → ℝ) (hg : ∀ i : ℕ, |g i| ≤ G * trainEta p P ^ i) (j : ℕ) :
    |-(∑ i ∈ Finset.range j, g i / p ^ (j - i))| ≤
      G / (p * trainEta p P - 1) * trainEta p P ^ j := by
  have hp := (train_base_pos p P hT).1
  have he := train_eta_pos p P hT
  have hh : 1 / p < trainEta p P :=
    (le_max_left _ _).trans_lt (train_eta_bounds p P hT).1
  have hd : 0 < p * trainEta p P - 1 := by
    have h := (div_lt_iff₀ hp).1 hh
    linarith only [h, mul_comm p (trainEta p P)]
  let S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, g i / p ^ (n - i)
  have hs (n : ℕ) : S (n + 1) = (S n + g n) / p := by
    unfold S
    have hn : n + 1 - n = 1 := by omega
    rw [Finset.sum_range_succ, hn, pow_one, add_div]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he' : n + 1 - i = (n - i) + 1 := by omega
    rw [he', pow_succ, div_div]
  change |-S j| ≤ _
  rw [abs_neg]
  induction j with
  | zero =>
      simp only [S, Finset.range_zero, Finset.sum_empty, abs_zero, pow_zero, mul_one]
      exact div_nonneg hG hd.le
  | succ n ih =>
      rw [hs, abs_div, abs_of_pos hp]
      apply (div_le_iff₀ hp).2
      calc
        |S n + g n| ≤ |S n| + |g n| := abs_add_le _ _
        _ ≤ G / (p * trainEta p P - 1) * trainEta p P ^ n +
            G * trainEta p P ^ n := add_le_add ih (hg n)
        _ = G / (p * trainEta p P - 1) * trainEta p P ^ (n + 1) * p := by
          rw [pow_succ]
          field_simp [hd.ne']; ring

/-- One term of the complementary future series in relative core coordinates. -/
def forwardComplementTerm (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ell : Core →L[ℝ] ℝ) (f : ErrorSpace) (j m : ℕ) : Core :=
  ((relativeCoreOperator p P hT.2.2) ^ m).comp
    (ContinuousLinearMap.id ℝ Core - amplitudeProjection ell)
    ((trainWeight p P ((j + m : ℕ) : ℤ) /
      trainAmplitude p ((j + m : ℕ) : ℤ)) • errorSlice f ((j + m : ℕ) : ℤ))

/-- The complementary solution obtained by summing its future transfer series. -/
def forwardComplementValue (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ell : Core →L[ℝ] ℝ) (f : ErrorSpace) (j : ℕ) : Core :=
  ∑' m : ℕ, forwardComplementTerm p P hT ell f j m

/-- An individual complementary term has a geometric majorant independent of the future index. -/
theorem forward_complement_term_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (j m : ℕ) :
    ‖forwardComplementTerm p P hT ell f j m‖ ≤
      (K * (trainAmplitude p 0)⁻¹ * ‖f‖ * trainEta p P ^ j) * trainEta p P ^ m := by
  have ha := (train_amplitude_bounds p P hT ((j + m : ℕ) : ℤ)).1
  have ha₀ := (train_amplitude_bounds p P hT 0).1
  have hη := train_eta_pos p P hT
  have hA := train_amplitude_ge_zero_index p P hT ((j + m : ℕ) : ℤ) (by positivity)
  have hk : 0 ≤ K := by linarith [hK.bound_one]
  have hInv : (trainAmplitude p ((j + m : ℕ) : ℤ))⁻¹ ≤ (trainAmplitude p 0)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le ha₀ hA
  unfold forwardComplementTerm
  calc
    _ ≤ K * ‖(trainWeight p P ((j + m : ℕ) : ℤ) /
        trainAmplitude p ((j + m : ℕ) : ℤ)) • errorSlice f ((j + m : ℕ) : ℤ)‖ :=
      ContinuousLinearMap.le_of_opNorm_le _ (hK.powers m) _
    _ = K * (trainEta p P ^ (j + m) *
        (trainAmplitude p ((j + m : ℕ) : ℤ))⁻¹ * ‖errorSlice f ((j + m : ℕ) : ℤ)‖) := by
      rw [norm_smul, train_weight_nat, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      ring
    _ ≤ K * (trainEta p P ^ (j + m) * (trainAmplitude p 0)⁻¹ * ‖f‖) := by
      gcongr
      exact error_slice_norm_le f _
    _ = _ := by rw [pow_add]; ring

/-- The complementary future series is absolutely summable in the core Banach space. -/
theorem forward_complement_summable (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (j : ℕ) :
    Summable (fun m : ℕ => ‖forwardComplementTerm p P hT ell f j m‖) ∧
    Summable (forwardComplementTerm p P hT ell f j) := by
  have hη := train_eta_pos p P hT
  have hs := (summable_geometric_of_lt_one hη.le (train_eta_bounds p P hT).2).mul_left
    (K * (trainAmplitude p 0)⁻¹ * ‖f‖ * trainEta p P ^ j)
  have hnorm : Summable (fun m : ℕ => ‖forwardComplementTerm p P hT ell f j m‖) := by
    apply hs.of_norm_bounded
    intro m
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact forward_complement_term_bound p P hT ell K hK f j m
  exact ⟨hnorm, hnorm.of_norm⟩

/-- The complementary future series solves the forward inhomogeneous recurrence. -/
theorem forward_complement_recurrence (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (j : ℕ) :
    forwardComplementValue p P hT ell f j -
        relativeCoreOperator p P hT.2.2
          (forwardComplementValue p P hT ell f (j + 1)) =
      (ContinuousLinearMap.id ℝ Core - amplitudeProjection ell)
        ((trainWeight p P (j : ℤ) / trainAmplitude p (j : ℤ)) •
          errorSlice f (j : ℤ)) := by
  let A := relativeCoreOperator p P hT.2.2
  let B := ContinuousLinearMap.id ℝ Core - amplitudeProjection ell
  let u : ℕ → Core := fun n =>
    (trainWeight p P (n : ℤ) / trainAmplitude p (n : ℤ)) • errorSlice f (n : ℤ)
  let T := forwardComplementTerm p P hT ell f
  have hs : Summable (T j) := (forward_complement_summable p P hT ell K hK f j).2
  have hs' : Summable (T (j + 1)) :=
    (forward_complement_summable p P hT ell K hK f (j + 1)).2
  have he (m : ℕ) : T j (m + 1) = A (T (j + 1) m) := by
    have hm : j + (m + 1) = j + 1 + m := by omega
    change (A ^ (m + 1)).comp B (u (j + (m + 1))) =
      A ((A ^ m).comp B (u (j + 1 + m)))
    rw [hm, pow_succ']; rfl
  change (∑' m, T j m) - A (∑' m, T (j + 1) m) = B (u j)
  rw [A.map_tsum hs']
  have ht : (∑' m, A (T (j + 1) m)) = ∑' m, T j (m + 1) :=
    tsum_congr fun m => (he m).symm
  rw [ht]
  have htail : T j 0 + (∑' m : ℕ, T j (m + 1)) = ∑' m : ℕ, T j m := by
    have hh := hs.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at hh
    exact hh
  calc
    _ = T j 0 := by rw [← htail, add_sub_cancel_right]
    _ = B (u j) := by
      change (A ^ (0 : ℕ)).comp B (u (j + 0)) = B (u j)
      simp

/-- The complementary future series has zero amplitude coordinate. -/
theorem forward_complement_phase (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (j : ℕ) :
    ell (forwardComplementValue p P hT ell f j) = 0 := by
  have hs := (forward_complement_summable p P hT ell K hK f j).2
  unfold forwardComplementValue
  rw [ell.map_tsum hs]
  have hpow (m : ℕ) (v : Core) :
      ell (((relativeCoreOperator p P hT.2.2) ^ m) v) = p ^ m * ell v := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, hK.amplitude_eigen, ih, pow_succ']
        ring
  have hproj (v : Core) :
      ell ((ContinuousLinearMap.id ℝ Core - amplitudeProjection ell) v) = 0 := by
    change ell (v - ell v • (1 : Core)) = 0
    rw [map_sub, map_smul, smul_eq_mul, hK.amplitude_one, mul_one, sub_self]
  have hzero (m : ℕ) : ell (forwardComplementTerm p P hT ell f j m) = 0 := by
    unfold forwardComplementTerm
    rw [ContinuousLinearMap.comp_apply, hpow, hproj, mul_zero]
  simp_rw [hzero]
  simp

/-- The complementary future series obeys its geometric weighted norm estimate. -/
theorem forward_complement_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (j : ℕ) :
    ‖forwardComplementValue p P hT ell f j‖ ≤
      K * (trainAmplitude p 0)⁻¹ * ‖f‖ * trainEta p P ^ j /
        (1 - trainEta p P) := by
  have hη := train_eta_pos p P hT
  have hs := forward_complement_summable p P hT ell K hK f j
  have hm := (summable_geometric_of_lt_one hη.le (train_eta_bounds p P hT).2).mul_left
    (K * (trainAmplitude p 0)⁻¹ * ‖f‖ * trainEta p P ^ j)
  unfold forwardComplementValue
  calc
    _ ≤ ∑' m, ‖forwardComplementTerm p P hT ell f j m‖ :=
      norm_tsum_le_tsum_norm hs.1
    _ ≤ ∑' m : ℕ,
        (K * (trainAmplitude p 0)⁻¹ * ‖f‖ * trainEta p P ^ j) * trainEta p P ^ m :=
      Summable.tsum_le_tsum (forward_complement_term_bound p P hT ell K hK f j)
        hs.1 hm
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hη.le (train_eta_bounds p P hT).2]
      rfl

/-- Every strictly backward weighted transfer step is a contraction. -/
theorem train_backward_transfer_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) (hj : j ≤ -2) :
    p * trainAmplitude p (j + 1) ^ (p - 1) *
      trainWeight p P (j + 1) / trainWeight p P j =
        p * trainAmplitude p (j + 1) ^ ((p - 1) / 4) ∧
    p * trainAmplitude p (j + 1) ^ ((p - 1) / 4) < 1 / 2 := by
  exact ⟨train_backward_coefficient_eq p P hT j hj,
    train_backward_coefficient_small p P hT j hj⟩

/-- The single interface step has a uniformly bounded weighted transfer. -/
theorem train_interface_transfer_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    p * trainAmplitude p 0 ^ (p - 1) *
      trainWeight p P 0 / trainWeight p P (-1) =
        p * trainAmplitude p 0 ^ (p / 4 - 1) ∧
    p * trainAmplitude p 0 ^ (p / 4 - 1) < 5 := by
  exact ⟨train_interface_coefficient_eq p P hT,
    train_interface_coefficient_small p P hT⟩

/-- The scalar converting weighted slices to amplitude-relative slices. -/
def trainRelativeWeight (p : ℝ) (P : ProfileData) (j : ℤ) : ℝ :=
  trainWeight p P j / trainAmplitude p j

/-- The scalar multiplying the relative core operator in the weighted recurrence. -/
def trainTransferCoefficient (p : ℝ) (P : ProfileData) (j : ℤ) : ℝ :=
  trainAmplitude p (j + 1) ^ (p - 1) *
    (trainWeight p P (j + 1) / trainWeight p P j)

/-- The amplitude-relative weight is strictly positive. -/
theorem train_relative_weight_pos (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) :
    0 < trainRelativeWeight p P j := by
  obtain ⟨ha, hw, _⟩ := train_coefficients_positive p P hT 1 zero_lt_one j
  exact div_pos hw ha

/-- The relative weights cancel the scalar in the ideal recurrence. -/
theorem train_relative_weight_step (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) :
    trainRelativeWeight p P j * trainTransferCoefficient p P j =
      trainRelativeWeight p P (j + 1) := by
  have ha := (train_amplitude_bounds p P hT (j + 1)).1
  have hw := (train_coefficients_positive p P hT 1 zero_lt_one j).2.1
  have hr := (train_coefficient_recurrences p P hT 1 (j + 1)).1
  have hj : j + 1 - 1 = j := by omega
  rw [hj] at hr
  have he : trainAmplitude p j =
      trainAmplitude p (j + 1) ^ (p - 1) * trainAmplitude p (j + 1) := by
    rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
    exact hr
  unfold trainRelativeWeight trainTransferCoefficient
  rw [he]
  field_simp [ha.ne', hw.ne', (Real.rpow_pos_of_pos ha (p - 1)).ne']

/-- Restriction of the ideal operator to a slice gives one scalar transfer step. -/
theorem train_ideal_slice (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (q : ErrorSpace) (j : ℤ) :
    errorSlice (idealOperator p P hT q) j =
      trainTransferCoefficient p P j •
        relativeCoreOperator p P hT.2.2 (errorSlice q (j + 1)) := by
  apply BoundedContinuousFunction.ext
  intro z
  rfl

/-- The amplitude-relative form of the inhomogeneous ideal recurrence. -/
theorem train_relative_equation_iff (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (q f : ErrorSpace) :
    (ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT) q = f ↔
      ∀ j : ℤ,
        trainRelativeWeight p P j • errorSlice q j -
          relativeCoreOperator p P hT.2.2
            (trainRelativeWeight p P (j + 1) • errorSlice q (j + 1)) =
          trainRelativeWeight p P j • errorSlice f j := by
  let L := ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT
  have he (j : ℤ) :
      trainRelativeWeight p P j • errorSlice (L q) j =
        trainRelativeWeight p P j • errorSlice q j -
          relativeCoreOperator p P hT.2.2
            (trainRelativeWeight p P (j + 1) • errorSlice q (j + 1)) := by
    have hs : errorSlice (L q) j =
        errorSlice q j - errorSlice (idealOperator p P hT q) j := by
      apply BoundedContinuousFunction.ext
      intro z
      rfl
    rw [hs, train_ideal_slice p P hT q j, smul_sub, smul_smul,
      train_relative_weight_step p P hT j, map_smul]
  change L q = f ↔ _
  constructor
  · intro h j
    rw [← he, h]
  · intro h
    apply BoundedContinuousFunction.ext
    rintro ⟨j, z⟩
    have hs := (he j).trans (h j)
    have hv := congrArg (fun v : Core => v z) hs
    change trainRelativeWeight p P j * L q (j, z) =
      trainRelativeWeight p P j * f (j, z) at hv
    exact mul_left_cancel₀ (train_relative_weight_pos p P hT j).ne' hv

/-- The complementary projection commutes with the relative core operator. -/
theorem train_complement_commutes (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (v : Core) :
    (ContinuousLinearMap.id ℝ Core - amplitudeProjection ell)
        (relativeCoreOperator p P hT.2.2 v) =
      relativeCoreOperator p P hT.2.2
        ((ContinuousLinearMap.id ℝ Core - amplitudeProjection ell) v) := by
  let A := relativeCoreOperator p P hT.2.2
  change A v - ell (A v) • (1 : Core) = A (v - ell v • (1 : Core))
  rw [map_sub, map_smul, hK.amplitude_eigen, relativeCoreOperator_one, smul_smul, mul_comm p]

/-- A forward amplitude-relative slice decays at the prescribed geometric rate. -/
theorem train_relative_slice_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (q : ErrorSpace) (n : ℕ) :
    ‖trainRelativeWeight p P (n : ℤ) • errorSlice q (n : ℤ)‖ ≤
      (trainAmplitude p 0)⁻¹ * ‖q‖ * trainEta p P ^ n := by
  have ha := (train_amplitude_bounds p P hT 0).1
  have hle := train_amplitude_ge_zero_index p P hT (n : ℤ) (by positivity)
  have hinv : (trainAmplitude p (n : ℤ))⁻¹ ≤ (trainAmplitude p 0)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le ha hle
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (train_relative_weight_pos p P hT _)]
  unfold trainRelativeWeight
  rw [train_weight_nat, div_eq_mul_inv]
  calc
    _ ≤ (trainEta p P ^ n * (trainAmplitude p 0)⁻¹) * ‖q‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv
        (pow_nonneg (train_eta_pos p P hT).le _))
        (error_slice_norm_le q _) (norm_nonneg _)
        (mul_nonneg (pow_nonneg (train_eta_pos p P hT).le n) (inv_nonneg.mpr ha.le))
    _ = _ := by ring

/-- The homogeneous forward recurrence has no nonzero complementary component. -/
theorem train_homogeneous_complement_zero (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (q : ErrorSpace)
    (h : (ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT) q = 0)
    (n : ℕ) :
    (ContinuousLinearMap.id ℝ Core - amplitudeProjection ell)
      (trainRelativeWeight p P (n : ℤ) • errorSlice q (n : ℤ)) = 0 := by
  let A := relativeCoreOperator p P hT.2.2
  let B := ContinuousLinearMap.id ℝ Core - amplitudeProjection ell
  let v : ℤ → Core := fun j => trainRelativeWeight p P j • errorSlice q j
  have hv (j : ℤ) : v j = A (v (j + 1)) := by
    have hh := (train_relative_equation_iff p P hT q 0).mp h j
    have hz : errorSlice (0 : ErrorSpace) j = 0 := by
      apply BoundedContinuousFunction.ext
      intro z
      rfl
    rw [hz, smul_zero] at hh
    exact sub_eq_zero.mp hh
  have hiter (m : ℕ) : B (v (n : ℤ)) =
      (A ^ m).comp B (v ((n + m : ℕ) : ℤ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
        have he : ((n + m : ℕ) : ℤ) + 1 = ((n + (m + 1) : ℕ) : ℤ) := by omega
        have hstep := hv ((n + m : ℕ) : ℤ)
        rw [he] at hstep
        calc
          _ = (A ^ m).comp B (v ((n + m : ℕ) : ℤ)) := ih
          _ = (A ^ m) (B (A (v ((n + (m + 1) : ℕ) : ℤ)))) :=
            congrArg ((A ^ m).comp B) hstep
          _ = _ := by
            change (A ^ m) (B (A (v ((n + (m + 1) : ℕ) : ℤ)))) =
              (A ^ (m + 1)) (B (v ((n + (m + 1) : ℕ) : ℤ)))
            have hcomm := train_complement_commutes p P hT ell K hK
              (v ((n + (m + 1) : ℕ) : ℤ))
            change B (A (v ((n + (m + 1) : ℕ) : ℤ))) =
              A (B (v ((n + (m + 1) : ℕ) : ℤ))) at hcomm
            rw [hcomm, pow_succ, mul_apply_eq_comp]
  let C := K * (trainAmplitude p 0)⁻¹ * ‖q‖ * trainEta p P ^ n
  have hb (m : ℕ) : ‖B (v (n : ℤ))‖ ≤ C * trainEta p P ^ m := by
    rw [hiter m]
    calc
      _ ≤ K * ‖v ((n + m : ℕ) : ℤ)‖ :=
        ContinuousLinearMap.le_of_opNorm_le _ (hK.powers m) _
      _ ≤ K * ((trainAmplitude p 0)⁻¹ * ‖q‖ * trainEta p P ^ (n + m)) :=
        mul_le_mul_of_nonneg_left (train_relative_slice_bound p P hT q (n + m))
          (by linarith [hK.bound_one])
      _ = _ := by rw [pow_add]; dsimp [C]; ring
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (train_eta_pos p P hT).le (train_eta_bounds p P hT).2).const_mul C
  have hle : ‖B (v (n : ℤ))‖ ≤ C * 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb
  rw [mul_zero] at hle
  exact norm_le_zero_iff.mp hle

/-- Multiplying the next inverse integer power by p gives the current one. -/
theorem train_inverse_power_step (p : ℝ) (hp : 0 < p) (j : ℤ) :
    p ^ (-j) = p * p ^ (-(j + 1)) := by
  have he : -j = -(j + 1) + 1 := by omega
  calc
    _ = p ^ (-(j + 1) + 1) := congrArg (fun i : ℤ => p ^ i) he
    _ = _ := by rw [zpow_add₀ hp.ne', zpow_one]; ring

/-- All bounded homogeneous solutions have precisely the amplitude-relative scalar form. -/
theorem train_homogeneous_slice_form (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (q : ErrorSpace)
    (h : (ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT) q = 0) :
    ∃ c : ℝ, ∀ j : ℤ, trainRelativeWeight p P j • errorSlice q j =
      (c * p ^ (-j)) • (1 : Core) := by
  let A := relativeCoreOperator p P hT.2.2
  let v : ℤ → Core := fun j => trainRelativeWeight p P j • errorSlice q j
  let c := ell (v 0)
  have hp := (train_base_pos p P hT).1
  have hv (j : ℤ) : v j = A (v (j + 1)) := by
    have hh := (train_relative_equation_iff p P hT q 0).mp h j
    have hz : errorSlice (0 : ErrorSpace) j = 0 := by
      apply BoundedContinuousFunction.ext
      intro z
      rfl
    rw [hz, smul_zero] at hh
    exact sub_eq_zero.mp hh
  have hs (n : ℕ) : v (n : ℤ) = ell (v (n : ℤ)) • (1 : Core) := by
    have hh := train_homogeneous_complement_zero p P hT ell K hK q h n
    change v (n : ℤ) - ell (v (n : ℤ)) • (1 : Core) = 0 at hh
    exact sub_eq_zero.mp hh
  have hscalar (n : ℕ) : ell (v (n : ℤ)) = c * p ^ (-(n : ℤ)) := by
    induction n with
    | zero => simp [c]
    | succ n ih =>
        have he : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
        have hh : ell (v (n : ℤ)) = p * ell (v ((n : ℤ) + 1)) := by
          calc
            _ = ell (A (v ((n : ℤ) + 1))) := congrArg ell (hv (n : ℤ))
            _ = _ := hK.amplitude_eigen _
        rw [he]
        apply mul_left_cancel₀ hp.ne'
        rw [← hh, ih, train_inverse_power_step p hp (n : ℤ)]
        ring
  have hpos (n : ℕ) : v (n : ℤ) = (c * p ^ (-(n : ℤ))) • (1 : Core) := by
    rw [hs n, hscalar n]
  have hneg (n : ℕ) : v (-(n : ℤ)) = (c * p ^ (-(-(n : ℤ)))) • (1 : Core) := by
    induction n with
    | zero => exact hpos 0
    | succ n ih =>
        have he : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
        rw [hv (-((n + 1 : ℕ) : ℤ)), he, ih, map_smul, relativeCoreOperator_one,
          smul_smul, train_inverse_power_step p hp (-((n + 1 : ℕ) : ℤ)), he]
        congr 1
        ring
  refine ⟨c, ?_⟩
  intro j
  change v j = _
  cases j with
  | ofNat n => exact hpos n
  | negSucc n =>
      have he : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      rw [he]
      exact hneg (n + 1)

/-- The geometric forward amplitude denominator is strictly positive. -/
theorem train_forward_denominator_pos (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) : 0 < p * trainEta p P - 1 := by
  have hp := (train_base_pos p P hT).1
  have he : 1 / p < trainEta p P :=
    (le_max_left _ _).trans_lt (train_eta_bounds p P hT).1
  have h := (div_lt_iff₀ hp).1 he
  linarith only [h, mul_comm p (trainEta p P)]

/-- The forward inverse constant is nonnegative. -/
theorem train_forward_inverse_nonneg (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) :
    0 ≤ forwardInverseBound p P ell K := by
  unfold forwardInverseBound
  exact mul_nonneg (inv_nonneg.mpr (train_amplitude_bounds p P hT 0).1.le)
    (add_nonneg (div_nonneg (norm_nonneg ell) (train_forward_denominator_pos p P hT).le)
      (div_nonneg (zero_le_one.trans hK.bound_one)
        (sub_pos.mpr (train_eta_bounds p P hT).2).le))

/-- The forward scalar solution with zero initial amplitude. -/
def trainForwardScalar (p : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  -(∑ i ∈ Finset.range n, g i / p ^ (n - i))

/-- The finite scalar sum satisfies the inhomogeneous amplitude recurrence. -/
theorem train_forward_scalar_step (p : ℝ) (hp : 0 < p) (g : ℕ → ℝ) (n : ℕ) :
    trainForwardScalar p g n - p * trainForwardScalar p g (n + 1) = g n := by
  let S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, g i / p ^ (n - i)
  have hs : S (n + 1) = (S n + g n) / p := by
    unfold S
    have hn : n + 1 - n = 1 := by omega
    rw [Finset.sum_range_succ, hn, pow_one, add_div]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he : n + 1 - i = (n - i) + 1 := by omega
    rw [he, pow_succ, div_div]
  change -S n - p * (-S (n + 1)) = g n
  rw [hs]
  field_simp [hp.ne']; ring

/-- The forcing in amplitude-relative coordinates on the forward half-line. -/
def trainForwardForcing (p : ℝ) (P : ProfileData) (f : ErrorSpace) (n : ℕ) : Core :=
  trainRelativeWeight p P (n : ℤ) • errorSlice f (n : ℤ)

/-- The forward relative solution is the sum of the scalar and complementary solutions. -/
def trainForwardRelative (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ell : Core →L[ℝ] ℝ) (f : ErrorSpace) (n : ℕ) : Core :=
  trainForwardScalar p (fun j => ell (trainForwardForcing p P f j)) n • (1 : Core) +
    forwardComplementValue p P hT ell f n

/-- The forward relative solution has zero initial amplitude. -/
theorem train_forward_relative_phase (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) :
    ell (trainForwardRelative p P hT ell f 0) = 0 := by
  unfold trainForwardRelative
  rw [map_add, forward_complement_phase p P hT ell K hK f 0]
  simp [trainForwardScalar]

/-- The relative forward recurrence follows by adding the two complementary equations. -/
theorem train_forward_relative_step (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (n : ℕ) :
    trainForwardRelative p P hT ell f n -
      relativeCoreOperator p P hT.2.2 (trainForwardRelative p P hT ell f (n + 1)) =
        trainForwardForcing p P f n := by
  let A := relativeCoreOperator p P hT.2.2
  let u := trainForwardForcing p P f
  let s := trainForwardScalar p (fun j => ell (u j))
  let b := forwardComplementValue p P hT ell f
  have hs : s n - p * s (n + 1) = ell (u n) :=
    train_forward_scalar_step p (train_base_pos p P hT).1 _ n
  have hb : b n - A (b (n + 1)) = u n - ell (u n) • (1 : Core) :=
    forward_complement_recurrence p P hT ell K hK f n
  change (s n • (1 : Core) + b n) - A (s (n + 1) • (1 : Core) + b (n + 1)) = u n
  have hA : A (1 : Core) = p • (1 : Core) := relativeCoreOperator_one p P hT.2.2
  rw [map_add, map_smul, hA, smul_smul, mul_comm (s (n + 1)) p]
  calc
    _ = (s n - p * s (n + 1)) • (1 : Core) + (b n - A (b (n + 1))) := by
      apply BoundedContinuousFunction.ext
      intro z
      change s n * (1 : Core) z + b n z -
          (p * s (n + 1) * (1 : Core) z + A (b (n + 1)) z) =
        (s n - p * s (n + 1)) * (1 : Core) z + (b n z - A (b (n + 1)) z)
      ring
    _ = _ := by rw [hs, hb]; abel

/-- The relative forward solution decays geometrically with the explicit inverse constant. -/
theorem train_forward_relative_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (n : ℕ) :
    ‖trainForwardRelative p P hT ell f n‖ ≤
      forwardInverseBound p P ell K * ‖f‖ * trainEta p P ^ n := by
  let G := ‖ell‖ * (trainAmplitude p 0)⁻¹ * ‖f‖
  let g : ℕ → ℝ := fun j => ell (trainForwardForcing p P f j)
  have hG : 0 ≤ G := mul_nonneg
    (mul_nonneg (norm_nonneg ell) (inv_nonneg.mpr (train_amplitude_bounds p P hT 0).1.le))
    (norm_nonneg f)
  have hg (j : ℕ) : |g j| ≤ G * trainEta p P ^ j := by
    calc
      |g j| = ‖ell (trainForwardForcing p P f j)‖ := rfl
      _ ≤ ‖ell‖ * ‖trainForwardForcing p P f j‖ := ell.le_opNorm _
      _ ≤ ‖ell‖ * ((trainAmplitude p 0)⁻¹ * ‖f‖ * trainEta p P ^ j) :=
        mul_le_mul_of_nonneg_left (train_relative_slice_bound p P hT f j) (norm_nonneg ell)
      _ = _ := by dsimp [G]; ring
  have hs : |trainForwardScalar p g n| ≤
      G / (p * trainEta p P - 1) * trainEta p P ^ n :=
    train_forward_amplitude_bound p P hT G hG g hg n
  have hb := forward_complement_bound p P hT ell K hK f n
  have hone : ‖(1 : Core)‖ = 1 := by
    change ‖BoundedContinuousFunction.const E3 (1 : ℝ)‖ = 1
    rw [BoundedContinuousFunction.norm_const_eq, norm_one]
  change ‖trainForwardScalar p g n • (1 : Core) +
    forwardComplementValue p P hT ell f n‖ ≤ _
  calc
    _ ≤ ‖trainForwardScalar p g n • (1 : Core)‖ +
        ‖forwardComplementValue p P hT ell f n‖ := norm_add_le _ _
    _ = |trainForwardScalar p g n| + ‖forwardComplementValue p P hT ell f n‖ := by
      rw [norm_smul, Real.norm_eq_abs, hone, mul_one]
    _ ≤ G / (p * trainEta p P - 1) * trainEta p P ^ n +
        K * (trainAmplitude p 0)⁻¹ * ‖f‖ * trainEta p P ^ n /
          (1 - trainEta p P) := add_le_add hs hb
    _ = _ := by unfold forwardInverseBound; dsimp [G]; ring

/-- Rescale the relative solution to the weighted forward correction coordinates. -/
def trainForwardSlice (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ell : Core →L[ℝ] ℝ) (f : ErrorSpace) (n : ℕ) : Core :=
  (trainRelativeWeight p P (n : ℤ))⁻¹ • trainForwardRelative p P hT ell f n

/-- Multiplying a weighted forward slice by its relative weight cancels the rescaling. -/
theorem train_forward_slice_scale (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (f : ErrorSpace) (n : ℕ) :
    trainRelativeWeight p P (n : ℤ) • trainForwardSlice p P hT ell f n =
      trainForwardRelative p P hT ell f n := by
  unfold trainForwardSlice
  rw [smul_smul, mul_inv_cancel₀ (train_relative_weight_pos p P hT _).ne', one_smul]

/-- The weighted forward slices satisfy the ideal transfer equation. -/
theorem train_forward_slice_step (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (n : ℕ) :
    trainForwardSlice p P hT ell f n = errorSlice f (n : ℤ) +
      trainTransferCoefficient p P (n : ℤ) •
        relativeCoreOperator p P hT.2.2 (trainForwardSlice p P hT ell f (n + 1)) := by
  let w := trainRelativeWeight p P
  let A := relativeCoreOperator p P hT.2.2
  let v := trainForwardSlice p P hT ell f
  have hj : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
  have hr : w (n : ℤ) • v n - A (w ((n + 1 : ℕ) : ℤ) • v (n + 1)) =
      w (n : ℤ) • errorSlice f (n : ℤ) := by
    change trainRelativeWeight p P (n : ℤ) • trainForwardSlice p P hT ell f n -
      relativeCoreOperator p P hT.2.2
        (trainRelativeWeight p P ((n + 1 : ℕ) : ℤ) •
          trainForwardSlice p P hT ell f (n + 1)) = _
    rw [train_forward_slice_scale, train_forward_slice_scale]
    exact train_forward_relative_step p P hT ell K hK f n
  have he : w (n : ℤ) •
      (v n - trainTransferCoefficient p P (n : ℤ) • A (v (n + 1))) =
        w (n : ℤ) • errorSlice f (n : ℤ) := by
    rw [smul_sub, smul_smul]
    change w (n : ℤ) • v n -
      (trainRelativeWeight p P (n : ℤ) * trainTransferCoefficient p P (n : ℤ)) •
        A (v (n + 1)) = _
    rw [train_relative_weight_step p P hT, hj]
    rw [map_smul] at hr
    exact hr
  have hv : v n - trainTransferCoefficient p P (n : ℤ) • A (v (n + 1)) =
      errorSlice f (n : ℤ) := by
    apply BoundedContinuousFunction.ext
    intro z
    have h := congrArg (fun b : Core => b z) he
    change w (n : ℤ) * ((v n - trainTransferCoefficient p P (n : ℤ) • A (v (n + 1))) z) =
      w (n : ℤ) * errorSlice f (n : ℤ) z at h
    exact mul_left_cancel₀ (train_relative_weight_pos p P hT (n : ℤ)).ne' h
  exact sub_eq_iff_eq_add.mp hv

/-- The forward weighted slices obey the forward inverse bound. -/
theorem train_forward_slice_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (n : ℕ) :
    ‖trainForwardSlice p P hT ell f n‖ ≤ forwardInverseBound p P ell K * ‖f‖ := by
  let w := trainRelativeWeight p P (n : ℤ)
  let a := trainAmplitude p (n : ℤ)
  let e := trainEta p P ^ n
  let F := forwardInverseBound p P ell K
  have hw : 0 < w := train_relative_weight_pos p P hT _
  have ha : 0 < a := (train_amplitude_bounds p P hT _).1
  have ha1 : a ≤ 1 := (train_amplitude_bounds p P hT _).2
  have he : 0 < e := pow_pos (train_eta_pos p P hT) _
  have hF : 0 ≤ F := train_forward_inverse_nonneg p P hT ell K hK
  have hw' : w = e / a := by
    unfold w trainRelativeWeight
    rw [train_weight_nat]
  change ‖w⁻¹ • trainForwardRelative p P hT ell f n‖ ≤ F * ‖f‖
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
  calc
    _ ≤ w⁻¹ * (F * ‖f‖ * e) := mul_le_mul_of_nonneg_left
      (train_forward_relative_bound p P hT ell K hK f n) (inv_nonneg.mpr hw.le)
    _ = a * (F * ‖f‖) := by rw [hw']; field_simp [ha.ne', he.ne']
    _ ≤ 1 * (F * ‖f‖) := mul_le_mul_of_nonneg_right ha1 (mul_nonneg hF (norm_nonneg f))
    _ = _ := one_mul _

/-- A single weighted transfer is bounded by its scalar coefficient times the core norm. -/
theorem train_transfer_norm_le (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) (v : Core) :
    ‖trainTransferCoefficient p P j • relativeCoreOperator p P hT.2.2 v‖ ≤
      (p * trainTransferCoefficient p P j) * ‖v‖ := by
  obtain ⟨ha, hw, _⟩ := train_coefficients_positive p P hT 1 zero_lt_one (j + 1)
  have hw' := (train_coefficients_positive p P hT 1 zero_lt_one j).2.1
  have hc : 0 ≤ trainTransferCoefficient p P j :=
    mul_nonneg (Real.rpow_nonneg ha.le _) (div_nonneg hw.le hw'.le)
  rw [norm_smul, Real.norm_of_nonneg hc]
  calc
    _ ≤ trainTransferCoefficient p P j * (p * ‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ hc
      calc
        ‖relativeCoreOperator p P hT.2.2 v‖ ≤
            ‖relativeCoreOperator p P hT.2.2‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = p * ‖v‖ := by rw [relativeCoreOperator_norm p P hT.2.2]
    _ = _ := by ring

/-- The weighted transfer coefficient on the interface is bounded by five. -/
theorem train_interface_transfer_le (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) : p * trainTransferCoefficient p P (-1) ≤ 5 := by
  have he : p * trainTransferCoefficient p P (-1) =
      p * trainAmplitude p 0 ^ (p - 1) * trainWeight p P 0 /
        trainWeight p P (-1) := by
    unfold trainTransferCoefficient
    norm_num; ring
  rw [he, (train_interface_transfer_bound p P hT).1]
  exact (train_interface_transfer_bound p P hT).2.le

/-- The weighted transfer coefficient strictly behind the interface is at most one half. -/
theorem train_backward_transfer_le (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (j : ℤ) (hj : j ≤ -2) :
    p * trainTransferCoefficient p P j ≤ 1 / 2 := by
  have he : p * trainTransferCoefficient p P j =
      p * trainAmplitude p (j + 1) ^ (p - 1) * trainWeight p P (j + 1) /
        trainWeight p P j := by unfold trainTransferCoefficient; ring
  rw [he, (train_backward_transfer_bound p P hT j hj).1]
  exact (train_backward_transfer_bound p P hT j hj).2.le

/-- Negative slices are obtained by finite backward recursion from the zeroth slice. -/
def trainNegativeSlice (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ell : Core →L[ℝ] ℝ) (f : ErrorSpace) : ℕ → Core
  | 0 => errorSlice f (-1) + trainTransferCoefficient p P (-1) •
      relativeCoreOperator p P hT.2.2 (trainForwardSlice p P hT ell f 0)
  | n + 1 => errorSlice f (Int.negSucc (n + 1)) +
      trainTransferCoefficient p P (Int.negSucc (n + 1)) •
        relativeCoreOperator p P hT.2.2 (trainNegativeSlice p P hT ell f n)

/-- Backward recursion is uniformly bounded by the prescribed bilateral inverse constant. -/
theorem train_negative_slice_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (n : ℕ) :
    ‖trainNegativeSlice p P hT ell f n‖ ≤ trainInverseBound p P ell K * ‖f‖ := by
  let F := forwardInverseBound p P ell K
  let M := trainInverseBound p P ell K
  let A := relativeCoreOperator p P hT.2.2
  let T := trainTransferCoefficient p P
  have hF : 0 ≤ F := train_forward_inverse_nonneg p P hT ell K hK
  have hM : M = 3 + 5 * F := rfl
  have hM2 : 2 ≤ M := by linarith
  change ‖trainNegativeSlice p P hT ell f n‖ ≤ M * ‖f‖
  induction n with
  | zero =>
      let v := trainForwardSlice p P hT ell f 0
      have hv : ‖v‖ ≤ F * ‖f‖ := train_forward_slice_bound p P hT ell K hK f 0
      change ‖errorSlice f (-1) + T (-1) • A v‖ ≤ _
      calc
        _ ≤ ‖errorSlice f (-1)‖ + ‖T (-1) • A v‖ := norm_add_le _ _
        _ ≤ ‖f‖ + (p * T (-1)) * ‖v‖ :=
          add_le_add (error_slice_norm_le f _) (train_transfer_norm_le p P hT _ _)
        _ ≤ ‖f‖ + 5 * ‖v‖ := add_le_add (le_refl ‖f‖)
          (mul_le_mul_of_nonneg_right (train_interface_transfer_le p P hT) (norm_nonneg v))
        _ ≤ ‖f‖ + 5 * (F * ‖f‖) := add_le_add (le_refl ‖f‖)
          (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 5))
        _ = (1 + 5 * F) * ‖f‖ := by ring
        _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)
  | succ n ih =>
      let j := Int.negSucc (n + 1)
      let v := trainNegativeSlice p P hT ell f n
      have hv : ‖v‖ ≤ M * ‖f‖ := ih
      have hj : j ≤ -2 := by dsimp [j]; omega
      change ‖errorSlice f j + T j • A v‖ ≤ _
      calc
        _ ≤ ‖errorSlice f j‖ + ‖T j • A v‖ := norm_add_le _ _
        _ ≤ ‖f‖ + (p * T j) * ‖v‖ :=
          add_le_add (error_slice_norm_le f _) (train_transfer_norm_le p P hT _ _)
        _ ≤ ‖f‖ + (1 / 2 : ℝ) * ‖v‖ := add_le_add (le_refl ‖f‖)
          (mul_le_mul_of_nonneg_right (train_backward_transfer_le p P hT j hj)
            (norm_nonneg v))
        _ ≤ ‖f‖ + (1 / 2 : ℝ) * (M * ‖f‖) := add_le_add (le_refl ‖f‖)
          (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 1 / 2))
        _ = (1 + M / 2) * ‖f‖ := by ring
        _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)

/-- The integer-indexed weighted solution consists of the forward and negative slices. -/
def trainBilateralSlice (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ell : Core →L[ℝ] ℝ) (f : ErrorSpace) : ℤ → Core
  | Int.ofNat n => trainForwardSlice p P hT ell f n
  | Int.negSucc n => trainNegativeSlice p P hT ell f n

/-- The assembled sequence satisfies the recurrence at all integer indices. -/
theorem train_bilateral_slice_step (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (j : ℤ) :
    trainBilateralSlice p P hT ell f j = errorSlice f j +
      trainTransferCoefficient p P j •
        relativeCoreOperator p P hT.2.2 (trainBilateralSlice p P hT ell f (j + 1)) := by
  cases j with
  | ofNat n =>
      have he : (Int.ofNat n) + 1 = Int.ofNat (n + 1) := rfl
      rw [he]
      exact train_forward_slice_step p P hT ell K hK f n
  | negSucc n =>
      cases n with
      | zero =>
          have he : Int.negSucc 0 + 1 = 0 := by omega
          rw [he]
          rfl
      | succ n =>
          have he : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
          rw [he]
          rfl

/-- The assembled slices have the explicit uniform bilateral norm bound. -/
theorem train_bilateral_slice_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) (j : ℤ) :
    ‖trainBilateralSlice p P hT ell f j‖ ≤ trainInverseBound p P ell K * ‖f‖ := by
  cases j with
  | ofNat n =>
      change ‖trainForwardSlice p P hT ell f n‖ ≤ _
      have hF := train_forward_inverse_nonneg p P hT ell K hK
      have hle : forwardInverseBound p P ell K ≤ trainInverseBound p P ell K := by
        unfold trainInverseBound
        linarith
      exact (train_forward_slice_bound p P hT ell K hK f n).trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg f))
  | negSucc n => exact train_negative_slice_bound p P hT ell K hK f n

/-- Every forcing admits a phased solution with the specified norm bound. -/
theorem train_bilateral_solution_exists (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (f : ErrorSpace) :
    ∃ q : ErrorSpace, amplitudePhase ell q = 0 ∧
      (ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT) q = f ∧
      ‖q‖ ≤ trainInverseBound p P ell K * ‖f‖ := by
  let U := trainBilateralSlice p P hT ell f
  let M := trainInverseBound p P ell K
  let g : ℤ × E3 → ℝ := fun a => U a.1 a.2
  have hc : Continuous g := train_continuous_of_slices g (fun j => (U j).continuous)
  have hb (a : ℤ × E3) : ‖g a‖ ≤ M * ‖f‖ :=
    ((U a.1).norm_coe_le_norm a.2).trans
      (train_bilateral_slice_bound p P hT ell K hK f a.1)
  let q : ErrorSpace := BoundedContinuousFunction.ofNormedAddCommGroup g hc (M * ‖f‖) hb
  have hq (j : ℤ) : errorSlice q j = U j := by
    apply BoundedContinuousFunction.ext
    intro z
    rfl
  have hphase : amplitudePhase ell q = 0 := by
    change ell (errorSlice q 0) = 0
    rw [hq]
    change ell ((trainRelativeWeight p P 0)⁻¹ • trainForwardRelative p P hT ell f 0) = 0
    rw [map_smul, train_forward_relative_phase p P hT ell K hK f, smul_zero]
  let L := ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT
  have hs (j : ℤ) : errorSlice (L q) j = errorSlice f j := by
    have he : errorSlice (L q) j =
        errorSlice q j - errorSlice (idealOperator p P hT q) j := by
      apply BoundedContinuousFunction.ext
      intro z
      rfl
    rw [he, train_ideal_slice p P hT, hq, hq]
    exact sub_eq_iff_eq_add.mpr (train_bilateral_slice_step p P hT ell K hK f j)
  have hL : L q = f := by
    apply BoundedContinuousFunction.ext
    rintro ⟨j, z⟩
    exact congrArg (fun v : Core => v z) (hs j)
  refine ⟨q, hphase, hL, ?_⟩
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  exact hb

/-- The homogeneous equation with the amplitude phase imposed has only the zero solution. -/
theorem train_phased_kernel_zero (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (q : ErrorSpace)
    (hq : amplitudePhase ell q = 0)
    (h : (ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT) q = 0) :
    q = 0 := by
  obtain ⟨c, hc⟩ := train_homogeneous_slice_form p P hT ell K hK q h
  change ell (errorSlice q 0) = 0 at hq
  have he := congrArg ell (hc 0)
  rw [map_smul, map_smul, hq, smul_zero, hK.amplitude_one, smul_eq_mul] at he
  have hc0 : c = 0 := by
    simpa using he.symm
  apply BoundedContinuousFunction.ext
  rintro ⟨j, z⟩
  have hv := congrArg (fun v : Core => v z) (hc j)
  change trainRelativeWeight p P j * q (j, z) = (c * p ^ (-j)) * 1 at hv
  rw [hc0, zero_mul, zero_mul] at hv
  change q (j, z) = 0
  exact (mul_eq_zero.mp hv).resolve_left (train_relative_weight_pos p P hT j).ne'

/-- The phase constraint makes the solution of the ideal inhomogeneous equation unique. -/
theorem train_phased_solution_unique (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (q r : ErrorSpace)
    (hq : amplitudePhase ell q = 0) (hr : amplitudePhase ell r = 0)
    (h : (ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT) q =
      (ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT) r) : q = r := by
  apply sub_eq_zero.mp
  apply train_phased_kernel_zero p P hT ell K hK
  · rw [map_sub, hq, hr, sub_zero]
  · rw [map_sub, h, sub_self]

/-- Fixing the zeroth amplitude phase gives the bounded bilateral inverse. -/
theorem train_bilateral_inverse (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) :
    ∃ R : ErrorSpace →L[ℝ] ErrorSpace,
      HasTrainInverse p P hT ell R (trainInverseBound p P ell K) := by
  classical
  let L := ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT
  let M := trainInverseBound p P ell K
  have hM : 0 ≤ M := zero_le_one.trans (train_inverse_bound_ge_one p P hT ell K hK)
  choose S hphase hsol hbound using train_bilateral_solution_exists p P hT ell K hK
  have hsol' (f : ErrorSpace) : L (S f) = f := hsol f
  have huniq (q r : ErrorSpace) (hq : amplitudePhase ell q = 0)
      (hr : amplitudePhase ell r = 0) (h : L q = L r) : q = r :=
    train_phased_solution_unique p P hT ell K hK q r hq hr h
  let R₀ : ErrorSpace →ₗ[ℝ] ErrorSpace :=
    { toFun := S
      map_add' := by
        intro f g
        apply huniq
        · exact hphase _
        · rw [map_add, hphase f, hphase g, add_zero]
        · rw [hsol', map_add, hsol', hsol']
      map_smul' := by
        intro c f
        change S (c • f) = c • S f
        apply huniq
        · exact hphase _
        · rw [map_smul, hphase f, smul_zero]
        · rw [hsol', map_smul, hsol'] }
  have hR₀ (f : ErrorSpace) : ‖R₀ f‖ ≤ M * ‖f‖ := hbound f
  let R : ErrorSpace →L[ℝ] ErrorSpace := R₀.mkContinuous M hR₀
  have hR (f : ErrorSpace) : R f = S f := rfl
  refine ⟨R, ?_⟩
  change (∀ f : ErrorSpace, amplitudePhase ell (R f) = 0) ∧
    L.comp R = ContinuousLinearMap.id ℝ ErrorSpace ∧
    (∀ q : ErrorSpace, amplitudePhase ell q = 0 → R (L q) = q) ∧ ‖R‖ ≤ M
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    rw [hR]
    exact hphase f
  · apply ContinuousLinearMap.ext
    intro f
    change L (R f) = f
    rw [hR, hsol']
  · intro q hq
    rw [hR]
    exact huniq _ _ (hphase _) hq (hsol' _)
  · apply R.opNorm_le_bound hM
    intro f
    rw [hR]
    exact hbound f

/-- The full ideal kernel is the single amplitude sequence in relative coordinates. -/
theorem train_ideal_kernel (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) (q : ErrorSpace) :
    (ContinuousLinearMap.id ℝ ErrorSpace - idealOperator p P hT) q = 0 ↔
      ∃ c : ℝ, ∀ (j : ℤ) (z : E3),
        q (j, z) = c * trainAmplitude p j * p ^ (-j) / trainWeight p P j := by
  have hp := (train_base_pos p P hT).1
  constructor
  · intro h
    obtain ⟨c, hc⟩ := train_homogeneous_slice_form p P hT ell K hK q h
    refine ⟨c, fun j z => ?_⟩
    have he := congrArg (fun v : Core => v z) (hc j)
    change trainRelativeWeight p P j * q (j, z) = (c * p ^ (-j)) * 1 at he
    rw [mul_one] at he
    have ha := (train_amplitude_bounds p P hT j).1
    have hw := (train_coefficients_positive p P hT 1 zero_lt_one j).2.1
    apply mul_left_cancel₀ (train_relative_weight_pos p P hT j).ne'
    rw [he]
    unfold trainRelativeWeight
    field_simp [ha.ne', hw.ne']
  · rintro ⟨c, hc⟩
    have hv (j : ℤ) : trainRelativeWeight p P j • errorSlice q j =
        (c * p ^ (-j)) • (1 : Core) := by
      apply BoundedContinuousFunction.ext
      intro z
      change trainRelativeWeight p P j * q (j, z) = (c * p ^ (-j)) * 1
      rw [hc, mul_one]
      unfold trainRelativeWeight
      field_simp [(train_amplitude_bounds p P hT j).1.ne',
        (train_coefficients_positive p P hT 1 zero_lt_one j).2.1.ne']
    apply (train_relative_equation_iff p P hT q 0).mpr
    intro j
    have hz : errorSlice (0 : ErrorSpace) j = 0 := by
      apply BoundedContinuousFunction.ext
      intro z
      rfl
    rw [hv, hv, map_smul, relativeCoreOperator_one, smul_smul, hz, smul_zero]
    apply sub_eq_zero.mpr
    rw [train_inverse_power_step p hp j]
    congr 1
    ring

/-- The near-critical branch supplies data admissible for the packet construction. -/
theorem exists_admissible_train_data :
    ∃ (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P),
      ∃ (ell : Core →L[ℝ] ℝ) (K : ℝ),
        IsCoreSplitting p P hT.2.2 ell K := by
  obtain ⟨B, hB⟩ := exists_profile_branch
  obtain ⟨σ, hσ, hσ', _, hsplit⟩ := exists_core_splitting B hB
  let p := 5 - σ / 2
  have hp : p ∈ Set.Ioo (5 - σ) 5 := by
    change 5 - σ < 5 - σ / 2 ∧ 5 - σ / 2 < 5
    constructor <;> linarith
  obtain ⟨hP, hr, hr', ell, K, hK⟩ := hsplit p hp
  have hT : TrainAdmissible p (B.profile p) := by
    refine ⟨⟨?_, ?_⟩, ⟨hr, hr'⟩, hP⟩
    · dsimp [p]; linarith
    · exact hp.2
  exact ⟨p, B.profile p, hT, ell, K, hK⟩

end QED.E109
end

end

section
-- source module QED.E109.TrainEstimates

/-!
# Allocated packet estimates

The source partition is fixed by the damped packets. Own-cell cap estimates and
off-cell potential estimates are divided by their actual output packet weights.
All constants are chosen before the physical scale and the packet indices.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators BoundedContinuousFunction
open MeasureTheory

namespace QED.E109

/-- The sum of the pth powers of all damped packets. -/
def trainDenominator (p : ℝ) (P : ProfileData) (ε : ℝ) (x : E3) : ℝ :=
  ∑' j : ℤ, trainPacket p P ε j x ^ p

/-- The fixed allocation of the nonlinear source to one packet. -/
def trainPartition (p : ℝ) (P : ProfileData) (ε : ℝ)
    (i : ℤ) (x : E3) : ℝ :=
  trainPacket p P ε i x ^ p / trainDenominator p P ε x

/-- The common radius of the disjoint packet cells. -/
def trainCellRadius : ℝ := 1 / 16

/-- The cell around an integer packet center. -/
def trainCell (i : ℤ) : Set E3 :=
  Metric.ball (trainCenter i) trainCellRadius

/-- The polynomial factor in the background at one packet. -/
def trainBackgroundFactor (i : ℤ) : ℝ :=
  (1 + |(i : ℝ)|)⁻¹

/-- The physical background scale at one packet. -/
def trainBackground (p : ℝ) (ε : ℝ) (i : ℤ) : ℝ :=
  ε ^ beta p * trainBackgroundFactor i

/-- Positivity of a scaled core. -/
theorem trainEstimates_core_pos (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3) :
    0 < trainCore p P ε j x := by
  have hs := (train_coefficients_positive p P hT ε hε j).2.2
  exact mul_pos (Real.rpow_pos_of_pos hs _) (hT.2.2.positive _)

/-- Positivity of a damped packet. -/
theorem trainEstimates_packet_pos (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3) :
    0 < trainPacket p P ε j x :=
  mul_pos (train_coefficients_positive p P hT ε hε j).1
    (trainEstimates_core_pos p P hT ε hε j x)

/-- Continuity of a damped packet follows by affine composition. -/
theorem trainEstimates_packet_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (j : ℤ) :
    Continuous (trainPacket p P ε j) := by
  have hn : Continuous (trainNormalize P ε j) := by
    unfold trainNormalize
    fun_prop
  unfold trainPacket trainCore
  exact continuous_const.mul (continuous_const.mul (hT.2.2.contDiff.continuous.comp hn))

/-- An integer outside a symmetric finite interval has large absolute value. -/
theorem trainEstimates_outside_interval (N : ℕ) (j : ℤ)
    (hj : j ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)) : (N : ℤ) < |j| := by
  by_contra! h
  exact hj (Finset.mem_Icc.mpr (abs_le.mp h))

/-- Nonnegative locally normally summable families are summable pointwise. -/
theorem trainEstimates_normal_summable (f : ℤ → E3 → ℝ)
    (hf : LocallyNormallySummable f) (hn : ∀ j x, 0 ≤ f j x) (x : E3) :
    Summable (fun j : ℤ => f j x) := by
  classical
  rw [summable_iff_vanishing_norm]
  intro δ hδ
  obtain ⟨N, hN⟩ := hf {x} isCompact_singleton δ hδ
  refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), ?_⟩
  intro t ht
  have ht' : ∀ j ∈ t, (N : ℤ) < |j| := by
    intro j hj
    exact trainEstimates_outside_interval N j
      (fun hj' => Finset.disjoint_left.mp ht hj hj')
  calc
    ‖∑ j ∈ t, f j x‖ = ∑ j ∈ t, |f j x| := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => hn j x)]
      exact Finset.sum_congr rfl (fun j _ => (abs_of_nonneg (hn j x)).symm)
    _ < δ := hN t ht' x (Set.mem_singleton x)

/-- Compact uniform approximation by a finite truncation of a normal sum. -/
theorem trainEstimates_normal_tail (f : ℤ → E3 → ℝ)
    (hf : LocallyNormallySummable f) (hn : ∀ j x, 0 ≤ f j x)
    (K : Set E3) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset ℤ, ∀ y ∈ K, dist (∑' j : ℤ, f j y) (∑ j ∈ s, f j y) ≤ δ := by
  classical
  obtain ⟨N, hN⟩ := hf K hK δ hδ
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨s, ?_⟩
  intro y hy
  have hs := trainEstimates_normal_summable f hf hn y
  have hsub : Summable (fun j : {j : ℤ // j ∉ s} => f j y) := hs.subtype _
  have hbound : (∑' j : {j : ℤ // j ∉ s}, f j y) ≤ δ := by
    apply hsub.tsum_le_of_sum_le
    intro t
    let e : {j : ℤ // j ∉ s} ↪ ℤ := ⟨Subtype.val, Subtype.val_injective⟩
    have ht : ∀ j ∈ t.map e, (N : ℤ) < |j| := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
      exact trainEstimates_outside_interval N k k.property
    calc
      ∑ j ∈ t, f j y = ∑ j ∈ t.map e, |f j y| := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl (fun j _ => (abs_of_nonneg (hn j y)).symm)
      _ ≤ δ := (hN (t.map e) ht y hy).le
  have hnon : 0 ≤ ∑' j : {j : ℤ // j ∉ s}, f j y :=
    tsum_nonneg (fun j => hn j y)
  have heq := hs.sum_add_tsum_subtype_compl s
  rw [Real.dist_eq, ← heq, add_sub_cancel_left, abs_of_nonneg hnon]
  exact hbound

/-- Continuous nonnegative normal families have continuous sums. -/
theorem trainEstimates_normal_continuous (f : ℤ → E3 → ℝ)
    (hf : LocallyNormallySummable f) (hn : ∀ j x, 0 ≤ f j x)
    (hc : ∀ j, Continuous (f j)) :
    Continuous (fun x => ∑' j : ℤ, f j x) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro δ hδ
  obtain ⟨s, hs⟩ := trainEstimates_normal_tail f hf hn (Metric.closedBall x 1)
    (isCompact_closedBall x 1) (δ / 4) (by positivity)
  let g : E3 → ℝ := fun y => ∑ j ∈ s, f j y
  let F : E3 → ℝ := fun y => ∑' j : ℤ, f j y
  have hg : Continuous g := by
    unfold g
    fun_prop
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp hg.continuousAt
    (δ / 4) (by positivity)
  refine ⟨min r 1, lt_min hr zero_lt_one, ?_⟩
  intro y hy
  have hyK : y ∈ Metric.closedBall x 1 :=
    Metric.mem_closedBall.mpr (hy.le.trans (min_le_right _ _))
  have hxK : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall.mpr (by simp)
  have h1 : dist (F y) (g y) ≤ δ / 4 := hs y hyK
  have h2 : dist (F x) (g x) ≤ δ / 4 := hs x hxK
  have h3 : dist (g y) (g x) < δ / 4 := hnear (hy.trans_le (min_le_left _ _))
  change dist (F y) (F x) < δ
  calc
    dist (F y) (F x) ≤ dist (F y) (g y) + dist (g y) (F x) :=
      dist_triangle _ _ _
    _ ≤ dist (F y) (g y) + (dist (g y) (g x) + dist (g x) (F x)) :=
      add_le_add le_rfl (dist_triangle (g y) (g x) (F x))
    _ < δ := by
      rw [dist_comm (g x) (F x)]
      linarith only [h1, h2, h3, hδ]

/-- The exact mixed coefficient identity is purely algebraic in the real exponent. -/
theorem trainEstimates_mixed_coeff (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (m : ℝ) (i : ℤ) :
    (i ≤ -1 →
      trainAmplitude p i ^ (p - m) * trainWeight p P i ^ m /
          trainWeight p P (i - 1) =
        trainAmplitude p i ^ ((p - m) / 4)) ∧
    (i = 0 →
      trainAmplitude p i ^ (p - m) * trainWeight p P i ^ m /
          trainWeight p P (i - 1) =
        trainAmplitude p 0 ^ (p / 4 - m)) ∧
    (1 ≤ i →
      trainAmplitude p i ^ (p - m) * trainWeight p P i ^ m /
          trainWeight p P (i - 1) =
        trainAmplitude p i ^ (p - m) *
          trainEta p P ^ ((m - 1) * (i : ℝ) + 1)) := by
  have ha := (train_coefficients_positive p P hT 1 zero_lt_one i).1
  have hη : 0 < trainEta p P := Real.rpow_pos_of_pos hT.2.2.ratio_pos _
  have hrec := (train_coefficient_recurrences p P hT 1 i).1
  refine ⟨?_, ?_, ?_⟩
  · intro hi
    have hi0 : ¬ 0 ≤ i := by omega
    have hi1 : ¬ 0 ≤ i - 1 := by omega
    simp only [trainWeight, if_neg hi0, if_neg hi1]
    rw [hrec, ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le,
      ← Real.rpow_add ha, ← Real.rpow_sub ha]
    have he : p - m + trainTheta * m - p * trainTheta = (p - m) / 4 := by
      unfold trainTheta
      ring
    rw [he]
  · intro hi
    subst i
    have hi1 : ¬ (0 : ℤ) ≤ 0 - 1 := by omega
    simp only [trainWeight, if_pos (le_refl (0 : ℤ)), if_neg hi1,
      zpow_zero, Real.one_rpow, mul_one]
    rw [hrec, ← Real.rpow_mul ha.le, ← Real.rpow_sub ha]
    have he : p - m - p * trainTheta = p / 4 - m := by
      unfold trainTheta
      ring
    rw [he]
  · intro hi
    have hi0 : 0 ≤ i := by omega
    have hi1 : 0 ≤ i - 1 := by omega
    simp only [trainWeight, if_pos hi0, if_pos hi1]
    rw [← Real.rpow_intCast (trainEta p P) i,
      ← Real.rpow_intCast (trainEta p P) (i - 1), ← Real.rpow_mul hη.le,
      mul_div_assoc, ← Real.rpow_sub hη]
    have he : (i : ℝ) * m - ((i - 1 : ℤ) : ℝ) = (m - 1) * (i : ℝ) + 1 := by
      push_cast
      ring
    rw [he]

/-- The denominator series converges locally uniformly and is positive. -/
theorem train_denominator_properties (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    LocallyNormallySummable (fun j x => trainPacket p P ε j x ^ p) ∧
    Continuous (trainDenominator p P ε) ∧
    (∀ x : E3, 0 < trainDenominator p P ε x) := by
  have hp : 1 ≤ p := by
    have := hT.1.1
    linarith
  have hpos := trainEstimates_packet_pos p P hT ε hε.1
  have hn : ∀ j x, 0 ≤ trainPacket p P ε j x ^ p :=
    fun j x => Real.rpow_nonneg (hpos j x).le _
  have hnormal : LocallyNormallySummable (fun j x => trainPacket p P ε j x ^ p) := by
    intro K hK δ hδ
    obtain ⟨N, hN⟩ := (train_local_summability p P hT ε hε).1 K hK
      (min δ 1) (lt_min hδ zero_lt_one)
    refine ⟨N, ?_⟩
    intro s hs x hx
    calc
      ∑ j ∈ s, |trainPacket p P ε j x ^ p| ≤
          ∑ j ∈ s, |trainPacket p P ε j x| := by
        apply Finset.sum_le_sum
        intro j hj
        have hsingle := hN {j} (by
          intro k hk
          have hkj : k = j := Finset.mem_singleton.mp hk
          subst k
          exact hs j hj) x hx
        rw [Finset.sum_singleton, abs_of_pos (hpos j x)] at hsingle
        have hle : trainPacket p P ε j x ≤ 1 :=
          hsingle.le.trans (min_le_right _ _)
        rw [abs_of_nonneg (hn j x), abs_of_pos (hpos j x)]
        exact Real.rpow_le_self_of_le_one (hpos j x).le hle hp
      _ < min δ 1 := hN s hs x hx
      _ ≤ δ := min_le_left _ _
  refine ⟨hnormal, ?_, ?_⟩
  · exact trainEstimates_normal_continuous _ hnormal hn
      (fun j => (trainEstimates_packet_continuous p P hT ε j).rpow_const
        (fun _ => Or.inr (le_trans zero_le_one hp)))
  · intro x
    exact (trainEstimates_normal_summable _ hnormal hn x).tsum_pos
      (fun j => hn j x) 0 (Real.rpow_pos_of_pos (hpos 0 x) _)

/-- The fixed source allocations form a positive continuous partition of unity. -/
theorem train_partition_properties (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    (∀ i : ℤ, Continuous (trainPartition p P ε i)) ∧
    (∀ (i : ℤ) (x : E3), 0 < trainPartition p P ε i x) ∧
    (∀ x : E3, Summable (fun i : ℤ => trainPartition p P ε i x)) ∧
    (∀ x : E3, ∑' i : ℤ, trainPartition p P ε i x = 1) := by
  obtain ⟨hn, hc, hp⟩ := train_denominator_properties p P hT ε hε
  have hpos := trainEstimates_packet_pos p P hT ε hε.1
  have hsum (x : E3) : Summable (fun j : ℤ => trainPacket p P ε j x ^ p) :=
    trainEstimates_normal_summable _ hn (fun j y => Real.rpow_nonneg (hpos j y).le _) x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold trainPartition
    exact ((trainEstimates_packet_continuous p P hT ε i).rpow_const
      (fun x => Or.inl (hpos i x).ne')).div hc (fun x => (hp x).ne')
  · intro i x
    exact div_pos (Real.rpow_pos_of_pos (hpos i x) _) (hp x)
  · intro x
    unfold trainPartition
    simpa only [div_eq_mul_inv] using (hsum x).mul_right (trainDenominator p P ε x)⁻¹
  · intro x
    unfold trainPartition
    rw [tsum_div_const]
    exact div_self (hp x).ne'

/-- A two-sided index sequence with backward damping and forward geometric decay
has every nonnegative polynomial moment. -/
theorem train_index_moment_summable (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (r t q : ℝ) (hr : 0 < r) (ht : 0 < t) (hq : 0 ≤ q) :
    Summable (fun i : ℤ =>
      (if 0 ≤ i then 1 else trainAmplitude p i ^ r) *
        P.ratio ^ (-t * (i : ℝ)) * (1 + |(i : ℝ)|) ^ q) := by
  let F : ℤ → ℝ := fun i =>
    (if 0 ≤ i then 1 else trainAmplitude p i ^ r) *
      P.ratio ^ (-t * (i : ℝ)) * (1 + |(i : ℝ)|) ^ q
  change Summable F
  have hp : 1 < p := by linarith [hT.1.1]
  have hκ := hT.2.2.ratio_pos
  have hρ : 0 < P.ratio ^ (-t) := Real.rpow_pos_of_pos hκ _
  have hρ1 : P.ratio ^ (-t) < 1 := by
    rw [← Real.rpow_zero P.ratio]
    exact Real.rpow_lt_rpow_of_exponent_lt hT.2.1.1 (neg_lt_zero.mpr ht)
  have hpos (n : ℕ) : F (n : ℤ) =
      (P.ratio ^ (-t)) ^ n * (1 + (n : ℝ)) ^ q := by
    have hn : (0 : ℤ) ≤ (n : ℤ) := by omega
    simp only [F, if_pos hn, one_mul, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    rw [← Real.rpow_mul_natCast hκ.le]
  have hneg (n : ℕ) (hn : 0 < n) : F (-(n : ℤ)) =
      Real.exp (-r * p ^ n) * (P.ratio ^ t) ^ n * (1 + (n : ℝ)) ^ q := by
    have hn' : ¬ 0 ≤ -(n : ℤ) := by omega
    have ha : trainAmplitude p (-(n : ℤ)) ^ r = Real.exp (-r * p ^ n) := by
      rw [trainAmplitude, neg_neg, zpow_natCast, ← Real.exp_mul]
      congr 1
      ring
    have he : P.ratio ^ (-t * -(n : ℝ)) = (P.ratio ^ t) ^ n := by
      rw [← Real.rpow_mul_natCast hκ.le]
      congr 1
      ring
    simp only [F, if_neg hn', ha, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), he]
  apply Summable.of_nat_of_neg_add_one
  · simpa only [hpos] using summable_geometric_moment (P.ratio ^ (-t)) q ⟨hρ, hρ1⟩ hq
  · have hs : Summable (fun n : ℕ =>
        Real.exp (-r * p ^ (n + 1)) * (P.ratio ^ t) ^ (n + 1) *
          (1 + ((n + 1 : ℕ) : ℝ)) ^ q) :=
      (summable_superexponential p r (P.ratio ^ t) q hp hr
        (Real.rpow_pos_of_pos hκ _) hq).comp_injective (fun a b h => Nat.succ.inj h)
    have he (n : ℕ) : F (-((n : ℤ) + 1)) =
        Real.exp (-r * p ^ (n + 1)) * (P.ratio ^ t) ^ (n + 1) *
          (1 + ((n + 1 : ℕ) : ℝ)) ^ q := by
      simpa only [Nat.cast_add, Nat.cast_one] using hneg (n + 1) (by omega)
    simpa only [he] using hs

/-- The physical scale to a real power factors into its global and index scales. -/
theorem train_scale_rpow (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε) (i : ℤ) (r : ℝ) :
    trainScale P ε i ^ r = ε ^ r * P.ratio ^ (-r * (i : ℝ)) := by
  have hR := hT.2.2.ratio_pos
  unfold trainScale
  rw [← Real.rpow_intCast P.ratio (-i), Int.cast_neg,
    Real.mul_rpow hε.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  have he : -(i : ℝ) * r = -r * (i : ℝ) := by ring
  rw [he]

/-- The distance between integer centers equals their index distance. -/
theorem train_center_norm_sub (i j : ℤ) :
    ‖trainCenter i - trainCenter j‖ = |(i : ℝ) - (j : ℝ)| := by
  unfold trainCenter
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, (by simp [shift] : ‖shift‖ = 1), mul_one]

/-- A point in a cell has a controlled distance to every other center. -/
theorem train_cell_distance_bounds (i j : ℤ) (x : E3) (hx : x ∈ trainCell i)
    (hij : j ≠ i) :
    0 < ‖x - trainCenter j‖ ∧
      1 + |(i : ℝ)| ≤ 4 * (1 + |(j : ℝ)|) * ‖x - trainCenter j‖ := by
  let r := ‖x - trainCenter j‖
  let d := ‖x - trainCenter i‖
  have hd : d < 1 / 16 := by
    simpa only [trainCell, Metric.mem_ball, dist_eq_norm, trainCellRadius] using hx
  have htri : |(i : ℝ) - (j : ℝ)| ≤ d + r := by
    rw [← train_center_norm_sub i j]
    have he : trainCenter i - trainCenter j =
        (trainCenter i - x) + (x - trainCenter j) := by abel
    rw [he]
    have h := norm_add_le (trainCenter i - x) (x - trainCenter j)
    rw [norm_sub_rev (trainCenter i) x] at h
    exact h
  have hunit : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hh : (j : ℝ) + 1 ≤ (i : ℝ) := by
        exact_mod_cast (by omega : j + 1 ≤ i)
      rw [abs_of_nonneg (by linarith : 0 ≤ (i : ℝ) - (j : ℝ))]
      linarith
    · have hh : (i : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (by omega : i + 1 ≤ j)
      rw [abs_of_nonpos (by linarith : (i : ℝ) - (j : ℝ) ≤ 0)]
      linarith
  have hr : 0 < r := by linarith
  have hi : |(i : ℝ)| ≤ |(i : ℝ) - (j : ℝ)| + |(j : ℝ)| := by
    have h := abs_add_le ((i : ℝ) - (j : ℝ)) (j : ℝ)
    rw [sub_add_cancel] at h
    exact h
  refine ⟨hr, ?_⟩
  change 1 + |(i : ℝ)| ≤ 4 * (1 + |(j : ℝ)|) * r
  calc
    _ ≤ (1 + |(j : ℝ)|) * (1 + |(i : ℝ) - (j : ℝ)|) := by
      nlinarith only [hi, mul_nonneg (abs_nonneg (j : ℝ))
        (abs_nonneg ((i : ℝ) - (j : ℝ)))]
    _ ≤ (1 + |(j : ℝ)|) * (4 * r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- The distance to a fixed neighboring index is bounded above inside a cell. -/
theorem train_cell_distance_upper (i j : ℤ) (x : E3) (hx : x ∈ trainCell i) :
    ‖x - trainCenter j‖ ≤ 1 / 16 + |(i : ℝ)| + |(j : ℝ)| := by
  have h : ‖x - trainCenter i‖ < 1 / 16 := by
    simpa only [trainCell, Metric.mem_ball, dist_eq_norm, trainCellRadius] using hx
  have he : x - trainCenter j =
      (x - trainCenter i) + (trainCenter i - trainCenter j) := by abel
  rw [he]
  calc
    _ ≤ ‖x - trainCenter i‖ + ‖trainCenter i - trainCenter j‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [train_center_norm_sub]
      linarith only [h, abs_sub (i : ℝ) (j : ℝ)]

/-- Removing one index from a nonnegative summable family gives its background sum. -/
theorem train_tsum_excluding (f : ℤ → ℝ) (hf : Summable f) (i : ℤ) :
    Summable (fun j => if j = i then 0 else f j) ∧
      (∑' j, f j) - f i = ∑' j, if j = i then 0 else f j := by
  constructor
  · exact (hf.update i 0).congr (fun j => by
      by_cases h : j = i <;> simp [Function.update, h])
  · rw [hf.tsum_eq_add_tsum_ite i]
    ring

/-- The packet and envelope coefficients have a common summable index moment. -/
theorem train_background_moment (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ F : ℤ → ℝ, Summable F ∧ (∀ j, 0 ≤ F j) ∧
      ∀ j, trainAmplitude p j * P.ratio ^ (-beta p * (j : ℝ)) *
          (1 + |(j : ℝ)|) ≤ F j ∧
        trainWeight p P j * P.ratio ^ (-beta p * (j : ℝ)) *
          (1 + |(j : ℝ)|) ≤ F j := by
  let D : ℤ → ℝ := fun j => if 0 ≤ j then 1 else trainAmplitude p j ^ trainTheta
  let F : ℤ → ℝ := fun j =>
    D j * P.ratio ^ (-beta p * (j : ℝ)) * (1 + |(j : ℝ)|)
  have hβ : 0 < beta p := by linarith [(train_exponent_bounds p P hT).2.2.1]
  have hF : Summable F := by
    simpa only [F, D, Real.rpow_one] using
      train_index_moment_summable p P hT trainTheta (beta p) 1
        (by norm_num [trainTheta]) hβ zero_le_one
  have hD (j : ℤ) : 0 ≤ D j := by
    unfold D
    split
    · exact zero_le_one
    · exact Real.rpow_nonneg (train_amplitude_bounds p P hT j).1.le _
  refine ⟨F, hF, fun j => mul_nonneg
    (mul_nonneg (hD j) (Real.rpow_nonneg hT.2.2.ratio_pos.le _)) (by positivity), ?_⟩
  intro j
  obtain ⟨ha, ha1⟩ := train_amplitude_bounds p P hT j
  have hcoeff : trainAmplitude p j ≤ D j ∧ trainWeight p P j ≤ D j := by
    by_cases hj : 0 ≤ j
    · simp only [D, if_pos hj]
      refine ⟨ha1, ?_⟩
      rw [trainWeight, if_pos hj, ← Real.rpow_intCast]
      exact Real.rpow_le_one (train_eta_pos p P hT).le
        (train_eta_bounds p P hT).2.le (by exact_mod_cast hj)
    · simp only [D, trainWeight, if_neg hj]
      refine ⟨?_, le_rfl⟩
      calc
        trainAmplitude p j = trainAmplitude p j ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ha ha1 (by norm_num [trainTheta])
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff.1
    (Real.rpow_nonneg hT.2.2.ratio_pos.le _)) (by positivity),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff.2
      (Real.rpow_nonneg hT.2.2.ratio_pos.le _)) (by positivity)⟩

/-- A background term in a different cell is controlled by its coefficient moment. -/
theorem train_cell_term_upper (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) (i j : ℤ) (x : E3)
    (hx : x ∈ trainCell i) (hij : j ≠ i) (a : ℝ) (ha : 0 ≤ a)
    (hcore : trainCore p P ε j x ≤ C * trainScale P ε j ^ beta p /
      (trainScale P ε j + ‖x - trainCenter j‖)) :
    a * trainCore p P ε j x ≤ 4 * C * trainBackground p ε i *
      (a * P.ratio ^ (-beta p * (j : ℝ)) * (1 + |(j : ℝ)|)) := by
  let r := ‖x - trainCenter j‖
  let d := 1 + |(i : ℝ)|
  obtain ⟨hr, hd⟩ := train_cell_distance_bounds i j x hx hij
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hs := (train_coefficients_positive p P hT ε hε j).2.2
  have hu : trainCore p P ε j x ≤ C * trainScale P ε j ^ beta p / r :=
    hcore.trans (div_le_div_of_nonneg_left (by positivity) hr
      (le_add_of_nonneg_left hs.le))
  have hdiv : 1 / r ≤ 4 * (1 + |(j : ℝ)|) / d := by
    apply (div_le_div_iff₀ hr hd0).2
    change d ≤ 4 * (1 + |(j : ℝ)|) * r at hd
    simpa only [one_mul] using hd
  calc
    _ ≤ a * (C * trainScale P ε j ^ beta p / r) :=
      mul_le_mul_of_nonneg_left hu ha
    _ = (a * C * ε ^ beta p * P.ratio ^ (-beta p * (j : ℝ))) * (1 / r) := by
      rw [train_scale_rpow p P hT ε hε j]
      ring
    _ ≤ (a * C * ε ^ beta p * P.ratio ^ (-beta p * (j : ℝ))) *
        (4 * (1 + |(j : ℝ)|) / d) :=
      mul_le_mul_of_nonneg_left hdiv
        (mul_nonneg (mul_nonneg (mul_nonneg ha hC.le) (Real.rpow_nonneg hε.le _))
          (Real.rpow_nonneg hT.2.2.ratio_pos.le _))
    _ = _ := by dsimp [d, trainBackground, trainBackgroundFactor]; ring

/-- One of the two fixed packets gives the background lower bound in every cell. -/
theorem train_cell_background_lower (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (i : ℤ) (x : E3),
      x ∈ trainCell i →
      c * trainBackground p ε i ≤ trainSum p P ε x - trainPacket p P ε i x := by
  obtain ⟨c, C, hc, _, hcore⟩ := train_core_envelope p P hT
  let B := min (c * trainAmplitude p 0)
    (c * trainAmplitude p 1 * P.ratio ^ (-beta p))
  let K := 4 + P.ratio⁻¹
  have hκ := hT.2.2.ratio_pos
  have ha₀ := (train_amplitude_bounds p P hT 0).1
  have ha₁ := (train_amplitude_bounds p P hT 1).1
  have hB : 0 < B := lt_min (mul_pos hc ha₀)
    (mul_pos (mul_pos hc ha₁) (Real.rpow_pos_of_pos hκ _))
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨B / K, div_pos hB hK, ?_⟩
  intro ε hε hε1 i x hx
  let j : ℤ := if i = 0 then 1 else 0
  have hji : j ≠ i := by
    dsimp [j]
    split <;> omega
  have hj : j = 0 ∨ j = 1 := by
    dsimp [j]
    split <;> simp
  have hjabs : |(j : ℝ)| ≤ 1 := by rcases hj with h | h <;> simp [h]
  have hs : 0 < trainScale P ε j :=
    (train_coefficients_positive p P hT ε hε j).2.2
  have ha : 0 < trainAmplitude p j := (train_amplitude_bounds p P hT j).1
  have hsle : trainScale P ε j ≤ 1 + P.ratio⁻¹ := by
    rcases hj with h | h
    · rw [h]
      simp only [trainScale, neg_zero, zpow_zero, mul_one]
      linarith only [hε1, inv_pos.mpr hκ]
    · rw [h]
      simp only [trainScale, zpow_neg, zpow_one]
      have h := mul_le_mul_of_nonneg_right hε1 (inv_nonneg.mpr hκ.le)
      linarith only [h]
  have hden : trainScale P ε j + ‖x - trainCenter j‖ ≤ K * (1 + |(i : ℝ)|) := by
    dsimp [K]
    nlinarith only [hsle, train_cell_distance_upper i j x hx, hjabs,
      abs_nonneg (i : ℝ), mul_nonneg (inv_nonneg.mpr hκ.le) (abs_nonneg (i : ℝ))]
  have hnum : B ≤ c * trainAmplitude p j * P.ratio ^ (-beta p * (j : ℝ)) := by
    rcases hj with h | h
    · rw [h]
      simp only [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one]
      exact min_le_left _ _
    · rw [h]
      simp only [Int.cast_one, mul_one]
      exact min_le_right _ _
  have hterm : B / K * trainBackground p ε i ≤ trainPacket p P ε j x := by
    have hb : 0 < 1 + |(i : ℝ)| := by positivity
    calc
      _ = (B * ε ^ beta p) / (K * (1 + |(i : ℝ)|)) := by
        unfold trainBackground trainBackgroundFactor
        field_simp [hK.ne', hb.ne']
      _ ≤ (B * ε ^ beta p) / (trainScale P ε j + ‖x - trainCenter j‖) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ (c * trainAmplitude p j * P.ratio ^ (-beta p * (j : ℝ)) * ε ^ beta p) /
          (trainScale P ε j + ‖x - trainCenter j‖) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity))
          (by positivity)
      _ = trainAmplitude p j * (c * trainScale P ε j ^ beta p /
          (trainScale P ε j + ‖x - trainCenter j‖)) := by
        rw [train_scale_rpow p P hT ε hε j]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcore ε hε hε1 j x).1 ha.le
  have hsum := trainEstimates_normal_summable _
    (train_local_summability p P hT ε ⟨hε, hε1⟩).1
    (fun l y => (trainEstimates_packet_pos p P hT ε hε l y).le) x
  obtain ⟨hsum', he⟩ := train_tsum_excluding (fun l => trainPacket p P ε l x) hsum i
  change B / K * trainBackground p ε i ≤
    (∑' l, trainPacket p P ε l x) - trainPacket p P ε i x
  rw [he]
  have hh := hsum'.le_tsum j (fun l _ => by
    split
    · exact le_rfl
    · exact (trainEstimates_packet_pos p P hT ε hε l x).le)
  rw [if_neg hji] at hh
  exact hterm.trans hh

/-- Both backgrounds have the same summable upper bound after omitting the own index. -/
theorem train_cell_background_upper (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (i : ℤ) (x : E3),
      x ∈ trainCell i →
      trainSum p P ε x - trainPacket p P ε i x ≤ C * trainBackground p ε i ∧
      trainEnvelope p P ε x - trainWeight p P i * trainCore p P ε i x ≤
        C * trainBackground p ε i := by
  obtain ⟨F, hF, hFn, hcoeff⟩ := train_background_moment p P hT
  obtain ⟨c, C, hc, hC, hcore⟩ := train_core_envelope p P hT
  let K := 1 + 4 * C * (∑' j, F j)
  have hsum : 0 ≤ ∑' j, F j := tsum_nonneg hFn
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro ε hε hε1 i x hx
  have hb : 0 < trainBackground p ε i := by
    unfold trainBackground trainBackgroundFactor
    positivity
  let A := 4 * C * trainBackground p ε i
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbound (a : ℤ → ℝ) (ha : ∀ j, 0 ≤ a j)
      (hs : Summable (fun j => a j * trainCore p P ε j x))
      (hcoeff : ∀ j, a j * P.ratio ^ (-beta p * (j : ℝ)) *
        (1 + |(j : ℝ)|) ≤ F j) :
      (∑' j, a j * trainCore p P ε j x) - a i * trainCore p P ε i x ≤
        K * trainBackground p ε i := by
    obtain ⟨hs', he⟩ := train_tsum_excluding
      (fun j => a j * trainCore p P ε j x) hs i
    rw [he]
    have hu (j : ℤ) : (if j = i then 0 else a j * trainCore p P ε j x) ≤ A * F j := by
      by_cases hj : j = i
      · rw [if_pos hj]
        exact mul_nonneg hA (hFn j)
      · rw [if_neg hj]
        exact (train_cell_term_upper p P hT C ε hC hε i j x hx hj (a j) (ha j)
          (hcore ε hε hε1 j x).2).trans
          (mul_le_mul_of_nonneg_left (hcoeff j) hA)
    calc
      _ ≤ ∑' j, A * F j := hs'.tsum_le_tsum hu (hF.mul_left A)
      _ = A * (∑' j, F j) := tsum_mul_left
      _ ≤ K * trainBackground p ε i := by
        dsimp [A, K]
        nlinarith only [hb.le]
  have hS := trainEstimates_normal_summable _
    (train_local_summability p P hT ε ⟨hε, hε1⟩).1
    (fun j y => (trainEstimates_packet_pos p P hT ε hε j y).le) x
  have hE := (train_pointwise_summability p P hT ε ⟨hε, hε1⟩ 0 x).2.1
  exact ⟨hbound (trainAmplitude p) (fun j => (train_amplitude_bounds p P hT j).1.le)
    hS (fun j => (hcoeff j).1),
    hbound (trainWeight p P)
      (fun j => (train_coefficients_positive p P hT ε hε j).2.1.le) hE
      (fun j => (hcoeff j).2)⟩

/-- The background in every cell has uniform two-sided packet bounds. -/
theorem train_cell_background_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (i : ℤ) (x : E3),
        x ∈ trainCell i →
        c * trainBackground p ε i ≤ trainSum p P ε x - trainPacket p P ε i x ∧
        trainSum p P ε x - trainPacket p P ε i x ≤ C * trainBackground p ε i ∧
        trainEnvelope p P ε x - trainWeight p P i * trainCore p P ε i x ≤
          C * trainBackground p ε i := by
  obtain ⟨c, hc, hlo⟩ := train_cell_background_lower p P hT
  obtain ⟨C, hC, hhi⟩ := train_cell_background_upper p P hT
  refine ⟨c, C + c + 1, hc, by linarith, ?_⟩
  intro ε hε hε1 i x hx
  have hb : 0 ≤ trainBackground p ε i := by
    unfold trainBackground trainBackgroundFactor
    positivity
  have h := hhi ε hε hε1 i x hx
  have he : C * trainBackground p ε i ≤ (C + c + 1) * trainBackground p ε i :=
    mul_le_mul_of_nonneg_right (by linarith) hb
  exact ⟨hlo ε hε hε1 i x hx, h.1.trans he, h.2.trans he⟩

/-- Outside all cells the packet and envelope sums have Newtonian decay. -/
theorem train_exterior_background_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : E3,
        (∀ i : ℤ, x ∉ trainCell i) →
        c * ε ^ beta p / (1 + ‖x‖) ≤ trainSum p P ε x ∧
        trainSum p P ε x ≤ C * ε ^ beta p / (1 + ‖x‖) ∧
        trainEnvelope p P ε x ≤ C * ε ^ beta p / (1 + ‖x‖) := by
  obtain ⟨c, C, hc, hC, hcore⟩ := train_core_envelope p P hT
  have hκ := hT.2.2.ratio_pos
  have hβ : 0 < beta p := by
    have h := (train_exponent_bounds p P hT).2.2.1
    linarith
  let D : ℤ → ℝ := fun j =>
    if 0 ≤ j then 1 else trainAmplitude p j ^ trainTheta
  let F : ℤ → ℝ := fun j =>
    D j * P.ratio ^ (-beta p * (j : ℝ)) * (1 + |(j : ℝ)|)
  have hF : Summable F := by
    simpa only [F, D, Real.rpow_one] using
      train_index_moment_summable p P hT trainTheta (beta p) 1
        (by norm_num [trainTheta]) hβ zero_le_one
  have hD (j : ℤ) : 0 ≤ D j := by
    unfold D
    split
    · exact zero_le_one
    · exact Real.rpow_nonneg (train_amplitude_bounds p P hT j).1.le _
  have hFn (j : ℤ) : 0 ≤ F j :=
    mul_nonneg (mul_nonneg (hD j) (Real.rpow_nonneg hκ.le _)) (by positivity)
  have hcoeff (j : ℤ) : trainAmplitude p j ≤ D j ∧ trainWeight p P j ≤ D j := by
    obtain ⟨ha, ha1⟩ := train_amplitude_bounds p P hT j
    by_cases hj : 0 ≤ j
    · simp only [D, if_pos hj]
      refine ⟨ha1, ?_⟩
      rw [trainWeight, if_pos hj, ← Real.rpow_intCast]
      exact Real.rpow_le_one (train_eta_pos p P hT).le
        (train_eta_bounds p P hT).2.le (by exact_mod_cast hj)
    · simp only [D, trainWeight, if_neg hj]
      refine ⟨?_, le_rfl⟩
      calc
        trainAmplitude p j = trainAmplitude p j ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ha ha1 (by norm_num [trainTheta])
  let c₀ := trainAmplitude p 0 * c
  have hc₀ : 0 < c₀ := mul_pos (train_amplitude_bounds p P hT 0).1 hc
  let K := c₀ + 1 + 17 * C * (∑' j : ℤ, F j)
  have hsum : 0 ≤ ∑' j : ℤ, F j := tsum_nonneg hFn
  have hK : c₀ < K := by
    dsimp [K]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17) hC.le) hsum]
  refine ⟨c₀, K, hc₀, hK, ?_⟩
  intro ε hε hε1 x hx
  have he : 0 < ε ∧ ε ≤ 1 := ⟨hε, hε1⟩
  have hεβ : 0 < ε ^ beta p := Real.rpow_pos_of_pos hε _
  let A := 17 * C * ε ^ beta p / (1 + ‖x‖)
  have hterm (j : ℤ) (d : ℝ) (hd : 0 ≤ d) (hle : d ≤ D j) :
      d * trainCore p P ε j x ≤ A * F j := by
    let r := ‖x - trainCenter j‖
    have hr : 1 / 16 ≤ r := by
      have h := hx j
      rw [trainCell, Metric.mem_ball, dist_eq_norm, trainCellRadius] at h
      exact le_of_not_gt h
    have hr0 : 0 < r := by linarith
    have hs := (train_coefficients_positive p P hT ε hε j).2.2
    have hcenter : ‖trainCenter j‖ = |(j : ℝ)| := by
      rw [trainCenter, norm_smul, Real.norm_eq_abs, (by simp [shift] : ‖shift‖ = 1),
        mul_one]
    have htri : ‖x‖ ≤ r + |(j : ℝ)| := by
      calc
        ‖x‖ = ‖(x - trainCenter j) + trainCenter j‖ := by rw [sub_add_cancel]
        _ ≤ r + ‖trainCenter j‖ := norm_add_le _ _
        _ = _ := by rw [hcenter]
    have hdist : 1 + ‖x‖ ≤ (1 + |(j : ℝ)|) * (17 * r) := by
      calc
        _ ≤ (1 + |(j : ℝ)|) * (1 + r) :=
          by nlinarith only [htri, mul_nonneg (abs_nonneg (j : ℝ)) hr0.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdiv : 1 / r ≤ 17 * (1 + |(j : ℝ)|) / (1 + ‖x‖) := by
      apply (div_le_div_iff₀ hr0 (by positivity)).2
      nlinarith only [hdist]
    have hscale : trainScale P ε j ^ beta p =
        ε ^ beta p * P.ratio ^ (-beta p * (j : ℝ)) := by
      unfold trainScale
      rw [← Real.rpow_intCast P.ratio (-j), Int.cast_neg,
        Real.mul_rpow hε.le (Real.rpow_nonneg hκ.le _), ← Real.rpow_mul hκ.le]
      have h : -(j : ℝ) * beta p = -beta p * (j : ℝ) := by ring
      rw [h]
    have hupper : trainCore p P ε j x ≤ C * trainScale P ε j ^ beta p / r :=
      (hcore ε hε hε1 j x).2.trans
        (div_le_div_of_nonneg_left (by positivity) hr0 (le_add_of_nonneg_left hs.le))
    have hDj := hD j
    have hcoef : d * C * ε ^ beta p * P.ratio ^ (-beta p * (j : ℝ)) ≤
        D j * C * ε ^ beta p * P.ratio ^ (-beta p * (j : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hC.le) hεβ.le)
        (Real.rpow_nonneg hκ.le _)
    calc
      _ ≤ d * (C * trainScale P ε j ^ beta p / r) :=
        mul_le_mul_of_nonneg_left hupper hd
      _ = (d * C * ε ^ beta p * P.ratio ^ (-beta p * (j : ℝ))) * (1 / r) := by
        rw [hscale]
        ring
      _ ≤ (D j * C * ε ^ beta p * P.ratio ^ (-beta p * (j : ℝ))) *
          (17 * (1 + |(j : ℝ)|) / (1 + ‖x‖)) :=
        mul_le_mul hcoef hdiv (by positivity) (by positivity)
      _ = A * F j := by dsimp [A, F]; ring
  have hS := trainEstimates_normal_summable _
    (train_local_summability p P hT ε he).1
    (fun j y => (trainEstimates_packet_pos p P hT ε hε j y).le) x
  have hE := (train_pointwise_summability p P hT ε he 0 x).2.1
  have hSle := hS.tsum_le_tsum
    (fun j => hterm j (trainAmplitude p j) (train_amplitude_bounds p P hT j).1.le
      (hcoeff j).1) (hF.mul_left A)
  have hEle := hE.tsum_le_tsum
    (fun j => hterm j (trainWeight p P j)
      (train_coefficients_positive p P hT ε hε j).2.1.le (hcoeff j).2)
    (hF.mul_left A)
  rw [tsum_mul_left] at hSle hEle
  have hupper : A * (∑' j : ℤ, F j) ≤ K * ε ^ beta p / (1 + ‖x‖) := by
    calc
      _ = (17 * C * (∑' j : ℤ, F j)) * ε ^ beta p / (1 + ‖x‖) := by
        dsimp [A]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hεβ.le) (by positivity)
  have hzero : c₀ * ε ^ beta p / (1 + ‖x‖) ≤ trainPacket p P ε 0 x := by
    have ha := (train_amplitude_bounds p P hT 0).1
    have h := (hcore ε hε hε1 0 x).1
    simp only [trainScale, neg_zero, zpow_zero, mul_one, trainCenter, Int.cast_zero,
      zero_smul, sub_zero] at h
    unfold trainPacket
    calc
      _ = trainAmplitude p 0 * (c * ε ^ beta p / (1 + ‖x‖)) := by dsimp [c₀]; ring
      _ ≤ trainAmplitude p 0 * (c * ε ^ beta p / (ε + ‖x‖)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) ha.le
      _ ≤ _ := mul_le_mul_of_nonneg_left h ha.le
  exact ⟨hzero.trans (hS.le_tsum 0
    (fun j _ => (trainEstimates_packet_pos p P hT ε hε j x).le)),
    hSle.trans hupper, hEle.trans hupper⟩

/-- Every packet is bounded by the total train, by summability and positivity. -/
theorem train_packet_le_sum (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (i : ℤ) (x : E3) : trainPacket p P ε i x ≤ trainSum p P ε x := by
  have hs := trainEstimates_normal_summable _ (train_local_summability p P hT ε hε).1
    (fun j y => (trainEstimates_packet_pos p P hT ε hε.1 j y).le) x
  exact hs.le_tsum i (fun j _ => (trainEstimates_packet_pos p P hT ε hε.1 j x).le)

/-- The total train is positive. -/
theorem train_sum_pos (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (x : E3) :
    0 < trainSum p P ε x :=
  (trainEstimates_packet_pos p P hT ε hε.1 0 x).trans_le
    (train_packet_le_sum p P hT ε hε 0 x)

/-- The envelope is nonnegative, since every summand is positive. -/
theorem train_envelope_nonneg (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (x : E3) :
    0 ≤ trainEnvelope p P ε x := by
  unfold trainEnvelope
  exact tsum_nonneg (fun j => mul_nonneg
    (train_coefficients_positive p P hT ε hε j).2.1.le
    (trainEstimates_core_pos p P hT ε hε j x).le)

/-- The denominator dominates the power of every individual packet. -/
theorem train_packet_power_le_denominator (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (i : ℤ) (x : E3) :
    trainPacket p P ε i x ^ p ≤ trainDenominator p P ε x := by
  have hn (j : ℤ) (y : E3) : 0 ≤ trainPacket p P ε j y ^ p :=
    Real.rpow_nonneg (trainEstimates_packet_pos p P hT ε hε.1 j y).le _
  have hs := trainEstimates_normal_summable _
    (train_denominator_properties p P hT ε hε).1 hn x
  exact hs.le_tsum i (fun j _ => hn j x)

/-- The denominator cannot exceed the power of the positive packet sum. -/
theorem train_denominator_le_sum_power (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (x : E3) :
    trainDenominator p P ε x ≤ trainSum p P ε x ^ p := by
  have hp : 0 ≤ p - 1 := by linarith [hT.1.1]
  have hs := trainEstimates_normal_summable _ (train_local_summability p P hT ε hε).1
    (fun j y => (trainEstimates_packet_pos p P hT ε hε.1 j y).le) x
  have hn (j : ℤ) (y : E3) : 0 ≤ trainPacket p P ε j y ^ p :=
    Real.rpow_nonneg (trainEstimates_packet_pos p P hT ε hε.1 j y).le _
  have hd := trainEstimates_normal_summable _
    (train_denominator_properties p P hT ε hε).1 hn x
  have hterm (j : ℤ) : trainPacket p P ε j x ^ p ≤
      trainPacket p P ε j x * trainSum p P ε x ^ (p - 1) := by
    have hj := trainEstimates_packet_pos p P hT ε hε.1 j x
    calc
      _ = trainPacket p P ε j x ^ (p - 1) * trainPacket p P ε j x := by
        rw [← Real.rpow_add_one hj.ne', sub_add_cancel]
      _ ≤ trainSum p P ε x ^ (p - 1) * trainPacket p P ε j x :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hj.le (train_packet_le_sum p P hT ε hε j x) hp) hj.le
      _ = _ := mul_comm _ _
  calc
    trainDenominator p P ε x ≤
        ∑' j : ℤ, trainPacket p P ε j x * trainSum p P ε x ^ (p - 1) :=
      hd.tsum_le_tsum hterm (hs.mul_right _)
    _ = trainSum p P ε x ^ p := by
      rw [tsum_mul_right]
      change trainSum p P ε x * trainSum p P ε x ^ (p - 1) = _
      rw [mul_comm, ← Real.rpow_add_one (train_sum_pos p P hT ε hε x).ne',
        sub_add_cancel]

/-- The common polynomial background is positive. -/
theorem train_background_pos (p : ℝ) (ε : ℝ) (hε : 0 < ε) (i : ℤ) :
    0 < trainBackground p ε i := by
  unfold trainBackground trainBackgroundFactor
  positivity

/-- The zeroth packet supplies a uniform global inverse-radius lower bound. -/
theorem train_zero_packet_lower (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : E3,
      c * ε ^ beta p / (1 + ‖x‖) ≤ trainPacket p P ε 0 x := by
  obtain ⟨c, C, hc, hC, hcore⟩ := train_core_envelope p P hT
  have ha := (train_coefficients_positive p P hT 1 zero_lt_one 0).1
  refine ⟨trainAmplitude p 0 * c, mul_pos ha hc, ?_⟩
  intro ε hε hε1 x
  have h := (hcore ε hε hε1 0 x).1
  simp only [trainScale, neg_zero, zpow_zero, mul_one, trainCenter, Int.cast_zero,
    zero_smul, sub_zero] at h
  unfold trainPacket
  calc
    _ = trainAmplitude p 0 * (c * ε ^ beta p / (1 + ‖x‖)) := by ring
    _ ≤ trainAmplitude p 0 * (c * ε ^ beta p / (ε + ‖x‖)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) ha.le
    _ ≤ _ := mul_le_mul_of_nonneg_left h ha.le

/-- The norm of a point in a cell is bounded by the index and the cell radius. -/
theorem train_cell_norm_le (i : ℤ) (x : E3) (hx : x ∈ trainCell i) :
    1 + ‖x‖ ≤ 2 * (1 + |(i : ℝ)|) := by
  have hs : ‖shift‖ = 1 := by simp [shift]
  have hc : ‖trainCenter i‖ = |(i : ℝ)| := by
    rw [trainCenter, norm_smul, hs, mul_one, Real.norm_eq_abs]
  have hn : ‖x - trainCenter i‖ < trainCellRadius := by
    simpa only [trainCell, Metric.mem_ball, dist_eq_norm] using hx
  have htri : ‖x‖ ≤ ‖x - trainCenter i‖ + ‖trainCenter i‖ := by
    calc
      ‖x‖ = ‖(x - trainCenter i) + trainCenter i‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [hc] at htri
  norm_num [trainCellRadius] at hn
  linarith [abs_nonneg (i : ℝ)]

/-- The background is controlled by the zeroth packet throughout every cell. -/
theorem train_cell_background_le_zero_packet (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ i : ℤ, ∀ x : E3,
      x ∈ trainCell i → trainBackground p ε i ≤ C * trainPacket p P ε 0 x := by
  obtain ⟨c, hc, h⟩ := train_zero_packet_lower p P hT
  refine ⟨2 / c, by positivity, ?_⟩
  intro ε hε hε1 i x hx
  have hnorm := train_cell_norm_le i x hx
  have hpos : 0 < 1 + ‖x‖ := by positivity
  have hfactor : 0 < 1 + |(i : ℝ)| := by positivity
  unfold trainBackground trainBackgroundFactor
  calc
    ε ^ beta p * (1 + |(i : ℝ)|)⁻¹ =
        2 * ε ^ beta p / (2 * (1 + |(i : ℝ)|)) := by
      field_simp [hfactor.ne']
    _ ≤ 2 * ε ^ beta p / (1 + ‖x‖) :=
      div_le_div_of_nonneg_left (by positivity) hpos hnorm
    _ = (2 / c) * (c * ε ^ beta p / (1 + ‖x‖)) := by
      field_simp [hc.ne', hpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (h ε hε hε1 x) (by positivity)

/-- The pth power of the total packet sum is comparable to its denominator. -/
theorem train_denominator_comparison (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : E3,
      trainDenominator p P ε x ≤ trainSum p P ε x ^ p ∧
      trainSum p P ε x ^ p ≤ C * trainDenominator p P ε x := by
  obtain ⟨c, C, hc, hC, hcell⟩ := train_cell_background_bounds p P hT
  obtain ⟨d, E, hd, hE, hext⟩ := train_exterior_background_bounds p P hT
  obtain ⟨B, hB, hb⟩ := train_cell_background_le_zero_packet p P hT
  obtain ⟨k, hk, hzero⟩ := train_zero_packet_lower p P hT
  let K : ℝ := 1 + C * B + E / k
  have hC0 : 0 < C := hc.trans hC
  have hE0 : 0 < E := hd.trans hE
  have hK : 0 < K := by dsimp [K]; positivity
  have hp : 0 ≤ p := by linarith [hT.1.1]
  refine ⟨K ^ p, Real.rpow_pos_of_pos hK _, ?_⟩
  intro ε hε0 hε1 x
  have hε : 0 < ε ∧ ε ≤ 1 := ⟨hε0, hε1⟩
  refine ⟨train_denominator_le_sum_power p P hT ε hε x, ?_⟩
  have h0 := trainEstimates_packet_pos p P hT ε hε.1 0 x
  have hd0 := train_packet_power_le_denominator p P hT ε hε 0 x
  by_cases h : ∃ i : ℤ, x ∈ trainCell i
  · obtain ⟨i, hi⟩ := h
    let M := max (trainPacket p P ε i x) (trainPacket p P ε 0 x)
    have hM : 0 < M := h0.trans_le (le_max_right _ _)
    have hMi : trainPacket p P ε i x ≤ M := le_max_left _ _
    have hM0 : trainPacket p P ε 0 x ≤ M := le_max_right _ _
    have hback := (hcell ε hε.1 hε.2 i x hi).2.1
    have hback0 := mul_le_mul_of_nonneg_left (hb ε hε.1 hε.2 i x hi) hC0.le
    have hS : trainSum p P ε x ≤ K * M := by
      calc
        _ ≤ trainPacket p P ε i x + C * trainBackground p ε i := by linarith
        _ ≤ M + C * (B * trainPacket p P ε 0 x) := add_le_add hMi hback0
        _ ≤ M + C * (B * M) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hM0 hB.le) hC0.le)
        _ ≤ K * M := by
          calc
            M + C * (B * M) = (1 + C * B) * M := by ring
            _ ≤ K * M := mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right (div_nonneg hE0.le hk.le)) hM.le
    have hMD : M ^ p ≤ trainDenominator p P ε x := by
      dsimp [M]
      rw [Real.rpow_max (trainEstimates_packet_pos p P hT ε hε.1 i x).le h0.le hp]
      exact max_le (train_packet_power_le_denominator p P hT ε hε i x) hd0
    calc
      _ ≤ (K * M) ^ p :=
        Real.rpow_le_rpow (train_sum_pos p P hT ε hε x).le hS hp
      _ = K ^ p * M ^ p := Real.mul_rpow hK.le hM.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hMD (Real.rpow_nonneg hK.le _)
  · have hnc : ∀ i : ℤ, x ∉ trainCell i := fun i hi => h ⟨i, hi⟩
    have hS := (hext ε hε.1 hε.2 x hnc).2.1
    have hz := hzero ε hε.1 hε.2 x
    have hSK : trainSum p P ε x ≤ K * trainPacket p P ε 0 x := by
      calc
        _ ≤ E * ε ^ beta p / (1 + ‖x‖) := hS
        _ = (E / k) * (k * ε ^ beta p / (1 + ‖x‖)) := by
          field_simp [hk.ne', (by positivity : 1 + ‖x‖ ≠ 0)]
        _ ≤ (E / k) * trainPacket p P ε 0 x :=
          mul_le_mul_of_nonneg_left hz (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [mul_pos hC0 hB]) h0.le
    calc
      _ ≤ (K * trainPacket p P ε 0 x) ^ p :=
        Real.rpow_le_rpow (train_sum_pos p P hT ε hε x).le hSK hp
      _ = K ^ p * trainPacket p P ε 0 x ^ p := Real.mul_rpow hK.le h0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hd0 (Real.rpow_nonneg hK.le _)

/-- The relative error amplification at a weak packet, capped by the background. -/
def relativeErrorFactor (p : ℝ) (P : ProfileData) (ε : ℝ)
    (i : ℤ) (x : E3) : ℝ :=
  trainWeight p P i / trainAmplitude p i *
    min 1 (trainPacket p P ε i x / trainBackground p ε i)

/-- A ratio to a positive sum is bounded by the capped ratio to its background. -/
theorem train_ratio_le_cap (a b S c : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : 0 < c) (hS : 0 < S) (haS : a ≤ S) (hbS : c * b ≤ S) :
    a / S ≤ (1 + c⁻¹) * min 1 (a / b) := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  by_cases h : a / b ≤ 1
  · rw [min_eq_right h]
    calc
      _ ≤ a / (c * b) := div_le_div_of_nonneg_left ha (mul_pos hc hb) hbS
      _ = c⁻¹ * (a / b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg ha hb.le)
  · rw [min_eq_left (le_of_not_ge h), mul_one]
    have hle : a / S ≤ 1 := (div_le_iff₀ hS).2 (by simpa only [one_mul] using haS)
    exact hle.trans (le_add_of_nonneg_right hci.le)

/-- Relative error amplification is controlled on cells and in the exterior. -/
theorem train_relative_error_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ (i : ℤ) (x : E3), x ∈ trainCell i →
        trainEnvelope p P ε x / trainSum p P ε x ≤
          C * (1 + relativeErrorFactor p P ε i x)) ∧
      (∀ x : E3, (∀ i : ℤ, x ∉ trainCell i) →
        trainEnvelope p P ε x / trainSum p P ε x ≤ C) := by
  obtain ⟨c, C, hc, hC, hcell⟩ := train_cell_background_bounds p P hT
  obtain ⟨d, E, hd, hE, hext⟩ := train_exterior_background_bounds p P hT
  have hC0 : 0 < C := hc.trans hC
  have hE0 : 0 < E := hd.trans hE
  let K : ℝ := 1 + c⁻¹ + C / c + E / d
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro ε hε0 hε1
  have hε : 0 < ε ∧ ε ≤ 1 := ⟨hε0, hε1⟩
  constructor
  · intro i x hx
    let a := trainPacket p P ε i x
    let b := trainBackground p ε i
    let S := trainSum p P ε x
    let Q := trainWeight p P i / trainAmplitude p i
    have ha : 0 < a := trainEstimates_packet_pos p P hT ε hε.1 i x
    have hb : 0 < b := train_background_pos p ε hε.1 i
    have hS : 0 < S := train_sum_pos p P hT ε hε x
    have hQ : 0 < Q := div_pos
      (train_coefficients_positive p P hT ε hε.1 i).2.1
      (train_coefficients_positive p P hT ε hε.1 i).1
    have haS : a ≤ S := train_packet_le_sum p P hT ε hε i x
    have h := hcell ε hε.1 hε.2 i x hx
    have hcS : c * b ≤ S := by
      have hh : c * b ≤ S - a := h.1
      linarith
    have hE' : trainEnvelope p P ε x ≤ Q * a + C * b := by
      have he : Q * a = trainWeight p P i * trainCore p P ε i x := by
        dsimp [Q, a, trainPacket]
        field_simp [(train_coefficients_positive p P hT ε hε.1 i).1.ne']
      rw [he]
      linarith [h.2.2]
    have hratio := train_ratio_le_cap a b S c ha.le hb hc hS haS hcS
    have hbg : b / S ≤ 1 / c := by
      calc
        _ ≤ b / (c * b) := div_le_div_of_nonneg_left hb.le (mul_pos hc hb) hcS
        _ = _ := by field_simp [hc.ne', hb.ne']
    let R := min 1 (a / b)
    have hR : 0 ≤ R := le_min zero_le_one (div_nonneg ha.le hb.le)
    have hK1 : 1 + c⁻¹ ≤ K := by
      dsimp [K]
      linarith [div_nonneg hC0.le hc.le, div_nonneg hE0.le hd.le]
    have hK2 : C / c ≤ K := by
      dsimp [K]
      linarith [inv_nonneg.mpr hc.le, div_nonneg hE0.le hd.le]
    change trainEnvelope p P ε x / S ≤ K * (1 + Q * R)
    calc
      _ ≤ (Q * a + C * b) / S := (div_le_div_iff_of_pos_right hS).2 hE'
      _ = Q * (a / S) + C * (b / S) := by ring
      _ ≤ Q * ((1 + c⁻¹) * R) + C * (1 / c) := add_le_add
        (mul_le_mul_of_nonneg_left hratio hQ.le)
        (mul_le_mul_of_nonneg_left hbg hC0.le)
      _ = (1 + c⁻¹) * (Q * R) + C / c := by ring
      _ ≤ K * (Q * R) + K :=
        add_le_add (mul_le_mul_of_nonneg_right hK1 (mul_nonneg hQ.le hR)) hK2
      _ = _ := by ring
  · intro x hx
    have h := hext ε hε.1 hε.2 x hx
    have hS := train_sum_pos p P hT ε hε x
    have hb : 0 < ε ^ beta p / (1 + ‖x‖) := by positivity
    have hlow : d * (ε ^ beta p / (1 + ‖x‖)) ≤ trainSum p P ε x := by
      simpa only [mul_div_assoc] using h.1
    have hu : trainEnvelope p P ε x ≤ E * (ε ^ beta p / (1 + ‖x‖)) := by
      simpa only [mul_div_assoc] using h.2.2
    calc
      _ ≤ (E * (ε ^ beta p / (1 + ‖x‖))) / trainSum p P ε x :=
        (div_le_div_iff_of_pos_right hS).2 hu
      _ ≤ (E * (ε ^ beta p / (1 + ‖x‖))) /
          (d * (ε ^ beta p / (1 + ‖x‖))) :=
        div_le_div_of_nonneg_left (mul_nonneg hE0.le hb.le) (mul_pos hd hb) hlow
      _ = E / d := by field_simp [hd.ne', hb.ne']
      _ ≤ K := by
        dsimp [K]
        linarith [inv_nonneg.mpr hc.le, div_nonneg hC0.le hc.le]

/-- The dimensionless height of a packet relative to its background. -/
def ownCapHeight (p : ℝ) (P : ProfileData) (ε : ℝ) (i : ℤ) : ℝ :=
  trainAmplitude p i * trainScale P ε i ^ (-alpha p) /
    trainBackground p ε i

/-- The inverse cap height separates the physical scale and the packet index. -/
theorem trainEstimates_cap_factor (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (i : ℤ) :
    ownCapHeight p P ε i ^ (-trainZeta) =
      ε ^ trainZeta * trainAmplitude p i ^ (-trainZeta) *
        P.ratio ^ (-alpha p * (i : ℝ) / 4) *
        trainBackgroundFactor i ^ trainZeta := by
  have ha := (train_coefficients_positive p P hT ε hε i).1
  have hr := hT.2.2.ratio_pos
  have hf : 0 < trainBackgroundFactor i := by
    unfold trainBackgroundFactor
    positivity
  have hscale : trainScale P ε i ^ (-alpha p) =
      ε ^ (-alpha p) * P.ratio ^ (alpha p * (i : ℝ)) := by
    unfold trainScale
    rw [← Real.rpow_intCast P.ratio (-i), Int.cast_neg,
      Real.mul_rpow hε.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    have he : -(i : ℝ) * -alpha p = alpha p * (i : ℝ) := by ring
    rw [he]
  have hεb : ε ^ (-alpha p) / ε ^ beta p = ε ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_sub hε]
    congr 1
    unfold beta
    ring
  have hheight : ownCapHeight p P ε i =
      trainAmplitude p i * ε ^ (-(1 : ℝ)) * P.ratio ^ (alpha p * (i : ℝ)) /
        trainBackgroundFactor i := by
    unfold ownCapHeight trainBackground
    rw [hscale, ← hεb]
    have hb : 0 < ε ^ beta p := Real.rpow_pos_of_pos hε _
    field_simp [hf.ne', hb.ne']
  have hE : 0 < ε ^ (-(1 : ℝ)) := Real.rpow_pos_of_pos hε _
  have hR : 0 < P.ratio ^ (alpha p * (i : ℝ)) := Real.rpow_pos_of_pos hr _
  rw [hheight, Real.div_rpow (mul_pos (mul_pos ha hE) hR).le hf.le,
    Real.mul_rpow (mul_pos ha hE).le hR.le, Real.mul_rpow ha.le hE.le,
    ← Real.rpow_mul hε.le, ← Real.rpow_mul hr.le]
  have he : -(1 : ℝ) * -trainZeta = trainZeta := by ring
  have hRexp : alpha p * (i : ℝ) * -trainZeta = -alpha p * (i : ℝ) / 4 := by
    unfold trainZeta
    ring
  rw [he, hRexp, div_eq_mul_inv, ← Real.rpow_neg hf.le, neg_neg]
  ring

/-- The capped own-cell source used in residual and derivative estimates. -/
def ownCapSource (p : ℝ) (P : ProfileData) (ε : ℝ)
    (i : ℤ) (x : E3) : ℝ :=
  trainPacket p P ε i x ^ p *
    min 1 (trainBackground p ε i / trainPacket p P ε i x)

/-- A capped positive ratio is dominated by its quarter power. -/
theorem train_min_le_quarter_power (b : ℝ) (hb : 0 < b) :
    min 1 b ≤ b ^ trainZeta := by
  by_cases h : b ≤ 1
  · rw [min_eq_right h]
    calc
      b = b ^ (1 : ℝ) := (Real.rpow_one b).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hb h (by norm_num [trainZeta])
  · rw [min_eq_left (le_of_not_ge h)]
    exact Real.one_le_rpow (le_of_not_ge h) (by norm_num [trainZeta])

/-- The cap source in normalized coordinates has a uniform inverse-power majorant. -/
theorem train_cap_normalized_bound (p A B C v : ℝ) (hA : 0 < A)
    (hB : 0 < B) (hC : 0 < C) (hv : 0 < v) (hp : 3 < p - trainZeta)
    (r : ℝ) (hr : 0 ≤ r) (h : v ≤ C / (1 + r)) :
    (A * v) ^ p * min 1 (B / (A * v)) ≤
      A ^ p * (A / B) ^ (-trainZeta) * C ^ (p - trainZeta) *
        (1 + r) ^ (-(p - trainZeta)) := by
  have hAB : 0 < A / B := div_pos hA hB
  have hratio : B / (A * v) = (A / B)⁻¹ * v⁻¹ := by
    field_simp [hA.ne', hB.ne', hv.ne']
  have hpow : (B / (A * v)) ^ trainZeta =
      (A / B) ^ (-trainZeta) * v ^ (-trainZeta) := by
    rw [hratio, Real.mul_rpow (inv_nonneg.mpr hAB.le) (inv_nonneg.mpr hv.le),
      Real.inv_rpow hAB.le, Real.inv_rpow hv.le,
      ← Real.rpow_neg hAB.le, ← Real.rpow_neg hv.le]
  have hdecay : v ^ (p - trainZeta) ≤
      C ^ (p - trainZeta) * (1 + r) ^ (-(p - trainZeta)) := by
    calc
      _ ≤ (C / (1 + r)) ^ (p - trainZeta) :=
        Real.rpow_le_rpow hv.le h (by linarith)
      _ = _ := by
        rw [Real.div_rpow hC.le (by positivity), Real.rpow_neg (by positivity)]
        ring
  calc
    _ ≤ (A * v) ^ p * (B / (A * v)) ^ trainZeta :=
      mul_le_mul_of_nonneg_left (train_min_le_quarter_power _ (by positivity))
        (Real.rpow_nonneg (mul_nonneg hA.le hv.le) _)
    _ = A ^ p * (A / B) ^ (-trainZeta) * v ^ (p - trainZeta) := by
      rw [Real.mul_rpow hA.le hv.le, hpow, sub_eq_add_neg, Real.rpow_add hv]
      ring
    _ ≤ _ := by
      rw [mul_assoc (A ^ p * (A / B) ^ (-trainZeta))]
      exact mul_le_mul_of_nonneg_left hdecay (by positivity)

/-- Affine rescaling of a Newtonian source contributes the square of its physical scale. -/
theorem train_affine_potential (F : E3 → ℝ) (s : ℝ) (hs : 0 < s)
    (c x : E3) :
    shiftedNewton (fun y => F (s⁻¹ • (y - c))) x =
      s ^ 2 * newton F (s⁻¹ • (x + shift - c)) := by
  let g : E3 → ℝ := fun y => F (s⁻¹ • y)
  have he : (fun y => F (s⁻¹ • (y - c))) = fun y => g (y + -c) := by
    funext y
    simp only [g, sub_eq_add_neg]
  rw [he, shiftedNewton, newton_source_translate]
  have h := radial_potential_smul F s⁻¹ (inv_pos.mpr hs) (x + shift + -c)
  change s⁻¹ ^ 2 * newton g (x + shift + -c) =
    newton F (s⁻¹ • (x + shift + -c)) at h
  rw [sub_eq_add_neg, ← h]
  field_simp [hs.ne']

/-- The input packet amplitude and physical scale obey the critical rescaling identity. -/
theorem train_cap_scale_identity (p a s : ℝ) (hp : 1 < p)
    (ha : 0 < a) (hs : 0 < s) :
    s ^ (2 : ℕ) * (a * s ^ (-alpha p)) ^ p = a ^ p * s ^ (-alpha p) := by
  have hexp : (2 : ℝ) + -alpha p * p = -alpha p := by
    linarith [(scaling_identities p hp).1]
  rw [Real.mul_rpow ha.le (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le,
    ← Real.rpow_natCast s 2]
  simp only [Nat.cast_ofNat]
  calc
    _ = a ^ p * (s ^ (2 : ℝ) * s ^ (-alpha p * p)) := by ring
    _ = _ := by rw [← Real.rpow_add hs, hexp]

/-- The shifted input radius is the radius about the output center. -/
theorem train_center_shift (i : ℤ) (x : E3) :
    x + shift - trainCenter i = x - trainCenter (i - 1) := by
  unfold trainCenter
  rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul]
  abel

/-- The normalized inverse radius is controlled by the lower output profile. -/
theorem train_scaled_radius_le_core (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (i : ℤ) (x : E3)
    (hlow : c * trainScale P ε (i - 1) ^ beta p /
      (trainScale P ε (i - 1) + ‖x - trainCenter (i - 1)‖) ≤
        trainCore p P ε (i - 1) x) :
    trainScale P ε i ^ (-alpha p) /
        (1 + ‖(trainScale P ε i)⁻¹ • (x + shift - trainCenter i)‖) ≤
      (P.ratio / c) * trainCore p P ε (i - 1) x := by
  let s := trainScale P ε i
  let r := ‖x - trainCenter (i - 1)‖
  let κ := P.ratio
  have hs : 0 < s := (train_coefficients_positive p P hT ε hε i).2.2
  have hκ : 0 < κ := hT.2.2.ratio_pos
  have hr : 0 ≤ r := norm_nonneg _
  have hβ : 0 ≤ beta p := by linarith [(train_exponent_bounds p P hT).2.2.1]
  have hrec := (train_coefficient_recurrences p P hT ε i).2
  rw [hrec] at hlow
  change c * (κ * s) ^ beta p / (κ * s + r) ≤ trainCore p P ε (i - 1) x at hlow
  have hnorm : ‖s⁻¹ • (x + shift - trainCenter i)‖ = r / s := by
    rw [train_center_shift, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    change s⁻¹ * r = r / s
    ring
  have hpow : s ^ beta p = s ^ (-alpha p) * s := by
    unfold beta
    have hexp : (1 - alpha p : ℝ) = -alpha p + 1 := by ring
    rw [hexp, Real.rpow_add hs, Real.rpow_one]
  have hκ1 : 1 ≤ κ := hT.2.1.1.le
  have hspow : s ^ beta p ≤ (κ * s) ^ beta p :=
    Real.rpow_le_rpow hs.le (by nlinarith only [mul_le_mul_of_nonneg_right hκ1 hs.le]) hβ
  have hden : κ * s + r ≤ κ * (s + r) :=
    by nlinarith only [mul_nonneg (sub_nonneg.mpr hκ1) hr]
  change s ^ (-alpha p) / (1 + ‖s⁻¹ • (x + shift - trainCenter i)‖) ≤ _
  rw [hnorm]
  calc
    _ = s ^ beta p / (s + r) := by
      rw [hpow]
      field_simp [hs.ne', (by positivity : s + r ≠ 0),
        (by positivity : 1 + r / s ≠ 0)]
    _ ≤ (κ * s) ^ beta p / (s + r) :=
      div_le_div_of_nonneg_right hspow (by positivity)
    _ = κ * (κ * s) ^ beta p / (κ * (s + r)) := by
      field_simp [hκ.ne', (by positivity : s + r ≠ 0)]
    _ ≤ κ * (κ * s) ^ beta p / (κ * s + r) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (κ / c) * (c * (κ * s) ^ beta p / (κ * s + r)) := by
      field_simp [hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- The own-cell cap gains a quarter power of the dimensionless height. -/
theorem own_cap_potential_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (i : ℤ) (x : E3),
      shiftedNewton (ownCapSource p P ε i) x ≤
        C * ownCapHeight p P ε i ^ (-trainZeta) * trainPacket p P ε (i - 1) x := by
  have hp : 1 < p := by linarith [hT.1.1]
  have hq : 3 < p - trainZeta := by
    unfold trainZeta
    linarith [hT.1.1]
  obtain ⟨c, C, hc, hC, hprof⟩ := hT.2.2.fast_bounds
  obtain ⟨d, D, hd, hD, hcore⟩ := train_core_envelope p P hT
  obtain ⟨K, hK, hpot⟩ := weighted_newton_bounds (p - trainZeta) hq
  refine ⟨K * C ^ (p - trainZeta) * (P.ratio / d),
    mul_pos (mul_pos hK (Real.rpow_pos_of_pos hC _)) (div_pos hT.2.2.ratio_pos hd), ?_⟩
  intro ε hε hε1 i x
  let a := trainAmplitude p i
  let s := trainScale P ε i
  let b := trainBackground p ε i
  let A := a * s ^ (-alpha p)
  let H := ownCapHeight p P ε i
  let V := profileValue P
  let F : E3 → ℝ := fun z => (A * V z) ^ p * min 1 (b / (A * V z))
  let M := A ^ p * H ^ (-trainZeta) * C ^ (p - trainZeta)
  obtain ⟨ha, _, hs⟩ := train_coefficients_positive p P hT ε hε i
  have hb : 0 < b := train_background_pos p ε hε i
  have hA : 0 < A := mul_pos ha (Real.rpow_pos_of_pos hs _)
  have hH : 0 < H := div_pos hA hb
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hV (z : E3) : 0 < V z := hT.2.2.positive z
  have hVc : Continuous V := hT.2.2.contDiff.continuous
  have hAV : Continuous (fun z => A * V z) := continuous_const.mul hVc
  have hFc : Continuous F :=
    (hAV.rpow_const (fun _ => Or.inr (zero_le_one.trans hp.le))).mul
      (continuous_const.min (continuous_const.div hAV
        (fun z => (mul_pos hA (hV z)).ne')))
  have hF (z : E3) : |F z| ≤ M * (1 + ‖z‖) ^ (-(p - trainZeta)) := by
    have hnon : 0 ≤ F z := mul_nonneg (Real.rpow_nonneg (mul_nonneg hA.le (hV z).le) _)
      (le_min zero_le_one (div_nonneg hb.le (mul_nonneg hA.le (hV z).le)))
    rw [abs_of_nonneg hnon]
    exact train_cap_normalized_bound p A b C (V z) hA hb hC (hV z) hq
      ‖z‖ (norm_nonneg _) (hprof z).2
  have he : ownCapSource p P ε i = fun y => F (s⁻¹ • (y - trainCenter i)) := by
    funext y
    have hpacket : trainPacket p P ε i y = A * V (s⁻¹ • (y - trainCenter i)) := by
      dsimp [A, a, s, V, trainPacket, trainCore, trainNormalize]
      ring
    unfold ownCapSource
    rw [hpacket]
  have hscale : s ^ 2 * A ^ p = a ^ p * s ^ (-alpha p) :=
    train_cap_scale_identity p a s hp ha hs
  let z := s⁻¹ • (x + shift - trainCenter i)
  have hn := (hpot M hM F hFc hF z).1
  have hbound := train_scaled_radius_le_core p P hT d ε hd hε i x
    (hcore ε hε hε1 (i - 1) x).1
  change s ^ (-alpha p) / (1 + ‖z‖) ≤ (P.ratio / d) *
    trainCore p P ε (i - 1) x at hbound
  rw [he, train_affine_potential F s hs]
  change s ^ 2 * newton F z ≤ _
  calc
    _ ≤ s ^ 2 * (K * M / (1 + ‖z‖)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (sq_nonneg s)
    _ = (K * C ^ (p - trainZeta) * H ^ (-trainZeta) * a ^ p) *
        (s ^ (-alpha p) / (1 + ‖z‖)) := by
      dsimp only [M]
      calc
        _ = (K * C ^ (p - trainZeta) * H ^ (-trainZeta)) *
            ((s ^ 2 * A ^ p) / (1 + ‖z‖)) := by ring
        _ = _ := by rw [hscale]; ring
    _ ≤ (K * C ^ (p - trainZeta) * H ^ (-trainZeta) * a ^ p) *
        ((P.ratio / d) * trainCore p P ε (i - 1) x) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
      change (K * C ^ (p - trainZeta) * H ^ (-trainZeta) * trainAmplitude p i ^ p) *
        ((P.ratio / d) * trainCore p P ε (i - 1) x) = _
      rw [← (train_coefficient_recurrences p P hT ε i).1]
      change _ = K * C ^ (p - trainZeta) * (P.ratio / d) * H ^ (-trainZeta) *
        (trainAmplitude p (i - 1) * trainCore p P ε (i - 1) x)
      ring

/-- The negative-index cap coefficients retain positive amplitude exponents. -/
theorem own_cap_negative_coefficients (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (i : ℤ) (hi : i ≤ -1) :
    trainAmplitude p i ^ p / trainWeight p P (i - 1) *
        ownCapHeight p P ε i ^ (-trainZeta) =
      ε ^ trainZeta * trainAmplitude p i ^ ((p - 1) / 4) *
        P.ratio ^ (-alpha p * (i : ℝ) / 4) *
        trainBackgroundFactor i ^ trainZeta ∧
    trainAmplitude p i ^ (p - 1) * trainWeight p P i /
        trainWeight p P (i - 1) * ownCapHeight p P ε i ^ (-trainZeta) =
      ε ^ trainZeta * trainAmplitude p i ^ ((p - 2) / 4) *
        P.ratio ^ (-alpha p * (i : ℝ) / 4) *
        trainBackgroundFactor i ^ trainZeta := by
  have ha := (train_coefficients_positive p P hT ε hε.1 i).1
  have h0 : trainAmplitude p i ^ p / trainWeight p P (i - 1) =
      trainAmplitude p i ^ (p / 4) := by
    simpa only [sub_zero, Real.rpow_zero, mul_one] using
      (trainEstimates_mixed_coeff p P hT 0 i).1 hi
  have h1 : trainAmplitude p i ^ (p - 1) * trainWeight p P i /
      trainWeight p P (i - 1) = trainAmplitude p i ^ ((p - 1) / 4) := by
    simpa only [Real.rpow_one] using (trainEstimates_mixed_coeff p P hT 1 i).1 hi
  have hpow0 : trainAmplitude p i ^ (p / 4) * trainAmplitude p i ^ (-trainZeta) =
      trainAmplitude p i ^ ((p - 1) / 4) := by
    rw [← Real.rpow_add ha]
    congr 1
    unfold trainZeta
    ring
  have hpow1 : trainAmplitude p i ^ ((p - 1) / 4) * trainAmplitude p i ^ (-trainZeta) =
      trainAmplitude p i ^ ((p - 2) / 4) := by
    rw [← Real.rpow_add ha]
    congr 1
    unfold trainZeta
    ring
  have hcap := trainEstimates_cap_factor p P hT ε hε.1 i
  constructor
  · rw [h0, hcap, ← hpow0]
    ring
  · rw [h1, hcap, ← hpow1]
    ring

/-- The amplitude of a packet never exceeds one. -/
theorem train_amplitude_le_one (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (i : ℤ) : trainAmplitude p i ≤ 1 := by
  have hp : 0 < p := by linarith [hT.1.1]
  unfold trainAmplitude
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (zpow_nonneg hp.le _)

/-- The polynomial background factor is at most one. -/
theorem train_background_factor_le_one (i : ℤ) : trainBackgroundFactor i ≤ 1 := by
  unfold trainBackgroundFactor
  exact (inv_le_one₀ (by positivity)).2 (by linarith [abs_nonneg (i : ℝ)])

/-- Backward superexponential damping bounds every fixed exponential multiplier. -/
theorem train_backward_power_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (r t : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℤ, i ≤ -1 →
      trainAmplitude p i ^ r * P.ratio ^ (-t * (i : ℝ)) ≤ C := by
  have hp : 1 < p := by linarith [hT.1.1]
  have hκ := hT.2.2.ratio_pos
  let f : ℕ → ℝ := fun n => Real.exp (-r * p ^ n) * (P.ratio ^ t) ^ n
  have hf : Summable f := by
    have h := summable_superexponential p r (P.ratio ^ t) 0 hp hr
      (Real.rpow_pos_of_pos hκ _) le_rfl
    simpa only [Real.rpow_zero, mul_one, f] using h
  have hn (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hsum : 0 ≤ ∑' n : ℕ, f n := tsum_nonneg hn
  refine ⟨1 + ∑' n, f n, by linarith, ?_⟩
  intro i hi
  let n := (-i).toNat
  have he : i = -(n : ℤ) := by dsimp [n]; omega
  have ha : trainAmplitude p i ^ r = Real.exp (-r * p ^ n) := by
    rw [he, trainAmplitude, neg_neg, zpow_natCast, ← Real.exp_mul]
    congr 1
    ring
  have ht : P.ratio ^ (-t * (i : ℝ)) = (P.ratio ^ t) ^ n := by
    rw [he, Int.cast_neg, Int.cast_natCast, ← Real.rpow_mul_natCast hκ.le]
    congr 1
    ring
  rw [ha, ht]
  change f n ≤ _
  exact (hf.le_tsum n (fun j _ => hn j)).trans (by linarith)

/-- The quotient of a geometric decay threshold by the forward weight has powers at most one. -/
theorem train_forward_power_le_one (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (t : ℝ)
    (ht : P.ratio ^ (-t) ≤ trainEta p P) (i : ℤ) (hi : 0 ≤ i) :
    trainEta p P ^ (-(i : ℝ)) * P.ratio ^ (-t * (i : ℝ)) ≤ 1 := by
  have hκ := hT.2.2.ratio_pos
  have hη : 0 < trainEta p P := Real.rpow_pos_of_pos hκ _
  have hi' : 0 ≤ (i : ℝ) := by exact_mod_cast hi
  calc
    _ = (P.ratio ^ (-t) / trainEta p P) ^ (i : ℝ) := by
      rw [Real.div_rpow (Real.rpow_nonneg hκ.le _) hη.le,
        ← Real.rpow_mul hκ.le, Real.rpow_neg hη.le]
      ring
    _ ≤ 1 := Real.rpow_le_one (by positivity)
      ((div_le_iff₀ hη).2 (by simpa only [one_mul] using ht)) hi'

/-- The interface and forward weights have an elementary power comparison. -/
theorem train_forward_mixed_weight_le (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (m : ℝ) (hm : 0 ≤ m)
    (i : ℤ) (hi : 0 ≤ i) :
    trainEta p P ^ ((m - 1) * (i : ℝ) + 1) ≤
      trainEta p P ^ (-(i : ℝ)) := by
  have hη : 0 < trainEta p P := Real.rpow_pos_of_pos hT.2.2.ratio_pos _
  have hη1 := (train_eta_bounds p P hT).2.le
  have hi' : 0 ≤ (i : ℝ) := by exact_mod_cast hi
  exact Real.rpow_le_rpow_of_exponent_ge hη hη1
    (by nlinarith only [mul_nonneg hm hi'])

/-- Both divided own-cell coefficients have the same uniform smallness gain. -/
theorem own_cap_output_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ i : ℤ,
      trainAmplitude p i ^ p / trainWeight p P (i - 1) *
          ownCapHeight p P ε i ^ (-trainZeta) ≤ C * ε ^ trainZeta ∧
      trainAmplitude p i ^ (p - 1) * trainWeight p P i /
          trainWeight p P (i - 1) * ownCapHeight p P ε i ^ (-trainZeta) ≤
        C * ε ^ trainZeta := by
  have hp2 : 0 < (p - 2) / 4 := by linarith [hT.1.1]
  have hκ := hT.2.2.ratio_pos
  obtain ⟨A, hA, hback⟩ := train_backward_power_bound p P hT
    ((p - 2) / 4) (alpha p / 4) hp2
  let a₀ := trainAmplitude p 0
  have ha₀ : 0 < a₀ := (train_coefficients_positive p P hT 1 zero_lt_one 0).1
  let B := a₀ ^ (p / 4 - trainZeta) + a₀ ^ (p / 4 - 1 - trainZeta)
  have hB : 0 < B := by dsimp [B]; positivity
  let K := 1 + A + B
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro ε hε hε1 i
  have hεp : 0 < ε ^ trainZeta := Real.rpow_pos_of_pos hε _
  have ha := (train_coefficients_positive p P hT ε hε i).1
  have ha1 := train_amplitude_le_one p P hT i
  have hf : 0 < trainBackgroundFactor i := by unfold trainBackgroundFactor; positivity
  have hf1 : trainBackgroundFactor i ^ trainZeta ≤ 1 :=
    Real.rpow_le_one hf.le (train_background_factor_le_one i) (by norm_num [trainZeta])
  have hcap := trainEstimates_cap_factor p P hT ε hε i
  by_cases hi : i ≤ -1
  · have h := own_cap_negative_coefficients p P hT ε ⟨hε, hε1⟩ i hi
    have hκpow : P.ratio ^ (-alpha p * (i : ℝ) / 4) =
        P.ratio ^ (-(alpha p / 4) * (i : ℝ)) := by congr 1; ring
    have hprod : trainAmplitude p i ^ ((p - 2) / 4) *
        P.ratio ^ (-alpha p * (i : ℝ) / 4) ≤ A := by
      rw [hκpow]
      exact hback i hi
    have hprod' : trainAmplitude p i ^ ((p - 1) / 4) *
        P.ratio ^ (-alpha p * (i : ℝ) / 4) ≤ A :=
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith))
        (Real.rpow_nonneg hκ.le _)).trans hprod
    have hle (r : ℝ) (hr : trainAmplitude p i ^ r *
        P.ratio ^ (-alpha p * (i : ℝ) / 4) ≤ A) :
        ε ^ trainZeta * trainAmplitude p i ^ r *
          P.ratio ^ (-alpha p * (i : ℝ) / 4) * trainBackgroundFactor i ^ trainZeta ≤
            K * ε ^ trainZeta := by
      calc
        _ = ε ^ trainZeta * ((trainAmplitude p i ^ r *
            P.ratio ^ (-alpha p * (i : ℝ) / 4)) * trainBackgroundFactor i ^ trainZeta) :=
          by ring
        _ ≤ ε ^ trainZeta * (A * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hr hf1 (Real.rpow_nonneg hf.le _) hA.le) hεp.le
        _ ≤ _ := by
          rw [mul_one, mul_comm (ε ^ trainZeta) A]
          exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hεp.le
    rw [h.1, h.2]
    exact ⟨hle _ hprod', hle _ hprod⟩
  · by_cases hz : i = 0
    · subst i
      have hzero : trainBackgroundFactor 0 = 1 := by simp [trainBackgroundFactor]
      have hcap0 : ownCapHeight p P ε 0 ^ (-trainZeta) =
          ε ^ trainZeta * a₀ ^ (-trainZeta) := by
        rw [hcap, hzero]
        simp [a₀]
      have hm (m : ℝ) (h : a₀ ^ (p / 4 - m - trainZeta) ≤ B) :
          (trainAmplitude p 0 ^ (p - m) * trainWeight p P 0 ^ m /
            trainWeight p P (0 - 1)) * ownCapHeight p P ε 0 ^ (-trainZeta) ≤
            K * ε ^ trainZeta := by
        rw [(trainEstimates_mixed_coeff p P hT m 0).2.1 rfl, hcap0]
        change a₀ ^ (p / 4 - m) * (ε ^ trainZeta * a₀ ^ (-trainZeta)) ≤ _
        calc
          _ = a₀ ^ (p / 4 - m - trainZeta) * ε ^ trainZeta := by
            rw [sub_eq_add_neg (p / 4 - m) trainZeta, Real.rpow_add ha₀]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (h.trans (by dsimp [K]; linarith)) hεp.le
      have h0 := hm 0 (by
        dsimp [B]
        rw [sub_zero]
        exact le_add_of_nonneg_right (Real.rpow_nonneg ha₀.le _))
      have h1 := hm 1 (by
        dsimp [B]
        exact le_add_of_nonneg_left (Real.rpow_nonneg ha₀.le _))
      constructor
      · simpa only [sub_zero, Real.rpow_zero, mul_one] using h0
      · simpa only [Real.rpow_one] using h1
    · have hi' : 1 ≤ i := by omega
      have hi0 : 0 ≤ i := by omega
      have hηt : P.ratio ^ (-(alpha p / 4)) ≤ trainEta p P := by
        have h := (train_eta_bounds p P hT).1
        have ht : P.ratio ^ (-alpha p / 4) ≤
            max (1 / p) (max (P.ratio ^ (-tau p)) (P.ratio ^ (-alpha p / 4))) :=
          (le_max_right _ _).trans (le_max_right _ _)
        have he : -(alpha p / 4) = -alpha p / 4 := by ring
        rw [he]
        exact ht.trans h.le
      have hgeo := train_forward_power_le_one p P hT (alpha p / 4) hηt i hi0
      have he : P.ratio ^ (-alpha p * (i : ℝ) / 4) =
          P.ratio ^ (-(alpha p / 4) * (i : ℝ)) := by congr 1; ring
      have hm (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
          trainAmplitude p i ^ (p - m) * trainWeight p P i ^ m /
            trainWeight p P (i - 1) * ownCapHeight p P ε i ^ (-trainZeta) ≤
            K * ε ^ trainZeta := by
        rw [(trainEstimates_mixed_coeff p P hT m i).2.2 hi', hcap, he]
        have hpow : trainAmplitude p i ^ (p - m - trainZeta) ≤ 1 :=
          Real.rpow_le_one ha.le ha1 (by unfold trainZeta; linarith [hT.1.1])
        have hηpow := train_forward_mixed_weight_le p P hT m hm0 i hi0
        have hh : trainEta p P ^ ((m - 1) * (i : ℝ) + 1) *
            P.ratio ^ (-(alpha p / 4) * (i : ℝ)) ≤ 1 :=
          (mul_le_mul_of_nonneg_right hηpow (Real.rpow_nonneg hκ.le _)).trans hgeo
        have hη : 0 < trainEta p P := Real.rpow_pos_of_pos hκ _
        have hh0 : 0 ≤ trainEta p P ^ ((m - 1) * (i : ℝ) + 1) *
            P.ratio ^ (-(alpha p / 4) * (i : ℝ)) :=
          mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg hκ.le _)
        calc
          _ = ε ^ trainZeta * ((trainAmplitude p i ^ (p - m - trainZeta) *
              (trainEta p P ^ ((m - 1) * (i : ℝ) + 1) *
                P.ratio ^ (-(alpha p / 4) * (i : ℝ)))) *
              trainBackgroundFactor i ^ trainZeta) := by
            rw [sub_eq_add_neg (p - m) trainZeta, Real.rpow_add ha]
            ring
          _ ≤ ε ^ trainZeta * (1 * 1 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul hpow hh hh0 zero_le_one)
                hf1 (Real.rpow_nonneg hf.le _) (by norm_num)) hεp.le
          _ ≤ _ := by
            simp only [mul_one]
            exact (one_mul (ε ^ trainZeta)).symm.le.trans
              (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hεp.le)
      constructor
      · simpa only [sub_zero, Real.rpow_zero, mul_one] using hm 0 le_rfl zero_le_one
      · simpa only [Real.rpow_one] using hm 1 zero_le_one le_rfl

/-- The summable coefficient of the local singular majorant for relative errors. -/
def offCellCoefficient (p : ℝ) (P : ProfileData) (i : ℤ) : ℝ :=
  trainWeight p P i * trainAmplitude p i ^ (-(2 / 3 : ℝ)) *
    P.ratio ^ (-beta p * (i : ℝ) / 3) *
    trainBackgroundFactor i ^ (-(1 / 3 : ℝ))

/-- The negative-index singular coefficient contains a positive amplitude power. -/
theorem off_cell_coefficient_negative (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (i : ℤ) (hi : i < 0) :
    offCellCoefficient p P i =
      trainAmplitude p i ^ (1 / 12 : ℝ) *
        P.ratio ^ (-beta p * (i : ℝ) / 3) *
        trainBackgroundFactor i ^ (-(1 / 3 : ℝ)) := by
  have ha := (train_coefficients_positive p P hT 1 zero_lt_one i).1
  unfold offCellCoefficient
  simp only [trainWeight, if_neg (not_le.mpr hi)]
  rw [← Real.rpow_add ha]
  have he : trainTheta + -(2 / 3 : ℝ) = 1 / 12 := by norm_num [trainTheta]
  rw [he]

/-- All real powers of the singular coefficients are uniformly summable. -/
theorem off_cell_coefficient_summability (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℝ, 1 ≤ m → m ≤ p →
      Summable (fun i : ℤ => offCellCoefficient p P i ^ m) ∧
      (∑' i : ℤ, offCellCoefficient p P i ^ m) ≤ C := by
  have hκ := hT.2.2.ratio_pos
  have hβ : 0 < beta p := by
    have h := (train_exponent_bounds p P hT).2.2.1
    linarith
  let Q : ℤ → ℝ := offCellCoefficient p P
  let F : ℤ → ℝ := fun i =>
    (if 0 ≤ i then 1 else trainAmplitude p i ^ (1 / 12 : ℝ)) *
      P.ratio ^ (-(beta p / 3) * (i : ℝ)) * (1 + |(i : ℝ)|) ^ (1 / 3 : ℝ)
  have hF : Summable F :=
    train_index_moment_summable p P hT (1 / 12) (beta p / 3) (1 / 3)
      (by norm_num) (by positivity) (by norm_num)
  have hQ (i : ℤ) : 0 < Q i := by
    obtain ⟨ha, hw, _⟩ := train_coefficients_positive p P hT 1 zero_lt_one i
    have hb : 0 < trainBackgroundFactor i := by unfold trainBackgroundFactor; positivity
    unfold Q offCellCoefficient
    exact mul_pos (mul_pos (mul_pos hw (Real.rpow_pos_of_pos ha _))
      (Real.rpow_pos_of_pos hκ _)) (Real.rpow_pos_of_pos hb _)
  have hFn (i : ℤ) : 0 ≤ F i := by
    have h : 0 ≤ (if 0 ≤ i then 1 else trainAmplitude p i ^ (1 / 12 : ℝ)) := by
      split
      · exact zero_le_one
      · exact Real.rpow_nonneg (train_amplitude_bounds p P hT i).1.le _
    exact mul_nonneg (mul_nonneg h (Real.rpow_nonneg hκ.le _))
      (Real.rpow_nonneg (by positivity) _)
  let B := trainAmplitude p 0 ^ (-(2 / 3 : ℝ))
  have hB : 1 ≤ B := by
    obtain ⟨ha, ha1⟩ := train_amplitude_bounds p P hT 0
    calc
      1 = trainAmplitude p 0 ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ B := Real.rpow_le_rpow_of_exponent_ge ha ha1 (by norm_num)
  have hbg (i : ℤ) : trainBackgroundFactor i ^ (-(1 / 3 : ℝ)) =
      (1 + |(i : ℝ)|) ^ (1 / 3 : ℝ) := by
    unfold trainBackgroundFactor
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  have hexp (i : ℤ) : P.ratio ^ (-beta p * (i : ℝ) / 3) =
      P.ratio ^ (-(beta p / 3) * (i : ℝ)) := by congr 1; ring
  have hdom (i : ℤ) : ‖Q i‖ ≤ B * F i := by
    rw [Real.norm_eq_abs, abs_of_pos (hQ i)]
    by_cases hi : 0 ≤ i
    · have hw : trainWeight p P i ≤ 1 := by
        rw [trainWeight, if_pos hi, ← Real.rpow_intCast]
        exact Real.rpow_le_one (train_eta_pos p P hT).le
          (train_eta_bounds p P hT).2.le (by exact_mod_cast hi)
      have ha : trainAmplitude p i ^ (-(2 / 3 : ℝ)) ≤ B :=
        Real.rpow_le_rpow_of_nonpos (train_amplitude_bounds p P hT 0).1
          (train_amplitude_ge_zero_index p P hT i hi) (by norm_num)
      unfold Q offCellCoefficient
      rw [hbg i, hexp i]
      simp only [F, if_pos hi, one_mul]
      calc
        _ ≤ (1 * B) * P.ratio ^ (-(beta p / 3) * (i : ℝ)) *
            (1 + |(i : ℝ)|) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hw ha
                (Real.rpow_nonneg (train_amplitude_bounds p P hT i).1.le _)
                zero_le_one)
              (Real.rpow_nonneg hκ.le _)) (Real.rpow_nonneg (by positivity) _)
        _ = _ := by ring
    · have he : Q i = F i := by
        unfold Q
        rw [off_cell_coefficient_negative p P hT i (lt_of_not_ge hi), hbg i, hexp i]
        simp only [F, if_neg hi]
      rw [he]
      exact (one_mul (F i)).symm.le.trans (mul_le_mul_of_nonneg_right hB (hFn i))
  have hs : Summable Q := (hF.mul_left B).of_norm_bounded hdom
  let D := 1 + ∑' i : ℤ, Q i
  have hD1 : 1 ≤ D := by
    have hsum : 0 ≤ ∑' i : ℤ, Q i := tsum_nonneg (fun i => (hQ i).le)
    dsimp [D]
    exact le_add_of_nonneg_right hsum
  have hD : 0 < D := zero_lt_one.trans_le hD1
  refine ⟨D ^ p * D, by positivity, ?_⟩
  intro m hm hmp
  have hle (i : ℤ) : Q i ^ m ≤ D ^ p * Q i := by
    have hiD : Q i ≤ D :=
      (hs.le_tsum i (fun j _ => (hQ j).le)).trans (by dsimp [D]; linarith)
    calc
      _ = Q i ^ (m - 1) * Q i := by
        rw [← Real.rpow_add_one (hQ i).ne', sub_add_cancel]
      _ ≤ D ^ (m - 1) * Q i :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hQ i).le hiD (by linarith)) (hQ i).le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)) (hQ i).le
  have hs' : Summable (fun i : ℤ => Q i ^ m) := (hs.mul_left (D ^ p)).of_norm_bounded
    (fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hQ i).le _)]
      exact hle i)
  refine ⟨hs', ?_⟩
  change (∑' i : ℤ, Q i ^ m) ≤ D ^ p * D
  calc
    _ ≤ ∑' i : ℤ, D ^ p * Q i := hs'.tsum_le_tsum hle (hs.mul_left _)
    _ = D ^ p * (∑' i : ℤ, Q i) := by rw [tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [D]; linarith)
      (Real.rpow_nonneg hD.le _)

/-- A capped positive number is bounded by its one-third power. -/
theorem train_min_le_third_power (a : ℝ) (ha : 0 ≤ a) :
    min 1 a ≤ a ^ (1 / 3 : ℝ) := by
  by_cases h : a ≤ 1
  · rw [min_eq_right h]
    exact Real.self_le_rpow_of_le_one ha h (by norm_num)
  · rw [min_eq_left (le_of_not_ge h)]
    exact Real.one_le_rpow (le_of_not_ge h) (by norm_num)

/-- The relative error factor has a singular majorant away from its center. -/
theorem relative_error_singular_majorant (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (i : ℤ) (y : E3),
      y ≠ trainCenter i →
      relativeErrorFactor p P ε i y ≤
        C * offCellCoefficient p P i *
          ‖y - trainCenter i‖ ^ (-trainSingularity) := by
  obtain ⟨c, C, hc, hC, hcore⟩ := train_core_envelope p P hT
  refine ⟨C ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos hC _, ?_⟩
  intro ε hε hε1 i y hy
  let a := trainAmplitude p i
  let w := trainWeight p P i
  let b := trainBackgroundFactor i
  let r := ‖y - trainCenter i‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  obtain ⟨ha, hw, hs⟩ := train_coefficients_positive p P hT ε hε i
  have hb : 0 < b := by dsimp [b, trainBackgroundFactor]; positivity
  have hεp : 0 < ε ^ beta p := Real.rpow_pos_of_pos hε _
  have hκ := hT.2.2.ratio_pos
  have hb' : 0 < trainBackground p ε i := train_background_pos p ε hε i
  have hY : 0 < trainPacket p P ε i y :=
    trainEstimates_packet_pos p P hT ε hε i y
  have hupper : trainPacket p P ε i y / trainBackground p ε i ≤
      C * a * P.ratio ^ (-beta p * (i : ℝ)) / b / r := by
    have h := (hcore ε hε hε1 i y).2
    change trainCore p P ε i y ≤ C * trainScale P ε i ^ beta p /
      (trainScale P ε i + r) at h
    have h' : trainCore p P ε i y ≤ C * trainScale P ε i ^ beta p / r :=
      h.trans (div_le_div_of_nonneg_left (by positivity) hr (le_add_of_nonneg_left hs.le))
    calc
      _ ≤ (a * (C * trainScale P ε i ^ beta p / r)) / trainBackground p ε i :=
        (div_le_div_iff_of_pos_right hb').2 (mul_le_mul_of_nonneg_left h' ha.le)
      _ = _ := by
        rw [train_scale_rpow p P hT ε hε i (beta p)]
        change _ / (ε ^ beta p * b) = _
        field_simp [hb.ne', hr.ne', hεp.ne']
  have hcap := train_min_le_third_power _ (div_nonneg hY.le hb'.le)
  unfold relativeErrorFactor
  calc
    _ ≤ w / a * (trainPacket p P ε i y / trainBackground p ε i) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hcap (div_nonneg hw.le ha.le)
    _ ≤ w / a * (C * a * P.ratio ^ (-beta p * (i : ℝ)) / b / r) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hY.le hb'.le) hupper (by norm_num))
        (div_nonneg hw.le ha.le)
    _ = _ := by
      rw [Real.div_rpow (by positivity) hr.le,
        Real.div_rpow (by positivity) hb.le,
        Real.mul_rpow (mul_nonneg hC.le ha.le) (Real.rpow_nonneg hκ.le _),
        Real.mul_rpow hC.le ha.le, ← Real.rpow_mul hκ.le]
      have he : -beta p * (i : ℝ) * (1 / 3 : ℝ) = -beta p * (i : ℝ) / 3 := by ring
      rw [he]
      have ha' : a ^ (1 / 3 : ℝ) / a = a ^ (-(2 / 3 : ℝ)) := by
        calc
          _ = a ^ (1 / 3 - 1 : ℝ) := (Real.rpow_sub_one ha.ne' (1 / 3)).symm
          _ = _ := by congr 1; norm_num
      have hbpow : b ^ (-(1 / 3 : ℝ)) = (b ^ (1 / 3 : ℝ))⁻¹ :=
        Real.rpow_neg hb.le _
      have hrpow : r ^ (-trainSingularity) = (r ^ (1 / 3 : ℝ))⁻¹ := by
        rw [trainSingularity, Real.rpow_neg hr.le]
      change _ = C ^ (1 / 3 : ℝ) * (w * a ^ (-(2 / 3 : ℝ)) *
        P.ratio ^ (-beta p * (i : ℝ) / 3) * b ^ (-(1 / 3 : ℝ))) *
          r ^ (-trainSingularity)
      rw [hbpow, hrpow, ← ha']
      ring

/-- The local source formed by a real power of a relative error factor. -/
def localRelativeSource (p : ℝ) (P : ProfileData) (ε m : ℝ)
    (i : ℤ) : E3 → ℝ := by
  classical
  exact (trainCell i).indicator (fun y => relativeErrorFactor p P ε i y ^ m)

/-- The Newton kernel against a truncated singular power is integrable
at every evaluation point below the two-moment threshold. -/
theorem train_inner_power_kernel_integrable (γ : ℝ) (hγ : γ < 2) (x : E3) :
    Integrable (fun y : E3 => kernel (x - y) * innerPowerSource γ y) := by
  obtain ⟨h₁, h₂⟩ := inner_radial_moments γ hγ
  rw [inner_power_source_radial]
  by_cases hx : x = 0
  · subst x
    simpa only [zero_sub] using
      (radial_shell_formula_zero _ (radial_cut_power_measurable _ measurableSet_Iio γ)
        (radial_cut_power_nonneg _ γ) h₁).1
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine (radial_shell_formula _ (radial_cut_power_measurable _ measurableSet_Iio γ)
      (radial_cut_power_nonneg _ γ) x hr ?_ ?_).1
    · rw [integrableOn_Icc_iff_integrableOn_Ioo]
      exact h₂.mono_set (fun _ ht => ht.1)
    · exact h₁.mono_set (Set.Ioi_subset_Ioi hr.le)

/-- The truncated singular power is pointwise nonnegative. -/
theorem train_inner_power_nonneg (γ : ℝ) (x : E3) : 0 ≤ innerPowerSource γ x := by
  unfold innerPowerSource
  split
  · exact Real.rpow_nonneg (norm_nonneg x) _
  · exact le_rfl

/-- Truncated singularity potentials are uniform over the whole mixed-power interval. -/
theorem local_relative_potential_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ m : ℝ, 1 ≤ m → m ≤ p → ∀ (i : ℤ) (x : E3),
        shiftedNewton (localRelativeSource p P ε m i) x ≤
          C * offCellCoefficient p P i ^ m /
            (1 + ‖x - trainCenter (i - 1)‖) := by
  classical
  obtain ⟨C, hC, hmajor⟩ := relative_error_singular_majorant p P hT
  obtain ⟨A, hA, hpot⟩ := inner_power_source_bound
  refine ⟨A * (1 + C) ^ p, by positivity, ?_⟩
  intro ε hε hε1 m hm hmp i x
  let γ := trainSingularity * m
  let Q := offCellCoefficient p P i
  let K := (C * Q) ^ m
  let z := x + shift - trainCenter i
  have hγ1 : 1 / 3 ≤ γ := by dsimp [γ, trainSingularity]; linarith
  have hγ2 : γ ≤ 5 / 3 := by dsimp [γ, trainSingularity]; linarith [hT.1.2]
  have hγ : γ < 2 := by linarith
  obtain ⟨ha, hw, _⟩ := train_coefficients_positive p P hT ε hε i
  have hQ : 0 < Q := by
    have hb : 0 < trainBackgroundFactor i := by unfold trainBackgroundFactor; positivity
    unfold Q offCellCoefficient
    exact mul_pos (mul_pos (mul_pos hw (Real.rpow_pos_of_pos ha _))
      (Real.rpow_pos_of_pos hT.2.2.ratio_pos _)) (Real.rpow_pos_of_pos hb _)
  have hK : 0 < K := Real.rpow_pos_of_pos (mul_pos hC hQ) _
  have hrel (y : E3) : 0 ≤ relativeErrorFactor p P ε i y := by
    unfold relativeErrorFactor
    exact mul_nonneg (div_nonneg hw.le ha.le)
      (le_min zero_le_one (div_nonneg (trainEstimates_packet_pos p P hT ε hε i y).le
        (train_background_pos p ε hε i).le))
  have hlocal (y : E3) : 0 ≤ localRelativeSource p P ε m i y := by
    by_cases hy : y ∈ trainCell i
    · rw [localRelativeSource, Set.indicator_of_mem hy]
      exact Real.rpow_nonneg (hrel y) _
    · simp only [localRelativeSource, Set.indicator_of_notMem hy, le_rfl]
  have hrelc : Continuous (relativeErrorFactor p P ε i) := by
    unfold relativeErrorFactor
    exact continuous_const.mul
      (continuous_const.min ((trainEstimates_packet_continuous p P hT ε i).div_const _))
  have hcell : MeasurableSet (trainCell i) := Metric.isOpen_ball.measurableSet
  have hmeas : Measurable (localRelativeSource p P ε m i) := by
    unfold localRelativeSource
    exact ((e109_measurable_rpow m).comp hrelc.measurable).indicator hcell
  have hker : Measurable kernel := by
    unfold kernel
    exact (continuous_const.mul continuous_norm).measurable.inv
  have hk : Measurable (fun y : E3 => kernel (x + shift - y)) :=
    hker.comp (continuous_const.sub continuous_id).measurable
  have hne : ∀ᵐ y : E3 ∂(volume : Measure E3), y ≠ trainCenter i := by
    rw [ae_iff]
    simp
  have hle : ∀ᵐ y : E3 ∂(volume : Measure E3),
      localRelativeSource p P ε m i y ≤ K * innerPowerSource γ (y - trainCenter i) := by
    filter_upwards [hne] with y hy
    by_cases h : y ∈ trainCell i
    · have hn : ‖y - trainCenter i‖ < cellRadius := by
        simpa only [trainCell, Metric.mem_ball, dist_eq_norm, trainCellRadius, cellRadius]
          using h
      rw [localRelativeSource, Set.indicator_of_mem h, innerPowerSource, if_pos hn]
      calc
        _ ≤ (C * Q * ‖y - trainCenter i‖ ^ (-trainSingularity)) ^ m :=
          Real.rpow_le_rpow (hrel y) (hmajor ε hε hε1 i y hy) (by linarith)
        _ = K * ‖y - trainCenter i‖ ^ (-γ) := by
          dsimp only [K]
          rw [Real.mul_rpow (mul_nonneg hC.le hQ.le)
            (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
          have he : -trainSingularity * m = -γ := by dsimp [γ]; ring
          rw [he]
    · rw [localRelativeSource, Set.indicator_of_notMem h]
      exact mul_nonneg hK.le (train_inner_power_nonneg γ _)
  have hg₀ : Integrable (fun y : E3 =>
      kernel (x + shift - y) * innerPowerSource γ (y - trainCenter i)) := by
    have hg := (train_inner_power_kernel_integrable γ hγ z).comp_add_right
      (-trainCenter i)
    have he : (fun y : E3 =>
        kernel (x + shift - y) * innerPowerSource γ (y - trainCenter i)) =
        fun y => kernel (z - (y + -trainCenter i)) *
          innerPowerSource γ (y + -trainCenter i) := by
      funext y
      have h : z - (y + -trainCenter i) = x + shift - y := by dsimp [z]; abel
      rw [h, sub_eq_add_neg y]
    rw [he]
    exact hg
  have hg : Integrable (fun y : E3 =>
      kernel (x + shift - y) * (K * innerPowerSource γ (y - trainCenter i))) := by
    have he : (fun y : E3 =>
        kernel (x + shift - y) * (K * innerPowerSource γ (y - trainCenter i))) =
        fun y => K * (kernel (x + shift - y) * innerPowerSource γ (y - trainCenter i)) :=
      by funext y; ring
    rw [he]
    exact hg₀.const_mul K
  have hf : Integrable (fun y : E3 =>
      kernel (x + shift - y) * localRelativeSource p P ε m i y) := by
    apply hg.mono' (hk.mul hmeas).aestronglyMeasurable
    filter_upwards [hle] with y hy
    change ‖kernel (x + shift - y) * localRelativeSource p P ε m i y‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_nonneg _) (hlocal y))]
    exact mul_le_mul_of_nonneg_left hy (kernel_nonneg _)
  have hN : shiftedNewton (localRelativeSource p P ε m i) x ≤
      K * newton (innerPowerSource γ) z := by
    calc
      _ ≤ shiftedNewton (fun y => K * innerPowerSource γ (y - trainCenter i)) x := by
        unfold shiftedNewton newton
        exact integral_mono_ae hf hg
          (hle.mono (fun y hy => mul_le_mul_of_nonneg_left hy (kernel_nonneg _)))
      _ = K * newton (fun y => innerPowerSource γ (y + -trainCenter i)) (x + shift) := by
        unfold shiftedNewton newton
        rw [← integral_const_mul]
        congr 1
        funext y
        change kernel (x + shift - y) * (K * innerPowerSource γ (y - trainCenter i)) =
          K * (kernel (x + shift - y) * innerPowerSource γ (y + -trainCenter i))
        rw [sub_eq_add_neg y]
        ring
      _ = _ := by rw [newton_source_translate]; rfl
  have hz : z = x - trainCenter (i - 1) := by
    dsimp [z]
    unfold trainCenter
    rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul]
    abel
  have hCpow : C ^ m ≤ (1 + C) ^ p :=
    (Real.rpow_le_rpow hC.le (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hmp)
  have hKle : K ≤ (1 + C) ^ p * Q ^ m := by
    unfold K
    rw [Real.mul_rpow hC.le hQ.le]
    exact mul_le_mul_of_nonneg_right hCpow (Real.rpow_nonneg hQ.le _)
  calc
    _ ≤ K * newton (innerPowerSource γ) z := hN
    _ ≤ K * (A / (1 + ‖z‖)) := mul_le_mul_of_nonneg_left (hpot γ hγ1 hγ2 z) hK.le
    _ ≤ ((1 + C) ^ p * Q ^ m) * (A / (1 + ‖z‖)) :=
      mul_le_mul_of_nonneg_right hKle (by positivity)
    _ = _ := by rw [hz]; dsimp [Q]; ring

/-- Distances between different output centers obey a multiplicative comparison. -/
theorem train_output_distance_comparison (i l : ℤ) (x : E3) :
    1 + ‖x - trainCenter (i - 1)‖ ≤
      (1 + |(i : ℝ) - (l : ℝ)|) * (1 + ‖x - trainCenter (l - 1)‖) := by
  have hs : ‖shift‖ = 1 := by simp [shift]
  have hd : ‖trainCenter (l - 1) - trainCenter (i - 1)‖ =
      |(i : ℝ) - (l : ℝ)| := by
    unfold trainCenter
    rw [← sub_smul, norm_smul, hs, mul_one, Real.norm_eq_abs]
    simp only [Int.cast_sub, Int.cast_one]
    have he : (l : ℝ) - 1 - ((i : ℝ) - 1) = -((i : ℝ) - (l : ℝ)) := by ring
    rw [he, abs_neg]
  have htri : ‖x - trainCenter (i - 1)‖ ≤
      ‖x - trainCenter (l - 1)‖ + |(i : ℝ) - (l : ℝ)| := by
    calc
      ‖x - trainCenter (i - 1)‖ =
          ‖(x - trainCenter (l - 1)) +
            (trainCenter (l - 1) - trainCenter (i - 1))‖ := by
        congr 1
        abel
      _ ≤ _ := by rw [← hd]; exact norm_add_le _ _
  nlinarith only [htri, mul_nonneg (abs_nonneg ((i : ℝ) - (l : ℝ)))
    (norm_nonneg (x - trainCenter (l - 1)))]

/-- The off-cell source allocated to one output packet. -/
def offCellSource (p : ℝ) (P : ProfileData) (ε m : ℝ)
    (i : ℤ) : E3 → ℝ := by
  classical
  exact ((trainCell i)ᶜ).indicator (fun y =>
    trainPacket p P ε i y ^ p *
      (1 + ∑' l : ℤ, if l = i then 0 else localRelativeSource p P ε m l y))

/-- Every point of a different cell has distance comparable to the index separation. -/
theorem train_cell_index_distance (i l : ℤ) (y : E3) (hy : y ∈ trainCell l)
    (hil : i ≠ l) : 1 + |(i : ℝ) - (l : ℝ)| ≤ 4 * ‖y - trainCenter i‖ := by
  let r := ‖y - trainCenter i‖
  let d := ‖y - trainCenter l‖
  have hd : d < 1 / 16 := by
    simpa only [trainCell, Metric.mem_ball, dist_eq_norm, trainCellRadius] using hy
  have ht : |(i : ℝ) - (l : ℝ)| ≤ r + d := by
    rw [← train_center_norm_sub i l]
    have he : trainCenter i - trainCenter l =
        (trainCenter i - y) + (y - trainCenter l) := by abel
    rw [he]
    have h := norm_add_le (trainCenter i - y) (y - trainCenter l)
    rw [norm_sub_rev (trainCenter i) y] at h
    exact h
  have hu : 1 ≤ |(i : ℝ) - (l : ℝ)| := by
    rcases lt_or_gt_of_ne hil with h | h
    · have hh : (i : ℝ) + 1 ≤ (l : ℝ) := by
        exact_mod_cast (by omega : i + 1 ≤ l)
      rw [abs_of_nonpos (by linarith : (i : ℝ) - (l : ℝ) ≤ 0)]
      linarith
    · have hh : (l : ℝ) + 1 ≤ (i : ℝ) := by
        exact_mod_cast (by omega : l + 1 ≤ i)
      rw [abs_of_nonneg (by linarith : 0 ≤ (i : ℝ) - (l : ℝ))]
      linarith
  change 1 + |(i : ℝ) - (l : ℝ)| ≤ 4 * r
  linarith

/-- Distinct packet cells cannot contain the same point. -/
theorem train_cell_notMem_of_ne (i l : ℤ) (y : E3) (hy : y ∈ trainCell l)
    (hil : i ≠ l) : y ∉ trainCell i := by
  intro h
  have hr : ‖y - trainCenter i‖ < 1 / 16 := by
    simpa only [trainCell, Metric.mem_ball, dist_eq_norm, trainCellRadius] using h
  linarith only [hr, train_cell_index_distance i l y hy hil,
    abs_nonneg ((i : ℝ) - (l : ℝ))]

/-- Local relative sources are nonnegative, measurable, and integrable against the kernel. -/
theorem train_local_relative_kernel_properties (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (m : ℝ) (hm : 1 ≤ m) (hmp : m ≤ p) (i : ℤ) (x : E3) :
    (∀ y, 0 ≤ localRelativeSource p P ε m i y) ∧
      Measurable (localRelativeSource p P ε m i) ∧
      Integrable (fun y : E3 =>
        kernel (x + shift - y) * localRelativeSource p P ε m i y) := by
  classical
  obtain ⟨C, hC, hmajor⟩ := relative_error_singular_majorant p P hT
  let γ := trainSingularity * m
  let Q := offCellCoefficient p P i
  let K := (C * Q) ^ m
  let z := x + shift - trainCenter i
  have hγ1 : 1 / 3 ≤ γ := by dsimp [γ, trainSingularity]; linarith
  have hγ2 : γ ≤ 5 / 3 := by dsimp [γ, trainSingularity]; linarith [hT.1.2]
  have hγ : γ < 2 := by linarith
  obtain ⟨ha, hw, _⟩ := train_coefficients_positive p P hT ε hε i
  have hQ : 0 < Q := by
    have hb : 0 < trainBackgroundFactor i := by unfold trainBackgroundFactor; positivity
    unfold Q offCellCoefficient
    exact mul_pos (mul_pos (mul_pos hw (Real.rpow_pos_of_pos ha _))
      (Real.rpow_pos_of_pos hT.2.2.ratio_pos _)) (Real.rpow_pos_of_pos hb _)
  have hK : 0 < K := Real.rpow_pos_of_pos (mul_pos hC hQ) _
  have hrel (y : E3) : 0 ≤ relativeErrorFactor p P ε i y := by
    unfold relativeErrorFactor
    exact mul_nonneg (div_nonneg hw.le ha.le)
      (le_min zero_le_one (div_nonneg (trainEstimates_packet_pos p P hT ε hε i y).le
        (train_background_pos p ε hε i).le))
  have hlocal (y : E3) : 0 ≤ localRelativeSource p P ε m i y := by
    by_cases hy : y ∈ trainCell i
    · rw [localRelativeSource, Set.indicator_of_mem hy]
      exact Real.rpow_nonneg (hrel y) _
    · simp only [localRelativeSource, Set.indicator_of_notMem hy, le_rfl]
  have hrelc : Continuous (relativeErrorFactor p P ε i) := by
    unfold relativeErrorFactor
    exact continuous_const.mul
      (continuous_const.min ((trainEstimates_packet_continuous p P hT ε i).div_const _))
  have hcell : MeasurableSet (trainCell i) := Metric.isOpen_ball.measurableSet
  have hmeas : Measurable (localRelativeSource p P ε m i) := by
    unfold localRelativeSource
    exact ((e109_measurable_rpow m).comp hrelc.measurable).indicator hcell
  have hker : Measurable kernel := by
    unfold kernel
    exact (continuous_const.mul continuous_norm).measurable.inv
  have hk : Measurable (fun y : E3 => kernel (x + shift - y)) :=
    hker.comp (continuous_const.sub continuous_id).measurable
  have hne : ∀ᵐ y : E3 ∂(volume : Measure E3), y ≠ trainCenter i := by
    rw [ae_iff]
    simp
  have hle : ∀ᵐ y : E3 ∂(volume : Measure E3),
      localRelativeSource p P ε m i y ≤ K * innerPowerSource γ (y - trainCenter i) := by
    filter_upwards [hne] with y hy
    by_cases h : y ∈ trainCell i
    · have hn : ‖y - trainCenter i‖ < cellRadius := by
        simpa only [trainCell, Metric.mem_ball, dist_eq_norm, trainCellRadius, cellRadius]
          using h
      rw [localRelativeSource, Set.indicator_of_mem h, innerPowerSource, if_pos hn]
      calc
        _ ≤ (C * Q * ‖y - trainCenter i‖ ^ (-trainSingularity)) ^ m :=
          Real.rpow_le_rpow (hrel y) (hmajor ε hε hε1 i y hy) (by linarith)
        _ = K * ‖y - trainCenter i‖ ^ (-γ) := by
          dsimp only [K]
          rw [Real.mul_rpow (mul_nonneg hC.le hQ.le)
            (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
          have he : -trainSingularity * m = -γ := by dsimp [γ]; ring
          rw [he]
    · rw [localRelativeSource, Set.indicator_of_notMem h]
      exact mul_nonneg hK.le (train_inner_power_nonneg γ _)
  have hg₀ : Integrable (fun y : E3 =>
      kernel (x + shift - y) * innerPowerSource γ (y - trainCenter i)) := by
    have hg := (train_inner_power_kernel_integrable γ hγ z).comp_add_right
      (-trainCenter i)
    have he : (fun y : E3 =>
        kernel (x + shift - y) * innerPowerSource γ (y - trainCenter i)) =
        fun y => kernel (z - (y + -trainCenter i)) *
          innerPowerSource γ (y + -trainCenter i) := by
      funext y
      have h : z - (y + -trainCenter i) = x + shift - y := by dsimp [z]; abel
      rw [h, sub_eq_add_neg y]
    rw [he]
    exact hg
  have hg : Integrable (fun y : E3 =>
      kernel (x + shift - y) * (K * innerPowerSource γ (y - trainCenter i))) := by
    have he : (fun y : E3 =>
        kernel (x + shift - y) * (K * innerPowerSource γ (y - trainCenter i))) =
        fun y => K * (kernel (x + shift - y) * innerPowerSource γ (y - trainCenter i)) :=
      by funext y; ring
    rw [he]
    exact hg₀.const_mul K
  have hf : Integrable (fun y : E3 =>
      kernel (x + shift - y) * localRelativeSource p P ε m i y) := by
    apply hg.mono' (hk.mul hmeas).aestronglyMeasurable
    filter_upwards [hle] with y hy
    change ‖kernel (x + shift - y) * localRelativeSource p P ε m i y‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_nonneg _) (hlocal y))]
    exact mul_le_mul_of_nonneg_left hy (kernel_nonneg _)
  exact ⟨hlocal, hmeas, hf⟩

/-- A nonnegative pointwise summable series with summable integrals is integrable. -/
theorem train_integrable_tsum_nonneg (F : ℤ → E3 → ℝ)
    (hm : ∀ l, Measurable (F l)) (hi : ∀ l, Integrable (F l))
    (hn : ∀ l y, 0 ≤ F l y) (hs : ∀ y, Summable (fun l => F l y))
    (hI : Summable (fun l => ∫ y, F l y)) :
    Integrable (fun y => ∑' l, F l y) := by
  have hmeas : Measurable (fun y => ∑' l, F l y) := Measurable.tsum hm
  have hnn : 0 ≤ᵐ[(volume : Measure E3)] (fun y => ∑' l, F l y) :=
    Filter.Eventually.of_forall fun y => tsum_nonneg fun l => hn l y
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  have he : (fun y => ENNReal.ofReal (∑' l, F l y)) =
      fun y => ∑' l, ENNReal.ofReal (F l y) := by
    funext y
    exact ENNReal.ofReal_tsum_of_nonneg (fun l => hn l y) (hs y)
  rw [he, lintegral_tsum (fun l => (hm l).ennreal_ofReal.aemeasurable)]
  have hI' : (fun l => ∫⁻ y, ENNReal.ofReal (F l y)) =
      fun l => ENNReal.ofReal (∫ y, F l y) := by
    funext l
    exact (ofReal_integral_eq_lintegral_ofReal (hi l)
      (Filter.Eventually.of_forall (hn l))).symm
  rw [hI', ← ENNReal.ofReal_tsum_of_nonneg
    (fun l => integral_nonneg (hn l)) hI]
  exact ENNReal.ofReal_lt_top

/-- The off-cell kernel integral is legitimate and has its individual center decay. -/
theorem off_cell_kernel_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ m : ℝ, 1 ≤ m → m ≤ p → ∀ (i : ℤ) (x : E3),
        Integrable (fun y => kernel (x + shift - y) * offCellSource p P ε m i y) ∧
        shiftedNewton (offCellSource p P ε m i) x ≤
          C * trainAmplitude p i ^ p * trainScale P ε i ^ (beta p * p) /
            (1 + ‖x - trainCenter (i - 1)‖) := by
  classical
  have hp : 3 < p := by linarith [hT.1.1]
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨c, C, hc, hC, hcore⟩ := train_core_envelope p P hT
  obtain ⟨A, hA, hdec⟩ := decay_source_bound p hp
  obtain ⟨J, hJ, hloc⟩ := local_relative_potential_bound p P hT
  obtain ⟨U, hU, hsum⟩ := off_cell_coefficient_summability p P hT
  refine ⟨(17 * C) ^ p * (A + J * U), by positivity, ?_⟩
  intro ε hε hε1 m hm hmp i x
  let a := trainAmplitude p i
  let s := trainScale P ε i
  let M := a * C * s ^ beta p
  let K := (17 * C) ^ p * a ^ p * s ^ (beta p * p)
  let R := 1 + ‖x - trainCenter (i - 1)‖
  let d (l : ℤ) := 1 + |(i : ℝ) - (l : ℝ)|
  let f : E3 → ℝ := fun y => trainPacket p P ε i y ^ p
  let H : E3 → ℝ := fun y => decaySource p (y - trainCenter i)
  let B : E3 → ℝ := (trainCell i)ᶜ.indicator
    (fun y => kernel (x + shift - y) * f y)
  let L (l : ℤ) : E3 → ℝ := if l = i then 0 else localRelativeSource p P ε m l
  let G (l : ℤ) (y : E3) := kernel (x + shift - y) * (f y * L l y)
  let V : ℤ → ℝ := fun l => offCellCoefficient p P l ^ m
  obtain ⟨ha, _, hs⟩ := train_coefficients_positive p P hT ε hε i
  have hM : 0 < M := mul_pos (mul_pos ha hC) (Real.rpow_pos_of_pos hs _)
  have hK : 0 < K := mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos ha _)) (Real.rpow_pos_of_pos hs _)
  have hR : 0 < R := by dsimp [R]; positivity
  have hd (l : ℤ) : 0 < d l := by dsimp [d]; positivity
  have hf (y : E3) : 0 ≤ f y :=
    Real.rpow_nonneg (trainEstimates_packet_pos p P hT ε hε i y).le _
  have hfc : Continuous f :=
    (trainEstimates_packet_continuous p P hT ε i).rpow_const
      (fun _ => Or.inr (by linarith))
  have hker : Measurable (fun y : E3 => kernel (x + shift - y)) := by
    have h : Measurable kernel := by
      unfold kernel
      exact (continuous_const.mul continuous_norm).measurable.inv
    exact h.comp (continuous_const.sub continuous_id).measurable
  have hMK : (17 * M) ^ p = K := by
    have he : 17 * M = (17 * C * a) * s ^ beta p := by dsimp [M]; ring
    rw [he, Real.mul_rpow (by positivity) (Real.rpow_nonneg hs.le _),
      Real.mul_rpow (by positivity) ha.le, ← Real.rpow_mul hs.le]
  have hpacket (y : E3) (D : ℝ) (hD : 0 < D) (hD' : D ≤ 17 * ‖y - trainCenter i‖) :
      f y ≤ K / D ^ p := by
    have hu : trainPacket p P ε i y ≤ M / (s + ‖y - trainCenter i‖) := by
      unfold trainPacket
      calc
        _ ≤ a * (C * s ^ beta p / (s + ‖y - trainCenter i‖)) :=
          mul_le_mul_of_nonneg_left (hcore ε hε hε1 i y).2 ha.le
        _ = _ := by dsimp [M]; ring
    have ht : D ≤ 17 * (s + ‖y - trainCenter i‖) := by linarith
    have hu' : trainPacket p P ε i y ≤ 17 * M / D := by
      apply hu.trans
      apply (div_le_div_iff₀ (by positivity : 0 < s + ‖y - trainCenter i‖) hD).2
      nlinarith only [mul_le_mul_of_nonneg_left ht hM.le]
    calc
      _ ≤ (17 * M / D) ^ p :=
        Real.rpow_le_rpow (trainEstimates_packet_pos p P hT ε hε i y).le hu'
          (by linarith)
      _ = _ := by rw [Real.div_rpow (by positivity) hD.le, hMK]
  have hdc : Continuous (decaySource p) := by
    unfold decaySource
    have hb : Continuous (fun y : E3 => 1 + ‖y‖) :=
      continuous_const.add continuous_norm
    exact hb.rpow_const (fun y => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖y‖)))
  have hHc : Continuous H := hdc.comp (continuous_id.sub continuous_const)
  have hHi : Integrable H := by
    simpa only [H, sub_eq_add_neg] using
      (decaySource_integrable p hp).comp_add_right (-trainCenter i)
  have hHint := (newton_integrable hHc hHi (x + shift)).1
  have hHn (y : E3) : 0 ≤ H y := Real.rpow_nonneg (by positivity) _
  have hBm : Measurable B :=
    (hker.mul hfc.measurable).indicator Metric.isOpen_ball.measurableSet.compl
  have hBn (y : E3) : 0 ≤ B y := by
    by_cases hy : y ∈ (trainCell i)ᶜ
    · dsimp only [B]
      rw [Set.indicator_of_mem hy]
      exact mul_nonneg (kernel_nonneg _) (hf y)
    · simp only [B, Set.indicator_of_notMem hy, le_rfl]
  have hBdom (y : E3) : B y ≤ K * (kernel (x + shift - y) * H y) := by
    by_cases hy : y ∈ (trainCell i)ᶜ
    · have hy' : y ∉ trainCell i := hy
      have hr : (1 : ℝ) / 16 ≤ ‖y - trainCenter i‖ := by
        simpa only [trainCell, Metric.mem_ball, dist_eq_norm, trainCellRadius, not_lt]
          using hy'
      have hh := hpacket y (1 + ‖y - trainCenter i‖) (by positivity) (by linarith)
      have he : K / (1 + ‖y - trainCenter i‖) ^ p = K * H y := by
        dsimp [H, decaySource]
        rw [Real.rpow_neg (by positivity)]
        ring
      rw [he] at hh
      dsimp only [B]
      rw [Set.indicator_of_mem hy]
      exact (mul_le_mul_of_nonneg_left hh (kernel_nonneg _)).trans_eq (by ring)
    · dsimp only [B]
      rw [Set.indicator_of_notMem hy]
      exact mul_nonneg hK.le (mul_nonneg (kernel_nonneg _) (hHn y))
  have hBi : Integrable B := by
    apply (hHint.const_mul K).mono' hBm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hBn y)]
      exact hBdom y
  have hBpot : (∫ y, B y) ≤ K * (A / R) := by
    calc
      _ ≤ ∫ y, K * (kernel (x + shift - y) * H y) :=
        integral_mono hBi (hHint.const_mul K) hBdom
      _ = K * newton (decaySource p) (x - trainCenter (i - 1)) := by
        rw [integral_const_mul]
        change K * newton H (x + shift) = _
        have he : H = fun y => decaySource p (y + -trainCenter i) := by
          funext y
          change decaySource p (y - trainCenter i) = decaySource p (y + -trainCenter i)
          rw [sub_eq_add_neg]
        rw [he, newton_source_translate, ← sub_eq_add_neg, train_center_shift i x]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdec _) hK.le
  have hlocal (l : ℤ) := train_local_relative_kernel_properties p P hT
    ε hε hε1 m hm hmp l x
  have hLn (l : ℤ) (y : E3) : 0 ≤ L l y := by
    by_cases hl : l = i
    · simp [L, hl]
    · simpa only [L, if_neg hl] using (hlocal l).1 y
  have hLm (l : ℤ) : Measurable (L l) := by
    by_cases hl : l = i
    · simp only [L, if_pos hl]
      exact measurable_const
    · simpa only [L, if_neg hl] using (hlocal l).2.1
  have hLzero (l : ℤ) (y : E3) (hy : y ∉ trainCell l) : L l y = 0 := by
    by_cases hl : l = i
    · simp [L, hl]
    · simp only [L, if_neg hl, localRelativeSource, Set.indicator_of_notMem hy]
  have hGn (l : ℤ) (y : E3) : 0 ≤ G l y :=
    mul_nonneg (kernel_nonneg _) (mul_nonneg (hf y) (hLn l y))
  have hGm (l : ℤ) : Measurable (G l) := hker.mul (hfc.measurable.mul (hLm l))
  have hGdom (l : ℤ) (y : E3) :
      G l y ≤ K / d l * (kernel (x + shift - y) * localRelativeSource p P ε m l y) := by
    have hn : 0 ≤ K / d l *
        (kernel (x + shift - y) * localRelativeSource p P ε m l y) :=
      mul_nonneg (div_nonneg hK.le (hd l).le) (mul_nonneg (kernel_nonneg _) ((hlocal l).1 y))
    by_cases hl : l = i
    · simpa only [G, L, if_pos hl, Pi.zero_apply, mul_zero] using hn
    · by_cases hy : y ∈ trainCell l
      · have hdist : d l ≤ 4 * ‖y - trainCenter i‖ :=
          train_cell_index_distance i l y hy (Ne.symm hl)
        have hdist' : d l ≤ 17 * ‖y - trainCenter i‖ := by
          linarith only [hdist, norm_nonneg (y - trainCenter i)]
        have hY := hpacket y (d l) (hd l) hdist'
        have hd1 : 1 ≤ d l := by
          dsimp only [d]
          exact le_add_of_nonneg_right (abs_nonneg _)
        have hdp : d l ≤ d l ^ p := by
          calc
            d l = d l ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 hp1
        have hY' := hY.trans (div_le_div_of_nonneg_left hK.le (hd l) hdp)
        simp only [G, L, if_neg hl]
        calc
          _ ≤ kernel (x + shift - y) * (K / d l * localRelativeSource p P ε m l y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hY' ((hlocal l).1 y)) (kernel_nonneg _)
          _ = _ := by ring
      · dsimp only [G]
        rw [hLzero l y hy, mul_zero, mul_zero]
        exact hn
  have hGi (l : ℤ) : Integrable (G l) := by
    apply ((hlocal l).2.2.const_mul (K / d l)).mono' (hGm l).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      change ‖G l y‖ ≤ K / d l *
        (kernel (x + shift - y) * localRelativeSource p P ε m l y)
      rw [Real.norm_of_nonneg (hGn l y)]
      exact hGdom l y
  have hVn (l : ℤ) : 0 ≤ V l := by
    obtain ⟨ha', hw', _⟩ := train_coefficients_positive p P hT ε hε l
    have hb : 0 < trainBackgroundFactor l := by unfold trainBackgroundFactor; positivity
    dsimp only [V, offCellCoefficient]
    exact Real.rpow_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hw'.le (Real.rpow_nonneg ha'.le _))
        (Real.rpow_nonneg hT.2.2.ratio_pos.le _)) (Real.rpow_nonneg hb.le _)) _
  have hGI (l : ℤ) : (∫ y, G l y) ≤ K * J / R * V l := by
    have hD := train_output_distance_comparison i l x
    change R ≤ d l * (1 + ‖x - trainCenter (l - 1)‖) at hD
    have hN := hloc ε hε hε1 m hm hmp l x
    change shiftedNewton (localRelativeSource p P ε m l) x ≤
      J * V l / (1 + ‖x - trainCenter (l - 1)‖) at hN
    calc
      _ ≤ ∫ y, K / d l * (kernel (x + shift - y) * localRelativeSource p P ε m l y) :=
        integral_mono (hGi l) ((hlocal l).2.2.const_mul (K / d l)) (hGdom l)
      _ = K / d l * shiftedNewton (localRelativeSource p P ε m l) x := by
        rw [integral_const_mul]; rfl
      _ ≤ K / d l * (J * V l / (1 + ‖x - trainCenter (l - 1)‖)) :=
        mul_le_mul_of_nonneg_left hN (div_nonneg hK.le (hd l).le)
      _ = K * J * V l / (d l * (1 + ‖x - trainCenter (l - 1)‖)) := by
        have hpos : 0 < 1 + ‖x - trainCenter (l - 1)‖ := by positivity
        field_simp [(hd l).ne', hpos.ne']
      _ ≤ K * J * V l / R :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hK.le hJ.le) (hVn l)) hR hD
      _ = _ := by ring
  have hVs : Summable V := (hsum m hm hmp).1
  have hGs : Summable (fun l => ∫ y, G l y) :=
    (hVs.mul_left (K * J / R)).of_norm_bounded (fun l => by
      rw [Real.norm_of_nonneg (integral_nonneg (hGn l))]
      exact hGI l)
  have hLs (y : E3) : Summable (fun l => L l y) := by
    by_cases hy : ∃ l : ℤ, y ∈ trainCell l
    · obtain ⟨j, hj⟩ := hy
      apply summable_of_ne_finset_zero (s := {j})
      intro l hl
      have hlj : l ≠ j := by simpa only [Finset.mem_singleton] using hl
      exact hLzero l y (train_cell_notMem_of_ne l j y hj hlj)
    · apply summable_of_ne_finset_zero (s := (∅ : Finset ℤ))
      intro l _
      exact hLzero l y (fun h => hy ⟨l, h⟩)
  have hpointS (y : E3) : Summable (fun l => G l y) :=
    ((hLs y).mul_left (f y)).mul_left (kernel (x + shift - y))
  have hGsi := train_integrable_tsum_nonneg G hGm hGi hGn hpointS hGs
  have hGsn : Summable (fun l => ∫ y, ‖G l y‖) := by
    have he : (fun l => ∫ y, ‖G l y‖) = fun l => ∫ y, G l y := by
      funext l
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => Real.norm_of_nonneg (hGn l y)
    rw [he]
    exact hGs
  have he : (fun y => kernel (x + shift - y) * offCellSource p P ε m i y) =
      fun y => B y + ∑' l, G l y := by
    funext y
    by_cases hy : y ∈ trainCell i
    · have hz (l : ℤ) : L l y = 0 := by
        by_cases hl : l = i
        · simp [L, hl]
        · exact hLzero l y (train_cell_notMem_of_ne l i y hy hl)
      have hy' : y ∉ (trainCell i)ᶜ := by simpa using hy
      simp only [offCellSource, Set.indicator_of_notMem hy', B, G, hz, mul_zero,
        tsum_zero, zero_add]
    · have hy' : y ∈ (trainCell i)ᶜ := hy
      simp only [offCellSource, B, Set.indicator_of_mem hy']
      have hsum :
          (∑' l : ℤ, if l = i then 0 else localRelativeSource p P ε m l y) =
            ∑' l : ℤ, L l y := by
        apply tsum_congr
        intro l
        by_cases hl : l = i
        · simp [L, hl]
        · simp [L, hl]
      rw [hsum]
      change kernel (x + shift - y) * (f y * (1 + ∑' l, L l y)) =
        kernel (x + shift - y) * f y + ∑' l, G l y
      simp only [G, tsum_mul_left]
      ring
  refine ⟨?_, ?_⟩
  · rw [he]
    exact hBi.add hGsi
  · change (∫ y, kernel (x + shift - y) * offCellSource p P ε m i y) ≤ _
    have hsplit : (∫ y, B y + ∑' l, G l y) =
        (∫ y, B y) + ∑' l, ∫ y, G l y := by
      calc
        _ = (∫ y, B y) + ∫ y, ∑' l, G l y := integral_add hBi hGsi
        _ = _ := congrArg (fun t : ℝ => (∫ y, B y) + t)
          (integral_tsum_of_summable_integral_norm hGi hGsn).symm
    rw [he]
    change (∫ y, B y + ∑' l, G l y) ≤ _
    rw [hsplit]
    calc
      _ ≤ K * (A / R) + ∑' l, K * J / R * V l :=
        add_le_add hBpot (hGs.tsum_le_tsum hGI (hVs.mul_left _))
      _ = K * (A / R) + (K * J / R) * (∑' l, V l) := by rw [tsum_mul_left]
      _ ≤ K * (A / R) + (K * J / R) * U :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsum m hm hmp).2
          (div_nonneg (mul_nonneg hK.le hJ.le) hR.le))
      _ = _ := by dsimp [K, a, s, R]; ring

/-- Every allocated off-cell source has its own translated Newtonian bound. -/
theorem off_cell_potential_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ m : ℝ, 1 ≤ m → m ≤ p → ∀ (i : ℤ) (x : E3),
        shiftedNewton (offCellSource p P ε m i) x ≤
          C * trainAmplitude p i ^ p * trainScale P ε i ^ (beta p * p) /
            (1 + ‖x - trainCenter (i - 1)‖) := by
  obtain ⟨C, hC, h⟩ := off_cell_kernel_bound p P hT
  exact ⟨C, hC, fun ε hε hε1 m hm hmp i x => (h ε hε hε1 m hm hmp i x).2⟩

/-- Division by the actual output profile gives the precise off-cell coefficient. -/
theorem off_cell_output_division (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (i : ℤ) (x : E3),
      (trainAmplitude p i ^ p * trainScale P ε i ^ (beta p * p) /
          (1 + ‖x - trainCenter (i - 1)‖)) /
          (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤
        C * (trainAmplitude p i ^ p / trainWeight p P (i - 1)) *
          trainScale P ε i ^ tau p * (1 + trainScale P ε i) := by
  obtain ⟨c, C, hc, hC, hcore⟩ := train_core_envelope p P hT
  have hκ := hT.2.2.ratio_pos
  let K := (P.ratio + 1) / (c * P.ratio ^ beta p)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro ε hε hε1 i x
  let a := trainAmplitude p i
  let w := trainWeight p P (i - 1)
  let t := trainScale P ε i
  let r := ‖x - trainCenter (i - 1)‖
  have ha : 0 < a := (train_coefficients_positive p P hT ε hε i).1
  have ht : 0 < t := (train_coefficients_positive p P hT ε hε i).2.2
  have hw : 0 < w := (train_coefficients_positive p P hT ε hε (i - 1)).2.1
  have hr : 0 ≤ r := norm_nonneg _
  have hrec := (train_coefficient_recurrences p P hT ε i).2
  have hlow := (hcore ε hε hε1 (i - 1) x).1
  rw [hrec] at hlow
  change c * (P.ratio * t) ^ beta p / (P.ratio * t + r) ≤
    trainCore p P ε (i - 1) x at hlow
  have hp : 1 < p := by linarith [hT.1.1]
  have hβ : beta p * p = tau p + beta p := by
    linarith [(scaling_identities p hp).2.2]
  have hpw : t ^ (beta p * p) = t ^ tau p * t ^ beta p := by
    rw [hβ, Real.rpow_add ht]
  have hratio : (P.ratio * t) ^ beta p = P.ratio ^ beta p * t ^ beta p :=
    Real.mul_rpow hκ.le ht.le
  have hpos : 0 < w * (c * (P.ratio * t) ^ beta p / (P.ratio * t + r)) := by positivity
  have hdiv : (P.ratio * t + r) / (1 + r) ≤ (P.ratio + 1) * (1 + t) := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + r)).2
    nlinarith only [ht.le, hr, hκ.le, mul_nonneg hκ.le ht.le,
      mul_nonneg hκ.le hr, mul_nonneg ht.le hr,
      mul_nonneg (mul_nonneg hκ.le ht.le) hr]
  change (a ^ p * t ^ (beta p * p) / (1 + r)) /
      (w * trainCore p P ε (i - 1) x) ≤ K * (a ^ p / w) * t ^ tau p * (1 + t)
  calc
    _ ≤ (a ^ p * t ^ (beta p * p) / (1 + r)) /
        (w * (c * (P.ratio * t) ^ beta p / (P.ratio * t + r))) :=
      div_le_div_of_nonneg_left (by positivity) hpos
        (mul_le_mul_of_nonneg_left hlow hw.le)
    _ = (a ^ p / w * t ^ tau p / (c * P.ratio ^ beta p)) *
        ((P.ratio * t + r) / (1 + r)) := by
      rw [hpw, hratio]
      field_simp [hw.ne', hc.ne', (Real.rpow_pos_of_pos hκ (beta p)).ne',
        (Real.rpow_pos_of_pos ht (beta p)).ne',
        (by positivity : P.ratio * t + r ≠ 0), (by positivity : 1 + r ≠ 0)]
    _ ≤ (a ^ p / w * t ^ tau p / (c * P.ratio ^ beta p)) *
        ((P.ratio + 1) * (1 + t)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = _ := by dsimp [K]; ring

/-- The two backward off-cell coefficients retain positive amplitude exponents. -/
theorem off_cell_negative_coefficients (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (i : ℤ) (hi : i ≤ -1) :
    trainAmplitude p i ^ p / trainWeight p P (i - 1) =
      trainAmplitude p i ^ (p / 4) ∧
    trainAmplitude p i ^ (p - 1) * trainWeight p P i /
        trainWeight p P (i - 1) =
      trainAmplitude p i ^ ((p - 1) / 4) := by
  constructor
  · simpa only [sub_zero, Real.rpow_zero, mul_one] using
      (trainEstimates_mixed_coeff p P hT 0 i).1 hi
  · simpa only [Real.rpow_one] using (trainEstimates_mixed_coeff p P hT 1 i).1 hi

/-- A forward scale is no greater than its global scale. -/
theorem train_forward_scale_le (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε) (i : ℤ) (hi : 0 ≤ i) :
    trainScale P ε i ≤ ε := by
  have hi' : 0 ≤ (i : ℝ) := by exact_mod_cast hi
  have h := train_scale_rpow p P hT ε hε i 1
  simp only [Real.rpow_one, neg_one_mul] at h
  rw [h]
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_one_of_one_le_of_nonpos hT.2.1.1.le (neg_nonpos.mpr hi')) hε.le).trans_eq
      (mul_one _)

/-- Both actual output coefficients gain the uniform off-cell scale power. -/
theorem off_cell_coefficient_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ i : ℤ,
      trainAmplitude p i ^ p / trainWeight p P (i - 1) *
          trainScale P ε i ^ tau p * (1 + trainScale P ε i) ≤ C * ε ^ tau p ∧
      trainAmplitude p i ^ (p - 1) * trainWeight p P i /
          trainWeight p P (i - 1) * trainScale P ε i ^ tau p *
          (1 + trainScale P ε i) ≤ C * ε ^ tau p := by
  have hp : 1 < p := by linarith [hT.1.1]
  have hκ := hT.2.2.ratio_pos
  have hτ : 0 < tau p := by unfold tau; linarith [hT.1.1]
  obtain ⟨A, hA, hback⟩ := train_backward_power_bound p P hT
    ((p - 1) / 4) (tau p + 1) (by linarith)
  let a₀ := trainAmplitude p 0
  have ha₀ : 0 < a₀ := (train_coefficients_positive p P hT 1 zero_lt_one 0).1
  let B := 2 * (a₀ ^ (p / 4) + a₀ ^ (p / 4 - 1))
  have hB : 0 < B := by dsimp [B]; positivity
  let K := 2 + 2 * A + B
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro ε hε hε1 i
  have hεp : 0 < ε ^ tau p := Real.rpow_pos_of_pos hε _
  have ha := (train_coefficients_positive p P hT ε hε i).1
  have ha1 := train_amplitude_le_one p P hT i
  have hs := (train_coefficients_positive p P hT ε hε i).2.2
  have hscale := train_scale_rpow p P hT ε hε i (tau p)
  by_cases hi : i ≤ -1
  · have h := off_cell_negative_coefficients p P hT i hi
    have hi' : (i : ℝ) ≤ 0 := by exact_mod_cast (show i ≤ 0 by omega)
    have hR : 1 ≤ P.ratio ^ (-(i : ℝ)) :=
      Real.one_le_rpow hT.2.1.1.le (neg_nonneg.mpr hi')
    have hs' : trainScale P ε i ≤ P.ratio ^ (-(i : ℝ)) := by
      unfold trainScale
      rw [← Real.rpow_intCast, Int.cast_neg]
      exact (mul_le_mul_of_nonneg_right hε1 (Real.rpow_nonneg hκ.le _)).trans_eq
        (one_mul _)
    have hsum : 1 + trainScale P ε i ≤ 2 * P.ratio ^ (-(i : ℝ)) := by linarith
    have hprod (r : ℝ) (hr : (p - 1) / 4 ≤ r) :
        trainAmplitude p i ^ r * P.ratio ^ (-(tau p + 1) * (i : ℝ)) ≤ A :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ha ha1 hr)
        (Real.rpow_nonneg hκ.le _)).trans (hback i hi)
    have hb (r : ℝ) (hr : (p - 1) / 4 ≤ r) :
        trainAmplitude p i ^ r * trainScale P ε i ^ tau p *
          (1 + trainScale P ε i) ≤ K * ε ^ tau p := by
      rw [hscale]
      calc
        _ ≤ trainAmplitude p i ^ r * (ε ^ tau p * P.ratio ^ (-tau p * (i : ℝ))) *
            (2 * P.ratio ^ (-(i : ℝ))) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 * (trainAmplitude p i ^ r *
            P.ratio ^ (-(tau p + 1) * (i : ℝ))) * ε ^ tau p := by
          have he : -(tau p + 1) * (i : ℝ) = -tau p * (i : ℝ) + -(i : ℝ) := by ring
          rw [he, Real.rpow_add hκ]
          ring
        _ ≤ K * ε ^ tau p := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (hprod r hr) (by norm_num)).trans
            (by dsimp [K]; linarith)) hεp.le
    rw [h.1, h.2]
    exact ⟨hb _ (by linarith), hb _ le_rfl⟩
  · by_cases hz : i = 0
    · subst i
      have hs0 : trainScale P ε 0 = ε := by simp [trainScale]
      have hm (m : ℝ) (hm : a₀ ^ (p / 4 - m) ≤
          a₀ ^ (p / 4) + a₀ ^ (p / 4 - 1)) :
          trainAmplitude p 0 ^ (p - m) * trainWeight p P 0 ^ m /
            trainWeight p P (0 - 1) * trainScale P ε 0 ^ tau p *
              (1 + trainScale P ε 0) ≤ K * ε ^ tau p := by
        rw [(trainEstimates_mixed_coeff p P hT m 0).2.1 rfl, hs0]
        calc
          _ ≤ a₀ ^ (p / 4 - m) * ε ^ tau p * 2 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (2 * a₀ ^ (p / 4 - m)) * ε ^ tau p := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hm (by norm_num)).trans
              (by dsimp [K, B]; linarith)) hεp.le
      have h0 := hm 0 (by
        rw [sub_zero]
        exact le_add_of_nonneg_right (Real.rpow_nonneg ha₀.le _))
      have h1 := hm 1 (le_add_of_nonneg_left (Real.rpow_nonneg ha₀.le _))
      constructor
      · simpa only [sub_zero, Real.rpow_zero, mul_one] using h0
      · simpa only [Real.rpow_one] using h1
    · have hi' : 1 ≤ i := by omega
      have hi0 : 0 ≤ i := by omega
      have hηt : P.ratio ^ (-tau p) ≤ trainEta p P :=
        ((le_max_left _ _).trans (le_max_right (1 / p)
          (max (P.ratio ^ (-tau p)) (P.ratio ^ (-alpha p / 4))))).trans
            (train_eta_bounds p P hT).1.le
      have hgeo := train_forward_power_le_one p P hT (tau p) hηt i hi0
      have hsmall := train_forward_scale_le p P hT ε hε i hi0
      have hm (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
          trainAmplitude p i ^ (p - m) * trainWeight p P i ^ m /
            trainWeight p P (i - 1) * trainScale P ε i ^ tau p *
              (1 + trainScale P ε i) ≤ K * ε ^ tau p := by
        rw [(trainEstimates_mixed_coeff p P hT m i).2.2 hi', hscale]
        have hpow : trainAmplitude p i ^ (p - m) ≤ 1 :=
          Real.rpow_le_one ha.le ha1 (by linarith)
        have hh : trainEta p P ^ ((m - 1) * (i : ℝ) + 1) *
            P.ratio ^ (-tau p * (i : ℝ)) ≤ 1 :=
          (mul_le_mul_of_nonneg_right
            (train_forward_mixed_weight_le p P hT m hm0 i hi0)
              (Real.rpow_nonneg hκ.le _)).trans hgeo
        have hη : 0 < trainEta p P := Real.rpow_pos_of_pos hκ _
        have hh0 : 0 ≤ trainEta p P ^ ((m - 1) * (i : ℝ) + 1) *
            P.ratio ^ (-tau p * (i : ℝ)) :=
          mul_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg hκ.le _)
        calc
          _ = ε ^ tau p * ((trainAmplitude p i ^ (p - m) *
              (trainEta p P ^ ((m - 1) * (i : ℝ) + 1) *
                P.ratio ^ (-tau p * (i : ℝ)))) * (1 + trainScale P ε i)) := by ring
          _ ≤ ε ^ tau p * (1 * 1 * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul hpow hh hh0 zero_le_one)
                (by linarith) (add_nonneg zero_le_one hs.le) (by norm_num)) hεp.le
          _ ≤ _ := by
            simp only [one_mul]
            rw [mul_comm (ε ^ tau p) 2]
            exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hεp.le
      constructor
      · simpa only [sub_zero, Real.rpow_zero, mul_one] using hm 0 le_rfl zero_le_one
      · simpa only [Real.rpow_one] using hm 1 zero_le_one le_rfl

/-- Both allocated off-cell potentials are small in their individual output norms. -/
theorem off_cell_weighted_potential_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ m : ℝ, 1 ≤ m → m ≤ p → ∀ (i : ℤ) (x : E3),
        shiftedNewton (offCellSource p P ε m i) x /
            (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤
          C * ε ^ tau p ∧
        shiftedNewton (fun y =>
            trainWeight p P i / trainAmplitude p i * offCellSource p P ε m i y) x /
            (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤
          C * ε ^ tau p := by
  obtain ⟨A, hA, hpot⟩ := off_cell_potential_bound p P hT
  obtain ⟨B, hB, hdiv⟩ := off_cell_output_division p P hT
  obtain ⟨C, hC, hcoeff⟩ := off_cell_coefficient_bounds p P hT
  refine ⟨A * B * C, by positivity, ?_⟩
  intro ε hε hε1 m hm hmp i x
  let a := trainAmplitude p i
  let w := trainWeight p P i
  let v := trainWeight p P (i - 1)
  let t := trainScale P ε i
  let r := ‖x - trainCenter (i - 1)‖
  let D := v * trainCore p P ε (i - 1) x
  let N := a ^ p * t ^ (beta p * p) / (1 + r)
  have ha : 0 < a := (train_coefficients_positive p P hT ε hε i).1
  have hw : 0 < w := (train_coefficients_positive p P hT ε hε i).2.1
  have hv : 0 < v := (train_coefficients_positive p P hT ε hε (i - 1)).2.1
  have hD : 0 < D := mul_pos hv (trainEstimates_core_pos p P hT ε hε (i - 1) x)
  have hQ : 0 ≤ w / a := div_nonneg hw.le ha.le
  have h₁ : shiftedNewton (offCellSource p P ε m i) x ≤ A * N := by
    have h := hpot ε hε hε1 m hm hmp i x
    exact h.trans_eq (by dsimp [N, a, t, r]; ring)
  have h₂ : N / D ≤ B * (a ^ p / v) * t ^ tau p * (1 + t) :=
    hdiv ε hε hε1 i x
  have h₃ := hcoeff ε hε hε1 i
  have hbound : shiftedNewton (offCellSource p P ε m i) x / D ≤
      A * B * (a ^ p / v * t ^ tau p * (1 + t)) := by
    calc
      _ ≤ (A * N) / D := (div_le_div_iff_of_pos_right hD).2 h₁
      _ = A * (N / D) := by ring
      _ ≤ A * (B * (a ^ p / v) * t ^ tau p * (1 + t)) :=
        mul_le_mul_of_nonneg_left h₂ hA.le
      _ = _ := by ring
  constructor
  · change shiftedNewton (offCellSource p P ε m i) x / D ≤ _
    exact hbound.trans ((mul_le_mul_of_nonneg_left h₃.1 (mul_nonneg hA.le hB.le)).trans_eq
      (by ring))
  · have he : shiftedNewton (fun y => w / a * offCellSource p P ε m i y) x =
        w / a * shiftedNewton (offCellSource p P ε m i) x := by
      unfold shiftedNewton newton
      rw [← integral_const_mul]
      congr 1
      funext y
      ring
    have hap : a ^ p = a ^ (p - 1) * a := by
      rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
    have hcoef : (w / a) * (a ^ p / v * t ^ tau p * (1 + t)) =
        a ^ (p - 1) * w / v * t ^ tau p * (1 + t) := by
      rw [hap]
      field_simp [ha.ne', hv.ne']
    change shiftedNewton (fun y => w / a * offCellSource p P ε m i y) x / D ≤ _
    rw [he]
    calc
      _ = (w / a) * (shiftedNewton (offCellSource p P ε m i) x / D) := by ring
      _ ≤ (w / a) * (A * B * (a ^ p / v * t ^ tau p * (1 + t))) :=
        mul_le_mul_of_nonneg_left hbound hQ
      _ = A * B * ((w / a) * (a ^ p / v * t ^ tau p * (1 + t))) := by ring
      _ = A * B * (a ^ (p - 1) * w / v * t ^ tau p * (1 + t)) := by rw [hcoef]
      _ ≤ _ := (mul_le_mul_of_nonneg_left h₃.2 (mul_nonneg hA.le hB.le)).trans_eq
        (by ring)

/-- The physical allocated residual at an output index. -/
def residualComponent (p : ℝ) (P : ProfileData) (ε : ℝ)
    (j : ℤ) (x : E3) : ℝ :=
  shiftedNewton (fun y =>
    trainPacket p P ε (j + 1) y ^ p *
      (trainSum p P ε y ^ p / trainDenominator p P ε y - 1)) x

/-- The physical allocated derivative at the zero correction. -/
def linearZeroComponent (p : ℝ) (P : ProfileData) (ε : ℝ)
    (q : ErrorSpace) (j : ℤ) (x : E3) : ℝ :=
  p * shiftedNewton (fun y =>
    trainPartition p P ε (j + 1) y * trainSum p P ε y ^ (p - 1) *
      errorSum p P ε q y) x

/-- The real power increment between two positive numbers is bounded by its upper derivative. -/
theorem train_rpow_sub_le (p a S : ℝ) (hp : 1 ≤ p)
    (ha : 0 < a) (has : a ≤ S) :
    S ^ p - a ^ p ≤ p * S ^ (p - 1) * (S - a) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => t ^ p) (f' := fun t : ℝ => p * t ^ (p - 1))
    (s := Set.Icc a S) (C := p * S ^ (p - 1))
    (fun t _ => (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt)
    (fun t ht => by
      have ht0 : 0 ≤ t := ha.le.trans ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (by linarith : 0 ≤ p) (Real.rpow_nonneg ht0 _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht0 ht.2 (by linarith)) (by linarith))
    (convex_Icc a S) (x := a) (y := S) ⟨le_rfl, has⟩ ⟨has, le_rfl⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr has)] at h
  exact (le_abs_self _).trans h

/-- A positive denominator between the own power and total power gives capped defects. -/
theorem train_scalar_defect_le (p a S D b C K : ℝ)
    (hp : 1 ≤ p) (ha : 0 < a) (has : a ≤ S) (hD : 0 < D) (hb : 0 < b)
    (hC : 0 < C) (hK : 0 < K) (hd : a ^ p ≤ D) (hd' : D ≤ S ^ p)
    (hcomp : S ^ p ≤ K * D) (hback : S - a ≤ C * b) :
    0 ≤ S ^ p / D - 1 ∧
      S ^ p / D - 1 ≤ (1 + K + (p + 1) * K * C) * min 1 (b / a) ∧
      |a * S ^ (p - 1) / D - 1| ≤
        (1 + K + (p + 1) * K * C) * min 1 (b / a) := by
  have hS : 0 < S := ha.trans_le has
  let R := S ^ p / D
  let T := (S - a) / S
  have hR1 : 1 ≤ R := (le_div_iff₀ hD).2 (by simpa only [one_mul] using hd')
  have hRK : R ≤ K := (div_le_iff₀ hD).2 hcomp
  have hT0 : 0 ≤ T := div_nonneg (sub_nonneg.mpr has) hS.le
  have hTcap : T ≤ C * (b / a) := by
    calc
      T ≤ (C * b) / S := (div_le_div_iff_of_pos_right hS).2 hback
      _ ≤ (C * b) / a := div_le_div_of_nonneg_left (by positivity) ha has
      _ = _ := by ring
  have hpow : S ^ p = S ^ (p - 1) * S := by
    rw [← Real.rpow_add_one hS.ne', sub_add_cancel]
  have hprod : S ^ (p - 1) * (S - a) / D = R * T := by
    dsimp [R, T]
    rw [hpow]
    field_simp [hD.ne', hS.ne']
  have hsmall : R - 1 ≤ p * (R * T) := by
    calc
      R - 1 = (S ^ p - D) / D := by dsimp [R]; field_simp [hD.ne']
      _ ≤ (S ^ p - a ^ p) / D :=
        (div_le_div_iff_of_pos_right hD).2 (by linarith)
      _ ≤ p * S ^ (p - 1) * (S - a) / D :=
        (div_le_div_iff_of_pos_right hD).2 (train_rpow_sub_le p a S hp ha has)
      _ = p * (R * T) := by rw [← hprod]; ring
  have hder : a * S ^ (p - 1) / D - 1 = (R - 1) - R * T := by
    dsimp [R, T]
    rw [hpow]
    field_simp [hD.ne', hS.ne']; ring
  have hRT : 0 ≤ R * T := mul_nonneg (by linarith) hT0
  have habs : |a * S ^ (p - 1) / D - 1| ≤ (p + 1) * (R * T) := by
    rw [hder]
    calc
      _ ≤ |R - 1| + |R * T| := abs_sub _ _
      _ = R - 1 + R * T := by rw [abs_of_nonneg (sub_nonneg.mpr hR1),
        abs_of_nonneg hRT]
      _ ≤ _ := by linarith
  have hderglob : |a * S ^ (p - 1) / D - 1| ≤ K + 1 := by
    have hnon : 0 ≤ a * S ^ (p - 1) / D := by positivity
    have hle : a * S ^ (p - 1) / D ≤ R := by
      dsimp [R]
      rw [hpow, mul_comm (S ^ (p - 1)) S]
      exact (div_le_div_iff_of_pos_right hD).2
        (mul_le_mul_of_nonneg_right has (Real.rpow_nonneg hS.le _))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let M := 1 + K + (p + 1) * K * C
  have hM : K + 1 ≤ M := by
    dsimp [M]
    linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ p + 1) hK.le) hC.le]
  have hM' : (p + 1) * K * C ≤ M := by dsimp [M]; linarith
  refine ⟨sub_nonneg.mpr hR1, ?_, ?_⟩
  · change R - 1 ≤ M * min 1 (b / a)
    by_cases h : b / a ≤ 1
    · rw [min_eq_right h]
      have hrt : R * T ≤ K * (C * (b / a)) :=
        mul_le_mul hRK hTcap hT0 hK.le
      calc
        R - 1 ≤ p * (R * T) := hsmall
        _ ≤ (p + 1) * (R * T) := mul_le_mul_of_nonneg_right (by linarith) hRT
        _ ≤ (p + 1) * (K * (C * (b / a))) :=
          mul_le_mul_of_nonneg_left hrt (by linarith)
        _ = ((p + 1) * K * C) * (b / a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hM' (div_nonneg hb.le ha.le)
    · rw [min_eq_left (le_of_not_ge h), mul_one]
      linarith
  · change _ ≤ M * min 1 (b / a)
    by_cases h : b / a ≤ 1
    · rw [min_eq_right h]
      calc
        _ ≤ (p + 1) * (R * T) := habs
        _ ≤ (p + 1) * (K * (C * (b / a))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hRK hTcap hT0 hK.le) (by linarith)
        _ = ((p + 1) * K * C) * (b / a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hM' (div_nonneg hb.le ha.le)
    · rw [min_eq_left (le_of_not_ge h), mul_one]
      exact hderglob.trans hM

/-- The two own-cell scalar defects are controlled by the same cap. -/
theorem train_scalar_cap_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (i : ℤ) (x : E3),
      x ∈ trainCell i →
      0 ≤ trainSum p P ε x ^ p / trainDenominator p P ε x - 1 ∧
      trainSum p P ε x ^ p / trainDenominator p P ε x - 1 ≤
        C * min 1 (trainBackground p ε i / trainPacket p P ε i x) ∧
      |trainPacket p P ε i x * trainSum p P ε x ^ (p - 1) /
          trainDenominator p P ε x - 1| ≤
        C * min 1 (trainBackground p ε i / trainPacket p P ε i x) := by
  obtain ⟨c, C, hc, hC, hcell⟩ := train_cell_background_bounds p P hT
  obtain ⟨K, hK, hcomp⟩ := train_denominator_comparison p P hT
  have hp : 1 ≤ p := by linarith [hT.1.1]
  have hC0 : 0 < C := hc.trans hC
  refine ⟨1 + K + (p + 1) * K * C, by positivity, ?_⟩
  intro ε hε hε1 i x hx
  have he : 0 < ε ∧ ε ≤ 1 := ⟨hε, hε1⟩
  have h := hcomp ε hε hε1 x
  exact train_scalar_defect_le p _ _ _ _ C K hp
    (trainEstimates_packet_pos p P hT ε hε i x)
    (train_packet_le_sum p P hT ε he i x)
    ((train_denominator_properties p P hT ε he).2.2 x)
    (train_background_pos p ε hε i) hC0 hK
    (train_packet_power_le_denominator p P hT ε he i x) h.1 h.2
    (hcell ε hε hε1 i x hx).2.1

/-- Each partition coefficient is bounded by one. -/
theorem train_partition_le_one (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (i : ℤ) (y : E3) :
    trainPartition p P ε i y ≤ 1 := by
  unfold trainPartition
  exact (div_le_iff₀ ((train_denominator_properties p P hT ε hε).2.2 y)).2
    (by simpa only [one_mul] using train_packet_power_le_denominator p P hT ε hε i y)

/-- Continuous powers of the train are integrable by the train Lebesgue estimate. -/
theorem train_sum_power_integrable (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    Integrable (fun y => trainSum p P ε y ^ p) := by
  obtain ⟨_, _, h⟩ := train_lp_bound p P hT
  have hi := (h ε hε.1 hε.2).1
  have he : (fun y => |trainSum p P ε y| ^ p) =
      (fun y => trainSum p P ε y ^ p) := by
    funext y
    rw [abs_of_pos (train_sum_pos p P hT ε hε y)]
  rw [he] at hi
  exact hi

/-- The scalar source defining the residual is continuous and absolutely integrable. -/
theorem train_residual_source_properties (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (i : ℤ) :
    Continuous (fun y => trainPacket p P ε i y ^ p *
      (trainSum p P ε y ^ p / trainDenominator p P ε y - 1)) ∧
    Integrable (fun y => trainPacket p P ε i y ^ p *
      (trainSum p P ε y ^ p / trainDenominator p P ε y - 1)) := by
  have hp : 0 ≤ p := by linarith [hT.1.1]
  have hd := train_denominator_properties p P hT ε hε
  have hc := (trainEstimates_packet_continuous p P hT ε i).rpow_const
    (fun _ => Or.inr hp)
  have hs := (train_sums_continuous p P hT ε hε 0).1.rpow_const
    (fun _ => Or.inr hp)
  have hc' : Continuous (fun y => trainPacket p P ε i y ^ p *
      (trainSum p P ε y ^ p / trainDenominator p P ε y - 1)) :=
    hc.mul ((hs.div hd.2.1 (fun y => (hd.2.2 y).ne')).sub
      (continuous_const : Continuous (fun _ : E3 => (1 : ℝ))))
  refine ⟨hc', ?_⟩
  apply (train_sum_power_integrable p P hT ε hε).mono' hc'.aestronglyMeasurable
  filter_upwards [] with y
  have hD := hd.2.2 y
  have hdp := train_denominator_le_sum_power p P hT ε hε y
  have hP := trainEstimates_packet_pos p P hT ε hε.1 i y
  have hnon : 0 ≤ trainSum p P ε y ^ p / trainDenominator p P ε y - 1 :=
    sub_nonneg.mpr ((le_div_iff₀ hD).2 (by simpa only [one_mul] using hdp))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hP.le _) hnon)]
  calc
    _ ≤ trainPacket p P ε i y ^ p *
        (trainSum p P ε y ^ p / trainDenominator p P ε y) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Real.rpow_nonneg hP.le _)
    _ = trainPartition p P ε i y * trainSum p P ε y ^ p := by
      unfold trainPartition
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (train_partition_le_one p P hT ε hε i y)
        (Real.rpow_nonneg (train_sum_pos p P hT ε hε y).le p)
      simpa only [one_mul] using h

/-- A family of continuous integrable sources has continuous normalized potentials. -/
theorem train_normalized_potential_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε)
    (f : ℤ → E3 → ℝ) (hc : ∀ j, Continuous (f j)) (hi : ∀ j, Integrable (f j))
    (c : ℝ) :
    Continuous (fun a : ℤ × E3 =>
      c * shiftedNewton (f a.1) (trainDenormalize P ε a.1 a.2) /
        (trainWeight p P a.1 * trainCore p P ε a.1
          (trainDenormalize P ε a.1 a.2))) := by
  apply continuous_prod_of_discrete_left.mpr
  intro j
  have hn : Continuous (trainDenormalize P ε j) := by
    unfold trainDenormalize
    fun_prop
  have hcore : Continuous (trainCore p P ε j) := by
    unfold trainCore
    exact continuous_const.mul (hT.2.2.contDiff.continuous.comp (by
      unfold trainNormalize
      fun_prop))
  have hpot : Continuous (shiftedNewton (f j)) :=
    (newton_contDiff_one (hc j) (hi j)).continuous.comp (by fun_prop)
  change Continuous (fun z : E3 =>
    c * shiftedNewton (f j) (trainDenormalize P ε j z) /
      (trainWeight p P j * trainCore p P ε j (trainDenormalize P ε j z)))
  exact ((continuous_const : Continuous (fun _ : E3 => c)).mul (hpot.comp hn)).div
    ((continuous_const : Continuous (fun _ : E3 => trainWeight p P j)).mul
      (hcore.comp hn)) (fun z => (mul_pos
      (train_coefficients_positive p P hT ε hε j).2.1
      (trainEstimates_core_pos p P hT ε hε j (trainDenormalize P ε j z))).ne')

/-- A mixed allocated source with one envelope factor is integrable and nonnegative. -/
theorem train_linear_majorant_properties (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (i : ℤ) :
    Continuous (fun y => trainPartition p P ε i y * trainSum p P ε y ^ (p - 1) *
      trainEnvelope p P ε y) ∧
    Integrable (fun y => trainPartition p P ε i y * trainSum p P ε y ^ (p - 1) *
      trainEnvelope p P ε y) := by
  have hp : 1 ≤ p := by linarith [hT.1.1]
  have hs := train_sums_continuous p P hT ε hε 0
  have ht := train_partition_properties p P hT ε hε
  have hp' : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hpow : Continuous (fun y => trainSum p P ε y ^ (p - 1)) :=
    hs.1.rpow_const (fun _ => Or.inr hp')
  have hc : Continuous (fun y => trainPartition p P ε i y *
      trainSum p P ε y ^ (p - 1) * trainEnvelope p P ε y) :=
    ((ht.1 i).mul hpow).mul hs.2.1
  refine ⟨hc, ?_⟩
  have hi := (train_mixed_integrability p P hT ε hε 1 ⟨zero_le_one, hp⟩).2
  simp only [Real.rpow_one] at hi
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards [] with y
  have hS := train_sum_pos p P hT ε hε y
  have hE := train_envelope_nonneg p P hT ε hε.1 y
  have hP := (ht.2.1 i y).le
  have hpow := Real.rpow_nonneg hS.le (p - 1)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hP hpow) hE)]
  calc
    _ = trainPartition p P ε i y * (trainSum p P ε y ^ (p - 1) *
        trainEnvelope p P ε y) := by ring
    _ ≤ 1 * (trainSum p P ε y ^ (p - 1) * trainEnvelope p P ε y) :=
      mul_le_mul_of_nonneg_right (train_partition_le_one p P hT ε hε i y)
        (mul_nonneg hpow hE)
    _ = _ := one_mul _

/-- The linear source is bounded in absolute value by its mixed envelope majorant. -/
theorem train_linear_source_le (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (i : ℤ) (y : E3) :
    |trainPartition p P ε i y * trainSum p P ε y ^ (p - 1) *
      errorSum p P ε q y| ≤
    ‖q‖ * (trainPartition p P ε i y * trainSum p P ε y ^ (p - 1) *
      trainEnvelope p P ε y) := by
  have hP := (train_partition_properties p P hT ε hε).2.1 i y
  have hS := train_sum_pos p P hT ε hε y
  have h := mul_nonneg hP.le (Real.rpow_nonneg hS.le (p - 1))
  rw [abs_mul, abs_of_nonneg h]
  calc
    _ ≤ (trainPartition p P ε i y * trainSum p P ε y ^ (p - 1)) *
        (‖q‖ * trainEnvelope p P ε y) :=
      mul_le_mul_of_nonneg_left (error_sum_bound p P hT ε hε q y) h
    _ = _ := by ring

/-- The source of the zero derivative is continuous and absolutely integrable. -/
theorem train_linear_source_properties (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (i : ℤ) :
    Continuous (fun y => trainPartition p P ε i y * trainSum p P ε y ^ (p - 1) *
      errorSum p P ε q y) ∧
    Integrable (fun y => trainPartition p P ε i y * trainSum p P ε y ^ (p - 1) *
      errorSum p P ε q y) := by
  have hp : 0 ≤ p - 1 := by linarith [hT.1.1]
  have hs := train_sums_continuous p P hT ε hε q
  have hc := (((train_partition_properties p P hT ε hε).1 i).mul
    (hs.1.rpow_const (fun _ => Or.inr hp))).mul hs.2.2
  refine ⟨hc, ?_⟩
  apply ((train_linear_majorant_properties p P hT ε hε i).2.const_mul ‖q‖).mono'
    hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => by
    rw [Real.norm_eq_abs]
    exact train_linear_source_le p P hT ε hε q i y)

/-- Absolute summability permits addition of the decoded correction series. -/
theorem train_error_sum_add (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q r : ErrorSpace) (x : E3) :
    errorSum p P ε (q + r) x = errorSum p P ε q x + errorSum p P ε r x := by
  have hq : Summable (fun j : ℤ => errorComponent p P ε q j x) :=
    (train_pointwise_summability p P hT ε hε q x).2.2.of_norm_bounded
      (fun j => by rw [Real.norm_eq_abs])
  have hr : Summable (fun j : ℤ => errorComponent p P ε r j x) :=
    (train_pointwise_summability p P hT ε hε r x).2.2.of_norm_bounded
      (fun j => by rw [Real.norm_eq_abs])
  unfold errorSum
  have he (j : ℤ) : errorComponent p P ε (q + r) j x =
      errorComponent p P ε q j x + errorComponent p P ε r j x := by
    unfold errorComponent
    change _ * (q (j, trainNormalize P ε j x) + r (j, trainNormalize P ε j x)) = _
    ring
  simp_rw [he]
  exact hq.tsum_add hr

/-- The decoded correction series commutes with multiplication by a real scalar. -/
theorem train_error_sum_smul (p : ℝ) (P : ProfileData)
    (ε c : ℝ) (q : ErrorSpace) (x : E3) :
    errorSum p P ε (c • q) x = c * errorSum p P ε q x := by
  unfold errorSum
  have he (j : ℤ) : errorComponent p P ε (c • q) j x =
      c * errorComponent p P ε q j x := by
    unfold errorComponent
    change _ * (c * q (j, trainNormalize P ε j x)) = _
    ring
  simp_rw [he]
  rw [tsum_mul_left]

/-- The normalized residual values. -/
def residualValue (p : ℝ) (P : ProfileData) (ε : ℝ) (a : ℤ × E3) : ℝ :=
  residualComponent p P ε a.1 (trainDenormalize P ε a.1 a.2) /
    (trainWeight p P a.1 *
      trainCore p P ε a.1 (trainDenormalize P ε a.1 a.2))

/-- The normalized residual is continuous. -/
theorem residual_value_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    Continuous (residualValue p P ε) := by
  let f : ℤ → E3 → ℝ := fun j y => trainPacket p P ε (j + 1) y ^ p *
    (trainSum p P ε y ^ p / trainDenominator p P ε y - 1)
  have h := train_normalized_potential_continuous p P hT ε hε.1 f
    (fun j => (train_residual_source_properties p P hT ε hε (j + 1)).1)
    (fun j => (train_residual_source_properties p P hT ε hε (j + 1)).2) 1
  change Continuous (fun a : ℤ × E3 =>
    shiftedNewton (f a.1) (trainDenormalize P ε a.1 a.2) /
      (trainWeight p P a.1 * trainCore p P ε a.1
        (trainDenormalize P ε a.1 a.2)))
  simpa only [one_mul] using h

/-- Away from its own cell, a packet is uniformly bounded by its background scale. -/
theorem train_packet_le_background_of_notMem (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (i : ℤ) (y : E3),
      y ∉ trainCell i → trainPacket p P ε i y ≤ B * trainBackground p ε i := by
  obtain ⟨_, C, _, hC, hcore⟩ := train_core_envelope p P hT
  obtain ⟨F, hF, hFn, hmoment⟩ := train_background_moment p P hT
  let M := ∑' j : ℤ, F j
  have hM : 0 ≤ M := tsum_nonneg hFn
  have hCM : 0 ≤ 16 * C * M := mul_nonneg (mul_nonneg (by norm_num) hC.le) hM
  refine ⟨1 + 16 * C * M, le_add_of_nonneg_right hCM, ?_⟩
  intro ε hε hε1 i y hy
  have hr : (1 / 16 : ℝ) ≤ ‖y - trainCenter i‖ := by
    rw [trainCell, Metric.mem_ball, dist_eq_norm, trainCellRadius] at hy
    exact le_of_not_gt hy
  obtain ⟨ha, _, hs⟩ := train_coefficients_positive p P hT ε hε i
  have hb := train_background_pos p ε hε i
  have hn : 0 ≤ C * trainScale P ε i ^ beta p :=
    mul_nonneg hC.le (Real.rpow_nonneg hs.le _)
  have hu : trainCore p P ε i y ≤ 16 * C * trainScale P ε i ^ beta p := by
    refine (hcore ε hε hε1 i y).2.trans ?_
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hs (norm_nonneg _))).2
    calc
      _ = (C * trainScale P ε i ^ beta p) * 1 := by ring
      _ ≤ (C * trainScale P ε i ^ beta p) *
          (16 * (trainScale P ε i + ‖y - trainCenter i‖)) :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      _ = _ := by ring
  have hterm : trainAmplitude p i * P.ratio ^ (-beta p * (i : ℝ)) *
      (1 + |(i : ℝ)|) ≤ M :=
    (hmoment i).1.trans (hF.le_tsum i (fun j _ => hFn j))
  calc
    trainPacket p P ε i y = trainAmplitude p i * trainCore p P ε i y := rfl
    _ ≤ trainAmplitude p i * (16 * C * trainScale P ε i ^ beta p) :=
      mul_le_mul_of_nonneg_left hu ha.le
    _ = (16 * C) * (trainAmplitude p i * P.ratio ^ (-beta p * (i : ℝ)) *
        (1 + |(i : ℝ)|)) * trainBackground p ε i := by
      rw [train_scale_rpow p P hT ε hε i (beta p)]
      unfold trainBackground trainBackgroundFactor
      have hden : (1 + |(i : ℝ)|) ≠ 0 := by positivity
      field_simp [hden]
    _ ≤ (16 * C) * M * trainBackground p ε i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm (by positivity)) hb.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hb.le

/-- The capped scalar defect estimate holds globally, not just in the own cell. -/
theorem train_scalar_defect_cap (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (i : ℤ) (y : E3),
      0 ≤ trainSum p P ε y ^ p / trainDenominator p P ε y - 1 ∧
      trainSum p P ε y ^ p / trainDenominator p P ε y - 1 ≤
        C * min 1 (trainBackground p ε i / trainPacket p P ε i y) := by
  obtain ⟨A, hA, hcap⟩ := train_scalar_cap_bounds p P hT
  obtain ⟨B, hB, hout⟩ := train_packet_le_background_of_notMem p P hT
  obtain ⟨K, hK, hcomp⟩ := train_denominator_comparison p P hT
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨A + K * B, by positivity, ?_⟩
  intro ε hε hε1 i y
  let a := trainPacket p P ε i y
  let b := trainBackground p ε i
  let S := trainSum p P ε y
  let D := trainDenominator p P ε y
  have ha : 0 < a := trainEstimates_packet_pos p P hT ε hε i y
  have hb : 0 < b := train_background_pos p ε hε i
  have hD : 0 < D := (train_denominator_properties p P hT ε ⟨hε, hε1⟩).2.2 y
  have hcmp : D ≤ S ^ p ∧ S ^ p ≤ K * D := hcomp ε hε hε1 y
  have hmin : 0 ≤ min 1 (b / a) := le_min zero_le_one (div_nonneg hb.le ha.le)
  change 0 ≤ S ^ p / D - 1 ∧ S ^ p / D - 1 ≤ (A + K * B) * min 1 (b / a)
  refine ⟨sub_nonneg.mpr ((le_div_iff₀ hD).2 (by simpa only [one_mul] using hcmp.1)),
    ?_⟩
  by_cases hy : y ∈ trainCell i
  · have h : S ^ p / D - 1 ≤ A * min 1 (b / a) :=
      (hcap ε hε hε1 i y hy).2.1
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hK.le hB0)) hmin)
  · have hab : a ≤ B * b := hout ε hε hε1 i y hy
    have hratio : 1 ≤ B * (b / a) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ ha).2
      rwa [one_mul]
    have hcap' : 1 ≤ B * min 1 (b / a) := by
      by_cases h : b / a ≤ 1
      · rw [min_eq_right h]
        exact hratio
      · rw [min_eq_left (le_of_not_ge h), mul_one]
        exact hB
    have hglob : S ^ p / D ≤ K := (div_le_iff₀ hD).2 hcmp.2
    calc
      _ ≤ K := by linarith
      _ = K * 1 := by ring
      _ ≤ K * (B * min 1 (b / a)) := mul_le_mul_of_nonneg_left hcap' hK.le
      _ = (K * B) * min 1 (b / a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hmin

/-- The capped own-packet density is nonnegative, continuous, and integrable. -/
theorem train_own_cap_properties (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (i : ℤ) :
    (∀ y, 0 ≤ ownCapSource p P ε i y) ∧
      Continuous (ownCapSource p P ε i) ∧ Integrable (ownCapSource p P ε i) := by
  have hp : 0 ≤ p := (train_base_pos p P hT).1.le
  have hb := train_background_pos p ε hε.1 i
  have ha (y : E3) := trainEstimates_packet_pos p P hT ε hε.1 i y
  have hnon (y : E3) : 0 ≤ ownCapSource p P ε i y :=
    mul_nonneg (Real.rpow_nonneg (ha y).le _)
      (le_min zero_le_one (div_nonneg hb.le (ha y).le))
  have hc := trainEstimates_packet_continuous p P hT ε i
  have hcont : Continuous (ownCapSource p P ε i) := by
    unfold ownCapSource
    exact (hc.rpow_const (fun _ => Or.inr hp)).mul
      (continuous_const.min (continuous_const.div hc (fun y => (ha y).ne')))
  refine ⟨hnon, hcont, ?_⟩
  apply (train_sum_power_integrable p P hT ε hε).mono' hcont.aestronglyMeasurable
  filter_upwards [] with y
  rw [Real.norm_eq_abs, abs_of_nonneg (hnon y)]
  calc
    ownCapSource p P ε i y ≤ trainPacket p P ε i y ^ p * 1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (ha y).le _)
    _ = trainPacket p P ε i y ^ p := mul_one _
    _ ≤ _ := Real.rpow_le_rpow (ha y).le (train_packet_le_sum p P hT ε hε i y) hp

/-- The allocated scalar defect is small after division by the output packet weight. -/
theorem train_allocated_defect_potential_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (j : ℤ) (x : E3),
      ‖residualComponent p P ε j x /
        (trainWeight p P j * trainCore p P ε j x)‖ ≤ C * ε ^ trainZeta := by
  obtain ⟨A, hA, hcap⟩ := train_scalar_defect_cap p P hT
  obtain ⟨B, hB, hpot⟩ := own_cap_potential_bound p P hT
  obtain ⟨C, hC, hcoeff⟩ := own_cap_output_bounds p P hT
  refine ⟨A * B * C, by positivity, ?_⟩
  intro ε hε hε1 j x
  let i := j + 1
  let f : E3 → ℝ := fun y => trainPacket p P ε i y ^ p *
    (trainSum p P ε y ^ p / trainDenominator p P ε y - 1)
  let g := ownCapSource p P ε i
  let D := trainWeight p P j * trainCore p P ε j x
  have hj : i - 1 = j := by dsimp [i]; omega
  have hw := (train_coefficients_positive p P hT ε hε j).2.1
  have hc := trainEstimates_core_pos p P hT ε hε j x
  have hD : 0 < D := mul_pos hw hc
  have hf := train_residual_source_properties p P hT ε ⟨hε, hε1⟩ i
  have hg := train_own_cap_properties p P hT ε ⟨hε, hε1⟩ i
  have hfg (y : E3) : 0 ≤ f y ∧ f y ≤ A * g y := by
    have h := hcap ε hε hε1 i y
    have hpw := Real.rpow_nonneg (trainEstimates_packet_pos p P hT ε hε i y).le p
    refine ⟨mul_nonneg hpw h.1, ?_⟩
    dsimp only [f, g, ownCapSource]
    calc
      _ ≤ trainPacket p P ε i y ^ p *
          (A * min 1 (trainBackground p ε i / trainPacket p P ε i y)) :=
        mul_le_mul_of_nonneg_left h.2 hpw
      _ = _ := by ring
  have hintf := (newton_integrable hf.1 hf.2 (x + shift)).1
  have hintg := (newton_integrable hg.2.1 hg.2.2 (x + shift)).1
  have hN0 : 0 ≤ shiftedNewton f x := by
    unfold shiftedNewton newton
    exact integral_nonneg (fun y => mul_nonneg (kernel_nonneg _) (hfg y).1)
  have hN : shiftedNewton f x ≤ A * shiftedNewton g x := by
    unfold shiftedNewton newton
    rw [← integral_const_mul]
    apply integral_mono_ae hintf (hintg.const_mul A)
    filter_upwards [] with y
    calc
      _ ≤ kernel (x + shift - y) * (A * g y) :=
        mul_le_mul_of_nonneg_left (hfg y).2 (kernel_nonneg _)
      _ = _ := by ring
  have hcapN := hpot ε hε hε1 i x
  have hcoef := (hcoeff ε hε hε1 i).1
  have hrec := (train_coefficient_recurrences p P hT ε i).1
  rw [hj] at hcapN hcoef hrec
  change ‖shiftedNewton f x / D‖ ≤ _
  rw [Real.norm_of_nonneg (div_nonneg hN0 hD.le)]
  calc
    _ ≤ A * shiftedNewton g x / D := (div_le_div_iff_of_pos_right hD).2 hN
    _ ≤ A * (B * ownCapHeight p P ε i ^ (-trainZeta) *
        trainPacket p P ε j x) / D :=
      (div_le_div_iff_of_pos_right hD).2 (mul_le_mul_of_nonneg_left hcapN hA.le)
    _ = (A * B) * (trainAmplitude p i ^ p / trainWeight p P j *
        ownCapHeight p P ε i ^ (-trainZeta)) := by
      dsimp only [D, trainPacket]
      rw [hrec]
      field_simp [hw.ne', hc.ne']
    _ ≤ (A * B) * (C * ε ^ trainZeta) :=
      mul_le_mul_of_nonneg_left hcoef (mul_nonneg hA.le hB.le)
    _ = _ := by ring

/-- The normalized residual is bounded. -/
theorem residual_value_bounded (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    ∃ C : ℝ, ∀ x y : ℤ × E3,
      dist (residualValue p P ε x) (residualValue p P ε y) ≤ C := by
  obtain ⟨C, _, hC⟩ := train_allocated_defect_potential_bound p P hT
  refine ⟨2 * (C * ε ^ trainZeta), ?_⟩
  apply BoundedContinuousFunction.dist_le_two_norm'
  intro a
  exact hC ε hε.1 hε.2 a.1 (trainDenormalize P ε a.1 a.2)

/-- The allocated residual as an element of the correction Banach space. -/
def trainResidual (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) : ErrorSpace where
  toFun := residualValue p P ε
  continuous_toFun := residual_value_continuous p P hT ε hε
  map_bounded' := residual_value_bounded p P hT ε hε

/-- The normalized values of the derivative at zero. -/
def linearZeroValue (p : ℝ) (P : ProfileData) (ε : ℝ)
    (q : ErrorSpace) (a : ℤ × E3) : ℝ :=
  linearZeroComponent p P ε q a.1 (trainDenormalize P ε a.1 a.2) /
    (trainWeight p P a.1 *
      trainCore p P ε a.1 (trainDenormalize P ε a.1 a.2))

/-- The normalized zero derivative has continuous values. -/
theorem linear_zero_value_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) :
    Continuous (linearZeroValue p P ε q) := by
  let f : ℤ → E3 → ℝ := fun j y => trainPartition p P ε (j + 1) y *
    trainSum p P ε y ^ (p - 1) * errorSum p P ε q y
  exact train_normalized_potential_continuous p P hT ε hε.1 f
    (fun j => (train_linear_source_properties p P hT ε hε q (j + 1)).1)
    (fun j => (train_linear_source_properties p P hT ε hε q (j + 1)).2) p

/-- Raising a sum of nonnegative numbers to a mixed power costs a uniform factor. -/
theorem train_rpow_add_le (a b m p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 1 ≤ m) (hmp : m ≤ p) :
    (a + b) ^ m ≤ (2 : ℝ) ^ p * (a ^ m + b ^ m) := by
  have hm0 : 0 ≤ m := by linarith
  have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hmp
  rcases le_total a b with hab | hba
  · calc
      _ ≤ (2 * b) ^ m := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hm0
      _ = (2 : ℝ) ^ m * b ^ m := Real.mul_rpow (by norm_num) hb
      _ ≤ (2 : ℝ) ^ p * b ^ m :=
        mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hb _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (Real.rpow_nonneg (by norm_num) _)
  · calc
      _ ≤ (2 * a) ^ m := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hm0
      _ = (2 : ℝ) ^ m * a ^ m := Real.mul_rpow (by norm_num) ha
      _ ≤ (2 : ℝ) ^ p * a ^ m :=
        mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg ha _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (Real.rpow_nonneg (by norm_num) _)

/-- The local contributions to an off-cell source have pointwise finite support. -/
theorem train_local_relative_sum_summable (p : ℝ) (P : ProfileData) (ε m : ℝ)
    (i : ℤ) (y : E3) :
    Summable (fun l : ℤ => if l = i then 0 else localRelativeSource p P ε m l y) := by
  classical
  by_cases hy : ∃ j : ℤ, y ∈ trainCell j
  · obtain ⟨j, hj⟩ := hy
    apply summable_of_ne_finset_zero (s := {j})
    intro l hl
    have hlj : l ≠ j := by simpa only [Finset.mem_singleton] using hl
    have hnot := train_cell_notMem_of_ne l j y hj hlj
    by_cases hli : l = i
    · simp only [if_pos hli]
    · simp only [if_neg hli, localRelativeSource, Set.indicator_of_notMem hnot]
  · apply summable_of_ne_finset_zero (s := (∅ : Finset ℤ))
    intro l _
    have hn : y ∉ trainCell l := fun hl => hy ⟨l, hl⟩
    by_cases hli : l = i
    · simp only [if_pos hli]
    · simp only [if_neg hli, localRelativeSource, Set.indicator_of_notMem hn]

/-- The ratio of background to total train is controlled by the capped own-cell ratio. -/
theorem train_background_ratio_le_cap (a b S c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (_hS : 0 < S) (hc : 0 < c) (haS : a ≤ S) (hbS : c * b ≤ S) :
    b / S ≤ (1 + c⁻¹) * min 1 (b / a) := by
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  by_cases h : b / a ≤ 1
  · rw [min_eq_right h]
    calc
      _ ≤ b / a := div_le_div_of_nonneg_left hb.le ha haS
      _ = 1 * (b / a) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hc') (div_nonneg hb.le ha.le)
  · rw [min_eq_left (le_of_not_ge h), mul_one]
    calc
      _ ≤ b / (c * b) := div_le_div_of_nonneg_left hb.le (mul_pos hc hb) hbS
      _ = c⁻¹ := by field_simp [hc.ne', hb.ne']
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

/-- A mixed source is dominated by an own-packet power, a capped power, and an off-cell source. -/
theorem train_mixed_source_majorant (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ m : ℝ, 1 ≤ m → m ≤ p → ∀ (i : ℤ) (y : E3),
        trainPartition p P ε i y * trainSum p P ε y ^ (p - m) *
            trainEnvelope p P ε y ^ m ≤
          C * ((trainWeight p P i / trainAmplitude p i) ^ m *
            trainPacket p P ε i y ^ p + ownCapSource p P ε i y +
              offCellSource p P ε m i y) := by
  classical
  obtain ⟨c, B, hc, hB, hcell⟩ := train_cell_background_bounds p P hT
  obtain ⟨K, hK, hden⟩ := train_denominator_comparison p P hT
  obtain ⟨J, hJ, hrel⟩ := train_relative_error_bounds p P hT
  have hB0 : 0 < B := hc.trans hB
  let T := B * (1 + c⁻¹)
  let A := (1 + T) ^ p
  let F := (1 + J) ^ p
  let M := 1 + A + F
  have hT0 : 0 < T := by dsimp [T]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hM1 : 1 ≤ M := by dsimp [M]; linarith
  have hMA : A ≤ M := by dsimp [M]; linarith
  have hMF : F ≤ M := by dsimp [M]; linarith
  refine ⟨K * (2 : ℝ) ^ p * M, by positivity, ?_⟩
  intro ε hε hε1 m hm hmp i y
  have hε' : 0 < ε ∧ ε ≤ 1 := ⟨hε, hε1⟩
  let a := trainPacket p P ε i y
  let b := trainBackground p ε i
  let S := trainSum p P ε y
  let E := trainEnvelope p P ε y
  let D := trainDenominator p P ε y
  let q := trainWeight p P i / trainAmplitude p i
  let r := min 1 (b / a)
  let W (l : ℤ) := if l = i then 0 else localRelativeSource p P ε m l y
  let u := ∑' l : ℤ, W l
  have ha : 0 < a := trainEstimates_packet_pos p P hT ε hε i y
  have hb : 0 < b := train_background_pos p ε hε i
  have hS : 0 < S := train_sum_pos p P hT ε hε' y
  have hE : 0 ≤ E := train_envelope_nonneg p P hT ε hε y
  have hD : 0 < D := (train_denominator_properties p P hT ε hε').2.2 y
  have hq : 0 < q := div_pos (train_coefficients_positive p P hT ε hε i).2.1
    (train_coefficients_positive p P hT ε hε i).1
  have hr : 0 ≤ r := le_min zero_le_one (div_nonneg hb.le ha.le)
  have hr1 : r ≤ 1 := min_le_left _ _
  have ht : 0 ≤ E / S := div_nonneg hE hS.le
  have hm0 : 0 ≤ m := by linarith
  have hp : 0 ≤ p := hm0.trans hmp
  have hWs : Summable W := train_local_relative_sum_summable p P ε m i y
  have hW (l : ℤ) : 0 ≤ W l := by
    by_cases hl : l = i
    · simp only [W, if_pos hl, le_rfl]
    · exact (by
        simpa only [W, if_neg hl] using
          (train_local_relative_kernel_properties p P hT ε hε hε1 m hm hmp l 0).1 y)
  have hu : 0 ≤ u := tsum_nonneg hW
  have hoff : 0 ≤ offCellSource p P ε m i y := by
    by_cases hy : y ∈ (trainCell i)ᶜ
    · rw [offCellSource, Set.indicator_of_mem hy]
      exact mul_nonneg (Real.rpow_nonneg ha.le _) (add_nonneg zero_le_one hu)
    · simp only [offCellSource, Set.indicator_of_notMem hy, le_rfl]
  have hcap : 0 ≤ ownCapSource p P ε i y :=
    mul_nonneg (Real.rpow_nonneg ha.le _) hr
  have hden' : S ^ p / D ≤ K := (div_le_iff₀ hD).2 (hden ε hε hε1 y).2
  have hsource :
      trainPartition p P ε i y * trainSum p P ε y ^ (p - m) *
          trainEnvelope p P ε y ^ m ≤ K * a ^ p * (E / S) ^ m := by
    change a ^ p / D * S ^ (p - m) * E ^ m ≤ _
    have he : a ^ p / D * S ^ (p - m) * E ^ m =
        a ^ p * (S ^ p / D) * (E / S) ^ m := by
      rw [Real.rpow_sub hS, Real.div_rpow hE hS.le]
      ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hden' (Real.rpow_nonneg ha.le _))
      (Real.rpow_nonneg ht _)).trans_eq (by ring)
  have hAm : T ^ m ≤ A :=
    (Real.rpow_le_rpow hT0.le (by linarith) hm0).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hmp)
  have hFm : J ^ m ≤ F :=
    (Real.rpow_le_rpow hJ.le (by linarith) hm0).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hmp)
  by_cases hy : y ∈ trainCell i
  · have haS : a ≤ S := train_packet_le_sum p P hT ε hε' i y
    have hh := hcell ε hε hε1 i y hy
    have hbS : c * b ≤ S := by
      have hh' : c * b ≤ S - a := hh.1
      linarith
    have hEq : E ≤ q * a + B * b := by
      have he : q * a = trainWeight p P i * trainCore p P ε i y := by
        dsimp only [q, a, trainPacket]
        field_simp [(train_coefficients_positive p P hT ε hε i).1.ne']
      rw [he]
      have h := hh.2.2
      change E - trainWeight p P i * trainCore p P ε i y ≤ B * b at h
      linarith
    have htr : E / S ≤ q + T * r := by
      calc
        _ ≤ (q * a + B * b) / S := (div_le_div_iff_of_pos_right hS).2 hEq
        _ = q * (a / S) + B * (b / S) := by ring
        _ ≤ q * 1 + B * ((1 + c⁻¹) * r) := add_le_add
          (mul_le_mul_of_nonneg_left ((div_le_iff₀ hS).2 (by simpa only [one_mul]
            using haS)) hq.le)
          (mul_le_mul_of_nonneg_left
            (train_background_ratio_le_cap a b S c ha hb hS hc haS hbS) hB0.le)
        _ = _ := by dsimp [T]; ring
    have hcapm : (T * r) ^ m ≤ A * r := by
      rw [Real.mul_rpow hT0.le hr]
      exact mul_le_mul hAm (Real.rpow_le_self_of_le_one hr hr1 hm)
        (Real.rpow_nonneg hr _) hA.le
    have htrm : (E / S) ^ m ≤ (2 : ℝ) ^ p * (M * (q ^ m + r)) := by
      calc
        _ ≤ (q + T * r) ^ m := Real.rpow_le_rpow ht htr hm0
        _ ≤ (2 : ℝ) ^ p * (q ^ m + (T * r) ^ m) :=
          train_rpow_add_le q (T * r) m p hq.le (mul_nonneg hT0.le hr) hm hmp
        _ ≤ (2 : ℝ) ^ p * (q ^ m + A * r) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hcapm) (by positivity)
        _ ≤ (2 : ℝ) ^ p * (M * q ^ m + M * r) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add ((one_mul (q ^ m)).symm.le.trans
            (mul_le_mul_of_nonneg_right hM1 (Real.rpow_nonneg hq.le _)))
            (mul_le_mul_of_nonneg_right hMA hr)
        _ = _ := by ring
    calc
      _ ≤ K * a ^ p * (E / S) ^ m := hsource
      _ ≤ K * a ^ p * ((2 : ℝ) ^ p * (M * (q ^ m + r))) :=
        mul_le_mul_of_nonneg_left htrm (by positivity)
      _ = K * (2 : ℝ) ^ p * M * (q ^ m * a ^ p + ownCapSource p P ε i y) := by
        change _ = K * (2 : ℝ) ^ p * M * (q ^ m * a ^ p + a ^ p * r)
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hoff) (by positivity)
  · have htrm : (E / S) ^ m ≤ (2 : ℝ) ^ p * (F * (1 + u)) := by
      by_cases h : ∃ l : ℤ, y ∈ trainCell l
      · obtain ⟨l, hl⟩ := h
        have hli : l ≠ i := by
          intro he
          subst l
          exact hy hl
        let R := relativeErrorFactor p P ε l y
        obtain ⟨hal, hwl, _⟩ := train_coefficients_positive p P hT ε hε l
        have hR : 0 ≤ R := by
          dsimp only [R, relativeErrorFactor]
          exact mul_nonneg (div_nonneg hwl.le hal.le)
            (le_min zero_le_one (div_nonneg
              (trainEstimates_packet_pos p P hT ε hε l y).le
              (train_background_pos p ε hε l).le))
        have hRsum : R ^ m ≤ u := by
          have he : W l = R ^ m := by
            simp only [W, if_neg hli, localRelativeSource, Set.indicator_of_mem hl, R]
          rw [← he]
          exact hWs.le_tsum l (fun j _ => hW j)
        have htr : E / S ≤ J * (1 + R) := (hrel ε hε hε1).1 l y hl
        calc
          _ ≤ (J * (1 + R)) ^ m := Real.rpow_le_rpow ht htr hm0
          _ = J ^ m * (1 + R) ^ m := Real.mul_rpow hJ.le (by positivity)
          _ ≤ F * ((2 : ℝ) ^ p * ((1 : ℝ) ^ m + R ^ m)) :=
            mul_le_mul hFm (train_rpow_add_le 1 R m p zero_le_one hR hm hmp)
              (Real.rpow_nonneg (by positivity) _) hF.le
          _ ≤ F * ((2 : ℝ) ^ p * (1 + u)) := by
            rw [Real.one_rpow]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (add_le_add le_rfl hRsum) (by positivity)) hF.le
          _ = _ := by ring
      · have htr : E / S ≤ J := (hrel ε hε hε1).2 y (fun l hl => h ⟨l, hl⟩)
        have h₂ : 1 ≤ (2 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp
        calc
          _ ≤ J ^ m := Real.rpow_le_rpow ht htr hm0
          _ ≤ F := hFm
          _ = 1 * (F * 1) := by ring
          _ ≤ _ := mul_le_mul h₂
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu) hF.le)
            (by positivity) (by positivity)
    have he : offCellSource p P ε m i y = a ^ p * (1 + u) := by
      have hy' : y ∈ (trainCell i)ᶜ := hy
      rw [offCellSource, Set.indicator_of_mem hy']
    calc
      _ ≤ K * a ^ p * (E / S) ^ m := hsource
      _ ≤ K * a ^ p * ((2 : ℝ) ^ p * (F * (1 + u))) :=
        mul_le_mul_of_nonneg_left htrm (by positivity)
      _ ≤ K * a ^ p * ((2 : ℝ) ^ p * (M * (1 + u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hMF (by positivity)) (by positivity)) (by positivity)
      _ = K * (2 : ℝ) ^ p * M * offCellSource p P ε m i y := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (add_nonneg
          (mul_nonneg (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg ha.le _)) hcap))
        (by positivity)

/-- The exact mixed own-packet coefficient is bounded uniformly over all indices and powers. -/
theorem train_mixed_coefficient_le (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℝ, 1 ≤ m → m ≤ p → ∀ i : ℤ,
      trainAmplitude p i ^ (p - m) * trainWeight p P i ^ m /
          trainWeight p P (i - 1) ≤ C := by
  let A := trainAmplitude p 0 ^ (p / 4 - p)
  have hA : 0 < A := Real.rpow_pos_of_pos (train_amplitude_bounds p P hT 0).1 _
  refine ⟨1 + A, by positivity, ?_⟩
  intro m hm hmp i
  have ha := train_amplitude_bounds p P hT i
  have hcoeff := trainEstimates_mixed_coeff p P hT m i
  by_cases hi : i ≤ -1
  · rw [hcoeff.1 hi]
    exact (Real.rpow_le_one ha.1.le ha.2 (by linarith)).trans
      (le_add_of_nonneg_right hA.le)
  · by_cases hz : i = 0
    · rw [hcoeff.2.1 hz]
      exact (Real.rpow_le_rpow_of_exponent_ge
        (train_amplitude_bounds p P hT 0).1 (train_amplitude_bounds p P hT 0).2
        (by linarith : p / 4 - p ≤ p / 4 - m)).trans (le_add_of_nonneg_left zero_le_one)
    · rw [hcoeff.2.2 (by omega)]
      have hi' : 0 ≤ (i : ℝ) := by exact_mod_cast (by omega : 0 ≤ i)
      have hm' : 0 ≤ (m - 1) * (i : ℝ) + 1 :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hm) hi') zero_le_one
      have hη := train_eta_pos p P hT
      have hη1 := (train_eta_bounds p P hT).2.le
      calc
        _ ≤ 1 * 1 := mul_le_mul (Real.rpow_le_one ha.1.le ha.2 (by linarith))
          (Real.rpow_le_one hη.le hη1 hm') (Real.rpow_nonneg hη.le _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact le_add_of_nonneg_right hA.le

/-- Uniform mixed-potential control, with all three dominating kernel integrals integrable. -/
theorem train_mixed_potential_uniform (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ m : ℝ, 1 ≤ m → m ≤ p → ∀ (i : ℤ) (x : E3),
        shiftedNewton (fun y =>
            trainPartition p P ε i y * trainSum p P ε y ^ (p - m) *
              trainEnvelope p P ε y ^ m) x /
            (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤ C := by
  obtain ⟨A, hA, hsrc⟩ := train_mixed_source_majorant p P hT
  obtain ⟨B, hB, hcoef⟩ := train_mixed_coefficient_le p P hT
  obtain ⟨C, hC, hcap⟩ := own_cap_potential_bound p P hT
  obtain ⟨J, hJ, hcapcoef⟩ := own_cap_output_bounds p P hT
  obtain ⟨U, _, hoffint⟩ := off_cell_kernel_bound p P hT
  obtain ⟨V, hV, hoff⟩ := off_cell_weighted_potential_bounds p P hT
  refine ⟨A * (B + C * J + V), by positivity, ?_⟩
  intro ε hε hε1 m hm hmp i x
  have hε' : 0 < ε ∧ ε ≤ 1 := ⟨hε, hε1⟩
  let a := trainAmplitude p i
  let w := trainWeight p P i
  let v := trainWeight p P (i - 1)
  let q := w / a
  let D := v * trainCore p P ε (i - 1) x
  let f : E3 → ℝ := fun y => trainPacket p P ε i y ^ p
  let g := ownCapSource p P ε i
  let h := offCellSource p P ε m i
  let z : E3 → ℝ := fun y =>
    trainPartition p P ε i y * trainSum p P ε y ^ (p - m) * trainEnvelope p P ε y ^ m
  have ha : 0 < a := (train_coefficients_positive p P hT ε hε i).1
  have hw : 0 < w := (train_coefficients_positive p P hT ε hε i).2.1
  have hv : 0 < v := (train_coefficients_positive p P hT ε hε (i - 1)).2.1
  have hcore : 0 < trainCore p P ε (i - 1) x :=
    trainEstimates_core_pos p P hT ε hε (i - 1) x
  have hD : 0 < D := mul_pos hv hcore
  have hq : 0 < q := div_pos hw ha
  have hp : 0 ≤ p := by linarith
  have hfc : Continuous f :=
    (trainEstimates_packet_continuous p P hT ε i).rpow_const (fun _ => Or.inr hp)
  have hfi : Integrable f := by
    apply (train_sum_power_integrable p P hT ε hε').mono' hfc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      change ‖trainPacket p P ε i y ^ p‖ ≤ trainSum p P ε y ^ p
      rw [Real.norm_of_nonneg (Real.rpow_nonneg
        (trainEstimates_packet_pos p P hT ε hε i y).le p)]
      exact Real.rpow_le_rpow (trainEstimates_packet_pos p P hT ε hε i y).le
        (train_packet_le_sum p P hT ε hε' i y) hp
  have hgp := train_own_cap_properties p P hT ε hε' i
  have hfk := (newton_integrable hfc hfi (x + shift)).1
  have hgk := (newton_integrable hgp.2.1 hgp.2.2 (x + shift)).1
  have hhk := (hoffint ε hε hε1 m hm hmp i x).1
  let F : E3 → ℝ := fun y => kernel (x + shift - y) *
    (q ^ m * f y + g y + h y)
  have hF : Integrable F := by
    have he : F = fun y =>
        q ^ m * (kernel (x + shift - y) * f y) +
          kernel (x + shift - y) * g y + kernel (x + shift - y) * h y := by
      funext y
      dsimp only [F]
      ring
    rw [he]
    exact ((hfk.const_mul (q ^ m)).add hgk).add hhk
  have hz (y : E3) : 0 ≤ z y := mul_nonneg (mul_nonneg
    ((train_partition_properties p P hT ε hε').2.1 i y).le
    (Real.rpow_nonneg (train_sum_pos p P hT ε hε' y).le _))
    (Real.rpow_nonneg (train_envelope_nonneg p P hT ε hε y) _)
  have hcont := train_sums_continuous p P hT ε hε' 0
  have hzc : Continuous z := by
    exact (((train_partition_properties p P hT ε hε').1 i).mul
      (hcont.1.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hmp)))).mul
      (hcont.2.1.rpow_const (fun _ => Or.inr (by linarith)))
  have hzint : Integrable (fun y => kernel (x + shift - y) * z y) := by
    have hk : Measurable kernel := by
      unfold kernel
      exact (continuous_const.mul continuous_norm).measurable.inv
    have hkm := hk.comp (continuous_const.sub continuous_id :
      Continuous (fun y : E3 => x + shift - y)).measurable
    apply (hF.const_mul A).mono' (hkm.mul hzc.measurable).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      change ‖kernel (x + shift - y) * z y‖ ≤ A * F y
      rw [Real.norm_of_nonneg (mul_nonneg (kernel_nonneg _) (hz y))]
      exact (mul_le_mul_of_nonneg_left (hsrc ε hε hε1 m hm hmp i y)
        (kernel_nonneg _)).trans_eq (by dsimp only [F]; ring)
  have hN : shiftedNewton z x ≤
      A * (q ^ m * shiftedNewton f x + shiftedNewton g x + shiftedNewton h x) := by
    calc
      _ ≤ ∫ y, A * F y := by
        unfold shiftedNewton newton
        apply integral_mono hzint (hF.const_mul A)
        intro y
        exact (mul_le_mul_of_nonneg_left (hsrc ε hε hε1 m hm hmp i y)
          (kernel_nonneg _)).trans_eq (by dsimp only [F]; ring)
      _ = _ := by
        rw [integral_const_mul]
        apply congrArg (fun t : ℝ => A * t)
        let F₁ : E3 → ℝ := fun y => q ^ m * (kernel (x + shift - y) * f y)
        let F₂ : E3 → ℝ := fun y => kernel (x + shift - y) * g y
        let F₃ : E3 → ℝ := fun y => kernel (x + shift - y) * h y
        have h₁ : Integrable F₁ := hfk.const_mul (q ^ m)
        have h₂ : Integrable F₂ := hgk
        have h₃ : Integrable F₃ := hhk
        have he : F = fun y => F₁ y + F₂ y + F₃ y := by
          funext y
          dsimp only [F, F₁, F₂, F₃]
          ring
        calc
          (∫ y, F y) = ∫ y, F₁ y + F₂ y + F₃ y := by rw [he]
          _ = (∫ y, F₁ y + F₂ y) + ∫ y, F₃ y := integral_add (h₁.add h₂) h₃
          _ = (∫ y, F₁ y) + (∫ y, F₂ y) + ∫ y, F₃ y :=
            congrArg (fun t : ℝ => t + ∫ y, F₃ y) (integral_add h₁ h₂)
          _ = _ := by
            change (∫ y, q ^ m * (kernel (x + shift - y) * f y)) +
              shiftedNewton g x + shiftedNewton h x = _
            rw [integral_const_mul]
            rfl
  have hNf : q ^ m * shiftedNewton f x / D ≤ B := by
    have he : q ^ m * a ^ p = a ^ (p - m) * w ^ m := by
      dsimp only [q]
      rw [Real.div_rpow hw.le ha.le, Real.rpow_sub ha]
      ring
    change q ^ m * shiftedNewton (fun y => trainPacket p P ε i y ^ p) x / D ≤ B
    rw [train_packet_potential p P hT ε hε]
    change q ^ m * (trainAmplitude p (i - 1) * trainCore p P ε (i - 1) x) / D ≤ B
    rw [(train_coefficient_recurrences p P hT ε i).1]
    calc
      _ = (q ^ m * a ^ p) / v := by
        dsimp only [D, a, v]
        field_simp [hv.ne', hcore.ne']
      _ ≤ _ := by rw [he]; exact hcoef m hm hmp i
  have hNg : shiftedNewton g x / D ≤ C * J := by
    have h := hcap ε hε hε1 i x
    have hj := (hcapcoef ε hε hε1 i).1
    have hzeta : ε ^ trainZeta ≤ 1 :=
      Real.rpow_le_one hε.le hε1 (by norm_num [trainZeta])
    calc
      _ ≤ C * ownCapHeight p P ε i ^ (-trainZeta) *
          trainPacket p P ε (i - 1) x / D := (div_le_div_iff_of_pos_right hD).2 h
      _ = C * (a ^ p / v * ownCapHeight p P ε i ^ (-trainZeta)) := by
        dsimp only [D, a, v, trainPacket]
        rw [(train_coefficient_recurrences p P hT ε i).1]
        field_simp [hv.ne', hcore.ne']
      _ ≤ C * (J * ε ^ trainZeta) := mul_le_mul_of_nonneg_left hj hC.le
      _ ≤ C * J := by
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzeta hJ.le)
          hC.le).trans_eq (by ring)
  have hNh : shiftedNewton h x / D ≤ V := by
    have hτ : 0 ≤ tau p := by unfold tau; linarith [hT.1.1]
    have h := (hoff ε hε hε1 m hm hmp i x).1
    exact h.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_one hε.le hε1 hτ) hV.le).trans_eq (mul_one _))
  change shiftedNewton z x / D ≤ _
  calc
    _ ≤ A * (q ^ m * shiftedNewton f x + shiftedNewton g x + shiftedNewton h x) / D :=
      (div_le_div_iff_of_pos_right hD).2 hN
    _ = A * (q ^ m * shiftedNewton f x / D +
        shiftedNewton g x / D + shiftedNewton h x / D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hNf hNg) hNh) hA.le

/-- The normalized zero derivative has bounded values. -/
theorem linear_zero_value_bounded (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) :
    ∃ C : ℝ, ∀ x y : ℤ × E3,
      dist (linearZeroValue p P ε q x) (linearZeroValue p P ε q y) ≤ C := by
  obtain ⟨C, hC, hpot⟩ := train_mixed_potential_uniform p P hT
  have hp : 0 < p := by linarith [hT.1.1]
  refine ⟨2 * (p * C * ‖q‖), ?_⟩
  apply BoundedContinuousFunction.dist_le_two_norm'
  intro a
  let x := trainDenormalize P ε a.1 a.2
  let i := a.1 + 1
  let g : E3 → ℝ := fun y => trainPartition p P ε i y * trainSum p P ε y ^ (p - 1) *
    trainEnvelope p P ε y
  let D := trainWeight p P a.1 * trainCore p P ε a.1 x
  have hD : 0 < D := mul_pos
    (train_coefficients_positive p P hT ε hε.1 a.1).2.1
    (trainEstimates_core_pos p P hT ε hε.1 a.1 x)
  have hg := train_linear_majorant_properties p P hT ε hε i
  have hint := (newton_integrable hg.1 hg.2 (x + shift)).1
  let f : E3 → ℝ := fun y => trainPartition p P ε i y * trainSum p P ε y ^ (p - 1) *
    errorSum p P ε q y
  have hN : |shiftedNewton f x| ≤ ‖q‖ * shiftedNewton g x := by
    unfold shiftedNewton newton
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hint.const_mul ‖q‖)
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _)]
    calc
      _ ≤ kernel (x + shift - y) * (‖q‖ * g y) :=
        mul_le_mul_of_nonneg_left (train_linear_source_le p P hT ε hε q i y)
          (kernel_nonneg _)
      _ = _ := by ring
  have hbound := hpot ε hε.1 hε.2 1 le_rfl (by linarith [hT.1.1]) i x
  have hj : i - 1 = a.1 := by dsimp [i]; omega
  rw [hj] at hbound
  simp only [Real.rpow_one] at hbound
  change shiftedNewton g x / D ≤ C at hbound
  change ‖p * shiftedNewton f x / D‖ ≤ _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hD, abs_mul, abs_of_pos hp]
  calc
    _ ≤ p * (‖q‖ * shiftedNewton g x) / D :=
      (div_le_div_iff_of_pos_right hD).2 (mul_le_mul_of_nonneg_left hN hp.le)
    _ = p * (shiftedNewton g x / D) * ‖q‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hp.le)
      (norm_nonneg _)

/-- The zero derivative applied to one correction. -/
def linearZeroAction (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (q : ErrorSpace) : ErrorSpace where
  toFun := linearZeroValue p P ε q
  continuous_toFun := linear_zero_value_continuous p P hT ε hε q
  map_bounded' := linear_zero_value_bounded p P hT ε hε q

/-- The zero derivative preserves addition. -/
theorem linear_zero_action_add (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q r : ErrorSpace) :
    linearZeroAction p P hT ε hε (q + r) =
      linearZeroAction p P hT ε hε q + linearZeroAction p P hT ε hε r := by
  apply BoundedContinuousFunction.ext
  intro a
  let x := trainDenormalize P ε a.1 a.2
  let i := a.1 + 1
  let f : ErrorSpace → E3 → ℝ := fun q y => trainPartition p P ε i y *
    trainSum p P ε y ^ (p - 1) * errorSum p P ε q y
  have hint (q : ErrorSpace) : Integrable (fun y => kernel (x + shift - y) * f q y) :=
    (newton_integrable (train_linear_source_properties p P hT ε hε q i).1
      (train_linear_source_properties p P hT ε hε q i).2 (x + shift)).1
  have he : shiftedNewton (f (q + r)) x = shiftedNewton (f q) x + shiftedNewton (f r) x := by
    unfold shiftedNewton newton
    rw [← integral_add (hint q) (hint r)]
    congr 1
    funext y
    dsimp [f]
    rw [train_error_sum_add p P hT ε hε]
    ring
  change p * shiftedNewton (f (q + r)) x / _ =
    p * shiftedNewton (f q) x / _ + p * shiftedNewton (f r) x / _
  rw [he]
  ring

/-- The zero derivative preserves scalar multiplication. -/
theorem linear_zero_action_smul (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (c : ℝ) (q : ErrorSpace) :
    linearZeroAction p P hT ε hε (c • q) = c • linearZeroAction p P hT ε hε q := by
  apply BoundedContinuousFunction.ext
  intro a
  let x := trainDenormalize P ε a.1 a.2
  let i := a.1 + 1
  let f : ErrorSpace → E3 → ℝ := fun q y => trainPartition p P ε i y *
    trainSum p P ε y ^ (p - 1) * errorSum p P ε q y
  have he : shiftedNewton (f (c • q)) x = c * shiftedNewton (f q) x := by
    unfold shiftedNewton newton
    rw [← integral_const_mul]
    congr 1
    funext y
    dsimp [f]
    rw [train_error_sum_smul]
    ring
  change p * shiftedNewton (f (c • q)) x / _ = c * (p * shiftedNewton (f q) x / _)
  rw [he]
  ring

/-- At each output coordinate the Newtonian integral is bounded in the correction norm. -/
theorem linear_zero_coordinate_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (a : ℤ × E3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ErrorSpace, ‖linearZeroValue p P ε q a‖ ≤ C * ‖q‖ := by
  let x := trainDenormalize P ε a.1 a.2
  let i := a.1 + 1
  let g : E3 → ℝ := fun y => trainPartition p P ε i y * trainSum p P ε y ^ (p - 1) *
    trainEnvelope p P ε y
  let D := trainWeight p P a.1 * trainCore p P ε a.1 x
  have hD : 0 < D := mul_pos
    (train_coefficients_positive p P hT ε hε.1 a.1).2.1
    (trainEstimates_core_pos p P hT ε hε.1 a.1 x)
  have hp : 0 < p := by linarith [hT.1.1]
  have hg := train_linear_majorant_properties p P hT ε hε i
  have hint := (newton_integrable hg.1 hg.2 (x + shift)).1
  have hn : 0 ≤ shiftedNewton g x := by
    unfold shiftedNewton newton
    apply integral_nonneg
    intro y
    exact mul_nonneg (kernel_nonneg _)
      (mul_nonneg (mul_nonneg ((train_partition_properties p P hT ε hε).2.1 i y).le
        (Real.rpow_nonneg (train_sum_pos p P hT ε hε y).le _))
        (train_envelope_nonneg p P hT ε hε.1 y))
  refine ⟨p * shiftedNewton g x / D, by positivity, ?_⟩
  intro q
  let f : E3 → ℝ := fun y => trainPartition p P ε i y * trainSum p P ε y ^ (p - 1) *
    errorSum p P ε q y
  have hpot : |shiftedNewton f x| ≤ ‖q‖ * shiftedNewton g x := by
    unfold shiftedNewton newton
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hint.const_mul ‖q‖)
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _)]
    calc
      _ ≤ kernel (x + shift - y) * (‖q‖ * g y) :=
        mul_le_mul_of_nonneg_left (train_linear_source_le p P hT ε hε q i y)
          (kernel_nonneg _)
      _ = _ := by ring
  change ‖p * shiftedNewton f x / D‖ ≤ _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hD, abs_mul, abs_of_pos hp]
  calc
    _ ≤ p * (‖q‖ * shiftedNewton g x) / D :=
      (div_le_div_iff_of_pos_right hD).2 (mul_le_mul_of_nonneg_left hpot hp.le)
    _ = _ := by ring

/-- The zero derivative is continuous in the correction norm. -/
theorem linear_zero_action_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    Continuous (linearZeroAction p P hT ε hε) := by
  let L : ErrorSpace →ₗ[ℝ] ErrorSpace :=
    { toFun := linearZeroAction p P hT ε hε
      map_add' := linear_zero_action_add p P hT ε hε
      map_smul' := linear_zero_action_smul p P hT ε hε }
  let F (a : ℤ × E3) : ErrorSpace →ₗ[ℝ] ℝ :=
    { toFun := fun q => L q a
      map_add' := fun q r => by
        change L (q + r) a = L q a + L r a
        rw [map_add]
        rfl
      map_smul' := fun c q => by
        change L (c • q) a = c * L q a
        rw [map_smul]
        rfl }
  classical
  choose C hC hbound using linear_zero_coordinate_bound p P hT ε hε
  let G (a : ℤ × E3) : ErrorSpace →L[ℝ] ℝ :=
    (F a).mkContinuous (C a) (hbound a)
  have hpt (q : ErrorSpace) : ∃ K : ℝ, ∀ a : ℤ × E3, ‖G a q‖ ≤ K :=
    ⟨‖L q‖, fun a => (L q).norm_coe_le_norm a⟩
  obtain ⟨K, hK⟩ := banach_steinhaus hpt
  have hK0 : 0 ≤ K := (norm_nonneg (G (0, 0))).trans (hK (0, 0))
  have hb (q : ErrorSpace) : ‖L q‖ ≤ K * ‖q‖ := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hK0 (norm_nonneg _))).mpr
    intro a
    exact ((G a).le_opNorm q).trans (mul_le_mul_of_nonneg_right (hK a) (norm_nonneg _))
  exact (L.mkContinuous K hb).continuous

/-- The allocated bounded linear derivative at the zero correction. -/
def linearZeroOperator (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) : ErrorSpace →L[ℝ] ErrorSpace where
  toLinearMap :=
    { toFun := linearZeroAction p P hT ε hε
      map_add' := linear_zero_action_add p P hT ε hε
      map_smul' := linear_zero_action_smul p P hT ε hε }
  cont := linear_zero_action_continuous p P hT ε hε

/-- The residual has a uniform quarter-power smallness estimate. -/
theorem train_residual_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1),
      ‖trainResidual p P hT ε hε‖ ≤ C * ε ^ trainZeta := by
  obtain ⟨C, hC, h⟩ := train_allocated_defect_potential_bound p P hT
  refine ⟨C, hC, ?_⟩
  intro ε hε
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro a
  exact h ε hε.1 hε.2 a.1 (trainDenormalize P ε a.1 a.2)

/-- Removing one correction from the sum removes its envelope from the absolute bound. -/
theorem train_error_sum_sub_component_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (i : ℤ) (y : E3) :
    |errorSum p P ε q y - errorComponent p P ε q i y| ≤
      ‖q‖ * (trainEnvelope p P ε y - trainWeight p P i * trainCore p P ε i y) := by
  let f : ℤ → ℝ := fun j => errorComponent p P ε q j y
  let g : ℤ → ℝ := fun j => trainWeight p P j * trainCore p P ε j y
  obtain ⟨_, hg, hfabs⟩ := train_pointwise_summability p P hT ε hε q y
  have hf : Summable f := Summable.of_norm (by exact hfabs)
  obtain ⟨_, hfeq⟩ := train_tsum_excluding f hf i
  obtain ⟨hg', hgeq⟩ := train_tsum_excluding g hg i
  have hfa := (train_tsum_excluding (fun j => |f j|) hfabs i).1
  have hf' : Summable (fun j : ℤ => |if j = i then 0 else f j|) :=
    hfa.congr (fun j => by by_cases hj : j = i <;> simp [hj])
  change |(∑' j, f j) - f i| ≤ ‖q‖ * ((∑' j, g j) - g i)
  rw [hfeq, hgeq]
  apply abs_tsum_le_mul_tsum_of_bound ‖q‖ hf' hg'
  intro j
  by_cases hj : j = i
  · simp [hj]
  · simp only [if_neg hj]
    change |errorComponent p P ε q j y| ≤
      ‖q‖ * (trainWeight p P j * trainCore p P ε j y)
    rw [← mul_assoc]
    exact error_component_bound p P hT ε hε.1 q j y

/-- The allocated linear density differs from the own-packet density only by capped and
off-cell sources, with the same two coefficients as in the potential estimates. -/
theorem train_linear_difference_source_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (q : ErrorSpace) (i : ℤ) (y : E3),
        |trainPartition p P ε i y * trainSum p P ε y ^ (p - 1) *
            errorSum p P ε q y -
          trainPacket p P ε i y ^ (p - 1) * errorComponent p P ε q i y| ≤
        ‖q‖ * M * (1 + trainWeight p P i / trainAmplitude p i) *
          (ownCapSource p P ε i y + offCellSource p P ε 1 i y) := by
  classical
  obtain ⟨c, B, hc, hB, hcell⟩ := train_cell_background_bounds p P hT
  obtain ⟨A, hA, hcap⟩ := train_scalar_cap_bounds p P hT
  obtain ⟨K, hK, hden⟩ := train_denominator_comparison p P hT
  obtain ⟨J, hJ, hrel⟩ := train_relative_error_bounds p P hT
  have hB0 := hc.trans hB
  let U := K * B * (1 + c⁻¹)
  let V := K * J
  let M := 1 + A + U + V
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hM : 0 < M := by dsimp [M]; linarith
  have hMA : A ≤ M := by dsimp [M]; linarith
  have hMU : U ≤ M := by dsimp [M]; linarith
  have hMV : V ≤ M := by dsimp [M]; linarith
  have hM1 : 1 ≤ M := by dsimp [M]; linarith
  refine ⟨M, hM, ?_⟩
  intro ε hε hε1 q i y
  have hε' : 0 < ε ∧ ε ≤ 1 := ⟨hε, hε1⟩
  let a := trainPacket p P ε i y
  let b := trainBackground p ε i
  let S := trainSum p P ε y
  let E := trainEnvelope p P ε y
  let D := trainDenominator p P ε y
  let Q := trainWeight p P i / trainAmplitude p i
  let t := errorSum p P ε q y
  let e := errorComponent p P ε q i y
  let L := a ^ p / D * S ^ (p - 1)
  let R := S ^ p / D
  let r := min 1 (b / a)
  let g := ownCapSource p P ε i y
  let h := offCellSource p P ε 1 i y
  have ha := trainEstimates_packet_pos p P hT ε hε i y
  have hb := train_background_pos p ε hε i
  have hS := train_sum_pos p P hT ε hε' y
  have hE := train_envelope_nonneg p P hT ε hε y
  have hD := (train_denominator_properties p P hT ε hε').2.2 y
  change 0 < a at ha
  change 0 < b at hb
  change 0 < S at hS
  change 0 ≤ E at hE
  change 0 < D at hD
  have hQ : 0 < Q := div_pos (train_coefficients_positive p P hT ε hε i).2.1
    (train_coefficients_positive p P hT ε hε i).1
  have hap : 0 ≤ a ^ p := Real.rpow_nonneg ha.le _
  have ha₁ : 0 ≤ a ^ (p - 1) := Real.rpow_nonneg ha.le _
  have hr : 0 ≤ r := le_min zero_le_one (div_nonneg hb.le ha.le)
  have hg : g = a ^ p * r := rfl
  have hg0 : 0 ≤ g := by rw [hg]; exact mul_nonneg hap hr
  have hL0 : 0 ≤ L := mul_nonneg (div_nonneg hap hD.le)
    (Real.rpow_nonneg hS.le _)
  have hR : R ≤ K := (div_le_iff₀ hD).2 (hden ε hε hε1 y).2
  have hR0 : 0 ≤ R := div_nonneg (Real.rpow_nonneg hS.le _) hD.le
  have hpa : a ^ p = a ^ (p - 1) * a := by
    rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
  have hpS : S ^ p = S ^ (p - 1) * S := by
    rw [← Real.rpow_add_one hS.ne', sub_add_cancel]
  have hL : L = a ^ p * R / S := by
    dsimp only [L, R]
    rw [hpS]
    field_simp [hS.ne', hD.ne']
  have hL' : L = a ^ (p - 1) * (a * S ^ (p - 1) / D) := by
    dsimp only [L]
    rw [hpa]
    ring
  have hQa : Q * a = trainWeight p P i * trainCore p P ε i y := by
    dsimp [Q, a, trainPacket]
    field_simp [(train_coefficients_positive p P hT ε hε i).1.ne']
  have he : |e| ≤ ‖q‖ * (Q * a) := by
    rw [hQa, ← mul_assoc]
    exact error_component_bound p P hT ε hε q i y
  have hown : |a ^ (p - 1) * e| ≤ ‖q‖ * (Q * a ^ p) := by
    rw [abs_mul, abs_of_nonneg ha₁]
    calc
      _ ≤ a ^ (p - 1) * (‖q‖ * (Q * a)) :=
        mul_le_mul_of_nonneg_left he ha₁
      _ = _ := by rw [hpa]; ring
  change |L * t - a ^ (p - 1) * e| ≤ ‖q‖ * M * (1 + Q) * (g + h)
  by_cases hy : y ∈ trainCell i
  · have hh := hcell ε hε hε1 i y hy
    have hcS : c * b ≤ S := by
      have h' : c * b ≤ S - a := hh.1
      linarith
    have haS : a ≤ S := train_packet_le_sum p P hT ε hε' i y
    have hbS := train_background_ratio_le_cap a b S c ha hb hS hc haS hcS
    have hdef : |a * S ^ (p - 1) / D - 1| ≤ A * r :=
      (hcap ε hε hε1 i y hy).2.2
    have hcross : |t - e| ≤ ‖q‖ * (B * b) :=
      (train_error_sum_sub_component_bound p P hT ε hε' q i y).trans
        (mul_le_mul_of_nonneg_left hh.2.2 (norm_nonneg q))
    have hsplit : L * t - a ^ (p - 1) * e =
        (a * S ^ (p - 1) / D - 1) * (a ^ (p - 1) * e) + L * (t - e) := by
      rw [hL']
      ring
    have h₁ : |(a * S ^ (p - 1) / D - 1) * (a ^ (p - 1) * e)| ≤
        ‖q‖ * (A * Q * g) := by
      rw [abs_mul]
      calc
        _ ≤ (A * r) * (‖q‖ * (Q * a ^ p)) :=
          mul_le_mul hdef hown (abs_nonneg _) (mul_nonneg hA.le hr)
        _ = _ := by rw [hg]; ring
    have hLb : L * b ≤ a ^ p * K * ((1 + c⁻¹) * r) := by
      rw [hL]
      calc
        _ = (a ^ p * R) * (b / S) := by ring
        _ ≤ (a ^ p * K) * ((1 + c⁻¹) * r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR hap) hbS
            (div_nonneg hb.le hS.le) (mul_nonneg hap hK.le)
    have h₂ : |L * (t - e)| ≤ ‖q‖ * (U * g) := by
      rw [abs_mul, abs_of_nonneg hL0]
      calc
        _ ≤ L * (‖q‖ * (B * b)) := mul_le_mul_of_nonneg_left hcross hL0
        _ = (‖q‖ * B) * (L * b) := by ring
        _ ≤ (‖q‖ * B) * (a ^ p * K * ((1 + c⁻¹) * r)) :=
          mul_le_mul_of_nonneg_left hLb (mul_nonneg (norm_nonneg q) hB0.le)
        _ = _ := by rw [hg]; dsimp [U]; ring
    have hh0 : h = 0 := by
      have hy' : y ∉ (trainCell i)ᶜ := fun hn => hn hy
      dsimp only [h, offCellSource]
      exact Set.indicator_of_notMem hy' _
    have hcoef : A * Q + U ≤ M * (1 + Q) := by
      calc
        _ ≤ M * Q + M := add_le_add (mul_le_mul_of_nonneg_right hMA hQ.le) hMU
        _ = _ := by ring
    rw [hsplit, hh0, add_zero]
    calc
      _ ≤ |(a * S ^ (p - 1) / D - 1) * (a ^ (p - 1) * e)| +
          |L * (t - e)| := abs_add_le _ _
      _ ≤ ‖q‖ * (A * Q * g) + ‖q‖ * (U * g) := add_le_add h₁ h₂
      _ = ‖q‖ * ((A * Q + U) * g) := by ring
      _ ≤ ‖q‖ * ((M * (1 + Q)) * g) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hg0) (norm_nonneg q)
      _ = _ := by ring
  · let W : ℤ → ℝ := fun l => if l = i then 0 else localRelativeSource p P ε 1 l y
    let u := ∑' l, W l
    have hp1 : (1 : ℝ) ≤ p := by linarith [hT.1.1]
    have hWs : Summable W := train_local_relative_sum_summable p P ε 1 i y
    have hW (l : ℤ) : 0 ≤ W l := by
      by_cases hl : l = i
      · simp [W, hl]
      · exact (by
          simpa only [W, if_neg hl] using
            (train_local_relative_kernel_properties p P hT ε hε hε1 1
              le_rfl hp1 l 0).1 y)
    have hu : 0 ≤ u := tsum_nonneg hW
    have hh : h = a ^ p * (1 + u) := by
      have hy' : y ∈ (trainCell i)ᶜ := hy
      dsimp only [h, offCellSource]
      rw [Set.indicator_of_mem hy']
    have hh0 : 0 ≤ h := by rw [hh]; exact mul_nonneg hap (by linarith)
    have hah : a ^ p ≤ h := by
      rw [hh]
      exact (mul_one (a ^ p)).symm.le.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu) hap)
    have hratio : E / S ≤ J * (1 + u) := by
      by_cases hcell' : ∃ l : ℤ, y ∈ trainCell l
      · obtain ⟨l, hl⟩ := hcell'
        have hli : l ≠ i := by intro heq; subst l; exact hy hl
        have heq : W l = relativeErrorFactor p P ε l y := by
          simp only [W, if_neg hli, localRelativeSource, Set.indicator_of_mem hl,
            Real.rpow_one]
        have hlu : relativeErrorFactor p P ε l y ≤ u := by
          rw [← heq]
          exact hWs.le_tsum l (fun j _ => hW j)
        exact ((hrel ε hε hε1).1 l y hl).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlu) hJ.le)
      · exact ((hrel ε hε hε1).2 y (fun l hl => hcell' ⟨l, hl⟩)).trans
          ((mul_one J).symm.le.trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu) hJ.le))
    have hLE : L * E ≤ V * h := by
      rw [hL]
      calc
        _ = (a ^ p * R) * (E / S) := by ring
        _ ≤ (a ^ p * K) * (J * (1 + u)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR hap) hratio
            (div_nonneg hE hS.le) (mul_nonneg hap hK.le)
        _ = _ := by rw [hh]; dsimp [V]; ring
    have ht : |t| ≤ ‖q‖ * E := error_sum_bound p P hT ε hε' q y
    have h₁ : |L * t| ≤ ‖q‖ * (V * h) := by
      rw [abs_mul, abs_of_nonneg hL0]
      calc
        _ ≤ L * (‖q‖ * E) := mul_le_mul_of_nonneg_left ht hL0
        _ = ‖q‖ * (L * E) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLE (norm_nonneg q)
    have h₂ : |a ^ (p - 1) * e| ≤ ‖q‖ * (Q * h) :=
      hown.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hah hQ.le) (norm_nonneg q))
    have hcoef : V + Q ≤ M * (1 + Q) := by
      calc
        _ ≤ M + M * Q := add_le_add hMV
          ((one_mul Q).symm.le.trans (mul_le_mul_of_nonneg_right hM1 hQ.le))
        _ = _ := by ring
    calc
      _ ≤ |L * t| + |a ^ (p - 1) * e| := abs_sub _ _
      _ ≤ ‖q‖ * (V * h) + ‖q‖ * (Q * h) := add_le_add h₁ h₂
      _ = ‖q‖ * ((V + Q) * h) := by ring
      _ ≤ ‖q‖ * ((M * (1 + Q)) * h) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hh0) (norm_nonneg q)
      _ ≤ ‖q‖ * ((M * (1 + Q)) * (g + h)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hg0)
            (mul_nonneg hM.le (add_nonneg zero_le_one hQ.le))) (norm_nonneg q)
      _ = _ := by ring

/-- The ideal own-packet linear density is continuous and absolutely integrable. -/
theorem train_own_linear_source_properties (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (i : ℤ) :
    Continuous (fun y => trainPacket p P ε i y ^ (p - 1) *
      errorComponent p P ε q i y) ∧
    Integrable (fun y => trainPacket p P ε i y ^ (p - 1) *
      errorComponent p P ε q i y) := by
  have hp : 0 ≤ p - 1 := by linarith [hT.1.1]
  have hnorm : Continuous (trainNormalize P ε i) := by
    unfold trainNormalize
    fun_prop
  have he : Continuous (errorComponent p P ε q i) := by
    unfold errorComponent
    exact (continuous_const.mul (train_core_continuous p P hT ε i)).mul
      ((error_slice_continuous q i).comp hnorm)
  have hc := ((trainEstimates_packet_continuous p P hT ε i).rpow_const
    (fun _ => Or.inr hp)).mul he
  refine ⟨hc, ?_⟩
  let Q := trainWeight p P i / trainAmplitude p i
  obtain ⟨ha, hw, _⟩ := train_coefficients_positive p P hT ε hε.1 i
  have hQ : 0 < Q := div_pos hw ha
  apply ((train_sum_power_integrable p P hT ε hε).const_mul (‖q‖ * Q)).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with y
  let a := trainPacket p P ε i y
  have ha' : 0 < a := trainEstimates_packet_pos p P hT ε hε.1 i y
  have hQa : Q * a = trainWeight p P i * trainCore p P ε i y := by
    dsimp [Q, a, trainPacket]
    field_simp [ha.ne']
  have hpw : a ^ p = a ^ (p - 1) * a := by
    rw [← Real.rpow_add_one ha'.ne', sub_add_cancel]
  have he' : |errorComponent p P ε q i y| ≤ ‖q‖ * (Q * a) := by
    rw [hQa, ← mul_assoc]
    exact error_component_bound p P hT ε hε.1 q i y
  change ‖a ^ (p - 1) * errorComponent p P ε q i y‖ ≤
    (‖q‖ * Q) * trainSum p P ε y ^ p
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ha'.le _)]
  calc
    _ ≤ a ^ (p - 1) * (‖q‖ * (Q * a)) :=
      mul_le_mul_of_nonneg_left he' (Real.rpow_nonneg ha'.le _)
    _ = (‖q‖ * Q) * a ^ p := by rw [hpw]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha'.le (train_packet_le_sum p P hT ε hε i y)
        (by linarith)) (mul_nonneg (norm_nonneg q) hQ.le)

/-- The own cap has the same uniform smallness bound with or without the own correction
coefficient. -/
theorem train_cap_weighted_potential_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (i : ℤ) (x : E3),
      shiftedNewton (ownCapSource p P ε i) x /
          (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤
        C * ε ^ trainZeta ∧
      (trainWeight p P i / trainAmplitude p i) *
        shiftedNewton (ownCapSource p P ε i) x /
          (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤
        C * ε ^ trainZeta := by
  obtain ⟨B, hB, hpot⟩ := own_cap_potential_bound p P hT
  obtain ⟨C, hC, hcoef⟩ := own_cap_output_bounds p P hT
  refine ⟨B * C, mul_pos hB hC, ?_⟩
  intro ε hε hε1 i x
  let a := trainAmplitude p i
  let w := trainWeight p P i
  let v := trainWeight p P (i - 1)
  let Q := w / a
  let H := ownCapHeight p P ε i ^ (-trainZeta)
  let N := shiftedNewton (ownCapSource p P ε i) x
  let D := v * trainCore p P ε (i - 1) x
  obtain ⟨ha, hw, _⟩ := train_coefficients_positive p P hT ε hε i
  have hv := (train_coefficients_positive p P hT ε hε (i - 1)).2.1
  have hc := trainEstimates_core_pos p P hT ε hε (i - 1) x
  have hD : 0 < D := mul_pos hv hc
  have hQ : 0 ≤ Q := div_nonneg hw.le ha.le
  have hN : N / D ≤ B * (a ^ p / v * H) := by
    calc
      _ ≤ B * H * trainPacket p P ε (i - 1) x / D :=
        (div_le_div_iff_of_pos_right hD).2 (hpot ε hε hε1 i x)
      _ = _ := by
        dsimp only [D, a, v, trainPacket]
        rw [(train_coefficient_recurrences p P hT ε i).1]
        field_simp [hv.ne', hc.ne']
  have hpow : a ^ p = a ^ (p - 1) * a := by
    rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
  have hqcoef : Q * (a ^ p / v * H) = a ^ (p - 1) * w / v * H := by
    dsimp only [Q]
    rw [hpow]
    have ha' : a ≠ 0 := ha.ne'
    calc
      _ = (a / a) * (a ^ (p - 1) * w / v * H) := by ring
      _ = _ := by rw [div_self ha', one_mul]
  change N / D ≤ _ ∧ Q * N / D ≤ _
  constructor
  · exact hN.trans ((mul_le_mul_of_nonneg_left (hcoef ε hε hε1 i).1 hB.le).trans_eq
      (by ring))
  · calc
      _ = Q * (N / D) := by ring
      _ ≤ Q * (B * (a ^ p / v * H)) := mul_le_mul_of_nonneg_left hN hQ
      _ = B * (a ^ (p - 1) * w / v * H) := by
        rw [← hqcoef]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hcoef ε hε hε1 i).2 hB.le).trans_eq
        (by ring)

/-- The potential of the linear density difference is small in each output weight. -/
theorem train_linear_difference_potential_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (q : ErrorSpace) (i : ℤ) (x : E3),
      |shiftedNewton (fun y => trainPartition p P ε i y *
          trainSum p P ε y ^ (p - 1) * errorSum p P ε q y) x -
        shiftedNewton (fun y => trainPacket p P ε i y ^ (p - 1) *
          errorComponent p P ε q i y) x| /
          (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤
        C * ε ^ trainZeta * ‖q‖ := by
  obtain ⟨A, hA, hsrc⟩ := train_linear_difference_source_bound p P hT
  obtain ⟨B, hB, hcap⟩ := train_cap_weighted_potential_bounds p P hT
  obtain ⟨C, hC, hoff⟩ := off_cell_weighted_potential_bounds p P hT
  obtain ⟨_, _, hoffint⟩ := off_cell_kernel_bound p P hT
  refine ⟨2 * A * (B + C), by positivity, ?_⟩
  intro ε hε hε1 q i x
  have hε' : 0 < ε ∧ ε ≤ 1 := ⟨hε, hε1⟩
  have hp1 : (1 : ℝ) ≤ p := by linarith [hT.1.1]
  let Q := trainWeight p P i / trainAmplitude p i
  let D := trainWeight p P (i - 1) * trainCore p P ε (i - 1) x
  let f : E3 → ℝ := fun y => trainPartition p P ε i y *
    trainSum p P ε y ^ (p - 1) * errorSum p P ε q y
  let g : E3 → ℝ := fun y => trainPacket p P ε i y ^ (p - 1) *
    errorComponent p P ε q i y
  let k := ownCapSource p P ε i
  let l := offCellSource p P ε 1 i
  have hQ : 0 ≤ Q := div_nonneg
    (train_coefficients_positive p P hT ε hε i).2.1.le
    (train_coefficients_positive p P hT ε hε i).1.le
  have hD : 0 < D := train_error_denominator_pos p P hT ε hε (i - 1) x
  have hf := train_linear_source_properties p P hT ε hε' q i
  have hg := train_own_linear_source_properties p P hT ε hε' q i
  have hk := train_own_cap_properties p P hT ε hε' i
  have hfi := (newton_integrable hf.1 hf.2 (x + shift)).1
  have hgi := (newton_integrable hg.1 hg.2 (x + shift)).1
  have hki := (newton_integrable hk.2.1 hk.2.2 (x + shift)).1
  have hli := (hoffint ε hε hε1 1 le_rfl hp1 i x).1
  have hN : |shiftedNewton f x - shiftedNewton g x| ≤
      ‖q‖ * A * (1 + Q) * (shiftedNewton k x + shiftedNewton l x) := by
    unfold shiftedNewton newton
    rw [← integral_sub hfi hgi, ← integral_add hki hli, ← integral_const_mul,
      ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((hki.add hli).const_mul (‖q‖ * A * (1 + Q)))
    filter_upwards [] with y
    have he : kernel (x + shift - y) * f y - kernel (x + shift - y) * g y =
        kernel (x + shift - y) * (f y - g y) := by ring
    rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _)]
    calc
      _ ≤ kernel (x + shift - y) *
          (‖q‖ * A * (1 + Q) * (k y + l y)) :=
        mul_le_mul_of_nonneg_left (hsrc ε hε hε1 q i y) (kernel_nonneg _)
      _ = _ := by
        change _ = ‖q‖ * A * (1 + Q) *
          (kernel (x + shift - y) * k y + kernel (x + shift - y) * l y)
        ring
  obtain ⟨hk₁, hk₂⟩ := hcap ε hε hε1 i x
  obtain ⟨hl₁, hl₂⟩ := hoff ε hε hε1 1 le_rfl hp1 i x
  have he : shiftedNewton (fun y => Q * l y) x = Q * shiftedNewton l x := by
    unfold shiftedNewton newton
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  change shiftedNewton (fun y => Q * l y) x / D ≤ C * ε ^ tau p at hl₂
  rw [he] at hl₂
  have hpow : ε ^ tau p ≤ ε ^ trainZeta :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by
      unfold tau trainZeta
      linarith [hT.1.1])
  have hl₁' : shiftedNewton l x / D ≤ C * ε ^ trainZeta :=
    hl₁.trans (mul_le_mul_of_nonneg_left hpow hC.le)
  have hl₂' : Q * shiftedNewton l x / D ≤ C * ε ^ trainZeta :=
    hl₂.trans (mul_le_mul_of_nonneg_left hpow hC.le)
  have hsum : (1 + Q) * (shiftedNewton k x + shiftedNewton l x) / D ≤
      2 * (B + C) * ε ^ trainZeta := by
    calc
      _ = (shiftedNewton k x / D + Q * shiftedNewton k x / D) +
          (shiftedNewton l x / D + Q * shiftedNewton l x / D) := by ring
      _ ≤ (B * ε ^ trainZeta + B * ε ^ trainZeta) +
          (C * ε ^ trainZeta + C * ε ^ trainZeta) :=
        add_le_add (add_le_add hk₁ hk₂) (add_le_add hl₁' hl₂')
      _ = _ := by ring
  change |shiftedNewton f x - shiftedNewton g x| / D ≤ _
  calc
    _ ≤ ‖q‖ * A * (1 + Q) * (shiftedNewton k x + shiftedNewton l x) / D :=
      (div_le_div_iff_of_pos_right hD).2 hN
    _ = (‖q‖ * A) * ((1 + Q) * (shiftedNewton k x + shiftedNewton l x) / D) := by ring
    _ ≤ (‖q‖ * A) * (2 * (B + C) * ε ^ trainZeta) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg (norm_nonneg q) hA.le)
    _ = _ := by ring

/-- The actual zero derivative is uniformly close to the ideal transfer. -/
theorem train_linear_comparison (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1),
      ‖linearZeroOperator p P hT ε hε - idealOperator p P hT‖ ≤
        C * ε ^ trainZeta := by
  obtain ⟨C, hC, hpot⟩ := train_linear_difference_potential_bound p P hT
  have hp : 0 < p := by linarith [hT.1.1]
  refine ⟨p * C, mul_pos hp hC, ?_⟩
  intro ε hε
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (mul_nonneg hp.le hC.le) (Real.rpow_nonneg hε.1.le _))
  intro q
  rw [sub_apply]
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro a
  let x := trainDenormalize P ε a.1 a.2
  let i := a.1 + 1
  let D := trainWeight p P a.1 * trainCore p P ε a.1 x
  let f : E3 → ℝ := fun y => trainPartition p P ε i y *
    trainSum p P ε y ^ (p - 1) * errorSum p P ε q y
  let g : E3 → ℝ := fun y => trainPacket p P ε i y ^ (p - 1) *
    errorComponent p P ε q i y
  have hj : i - 1 = a.1 := by dsimp [i]; omega
  have hD : 0 < D := train_error_denominator_pos p P hT ε hε.1 a.1 x
  have hideal := ideal_operator_physical p P hT ε hε.1 q i x
  rw [hj] at hideal
  change D * idealOperator p P hT q (a.1, trainNormalize P ε a.1 x) =
    p * shiftedNewton g x at hideal
  have hx : trainNormalize P ε a.1 x = a.2 :=
    train_normalize_denormalize p P hT ε hε.1 a.1 a.2
  rw [hx] at hideal
  have he : idealOperator p P hT q a = p * shiftedNewton g x / D := by
    apply (eq_div_iff hD.ne').2
    rw [mul_comm]
    exact hideal
  have h := hpot ε hε.1 hε.2 q i x
  rw [hj] at h
  change |shiftedNewton f x - shiftedNewton g x| / D ≤
    C * ε ^ trainZeta * ‖q‖ at h
  change ‖p * shiftedNewton f x / D - idealOperator p P hT q a‖ ≤ _
  rw [he]
  have hdiff : p * shiftedNewton f x / D - p * shiftedNewton g x / D =
      p * (shiftedNewton f x - shiftedNewton g x) / D := by ring
  rw [hdiff, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hp, abs_of_pos hD]
  calc
    _ = p * (|shiftedNewton f x - shiftedNewton g x| / D) := by ring
    _ ≤ p * (C * ε ^ trainZeta * ‖q‖) := mul_le_mul_of_nonneg_left h hp.le
    _ = _ := by ring

/-- The exact own-packet coefficients for every real mixed exponent. -/
theorem train_mixed_own_coefficients (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (m : ℝ) (_hm : 1 ≤ m ∧ m ≤ p) (i : ℤ) :
    (i ≤ -1 →
      trainAmplitude p i ^ (p - m) * trainWeight p P i ^ m /
          trainWeight p P (i - 1) =
        trainAmplitude p i ^ ((p - m) / 4)) ∧
    (i = 0 →
      trainAmplitude p i ^ (p - m) * trainWeight p P i ^ m /
          trainWeight p P (i - 1) =
        trainAmplitude p 0 ^ (p / 4 - m)) ∧
    (1 ≤ i →
      trainAmplitude p i ^ (p - m) * trainWeight p P i ^ m /
          trainWeight p P (i - 1) =
        trainAmplitude p i ^ (p - m) *
          trainEta p P ^ ((m - 1) * (i : ℝ) + 1)) := by
  exact trainEstimates_mixed_coeff p P hT m i

/-- At the highest mixed power the backward own-packet coefficient equals one. -/
theorem train_mixed_endpoint_coefficient (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (i : ℤ) (hi : i ≤ -1) :
    trainWeight p P i ^ p / trainWeight p P (i - 1) = 1 := by
  simpa only [sub_self, Real.rpow_zero, zero_div, one_mul] using
    (trainEstimates_mixed_coeff p P hT p i).1 hi

/-- Mixed source potentials are uniformly bounded in every individual output norm. -/
theorem train_mixed_potential_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ m : ℝ, 1 ≤ m → m ≤ p → ∀ (i : ℤ) (x : E3),
        shiftedNewton (fun y =>
            trainPartition p P ε i y * trainSum p P ε y ^ (p - m) *
              trainEnvelope p P ε y ^ m) x /
            (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤ C := by
  exact train_mixed_potential_uniform p P hT

end QED.E109
end

end

section
-- source module QED.E109.Counterexample

/-!
# A positive subcritical solution of the shifted Lane–Emden equation

The allocated nonlinear map and the phased bilateral inverse give a contraction on a closed ball.
Its corrected packets are nonnegative and sum to a positive shifted potential. Newtonian regularity
and coordinate transport supply a classical counterexample to the published nonexistence claim.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators BoundedContinuousFunction

namespace QED.E109

/-- The train sum and its envelope are nonnegative. -/
theorem counterexample_sums_nonneg (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (x : E3) :
    0 ≤ trainSum p P ε x ∧ 0 ≤ trainEnvelope p P ε x := by
  constructor
  · exact tsum_nonneg (fun j => (trainEstimates_packet_pos p P hT ε hε j x).le)
  · exact tsum_nonneg (fun j => mul_nonneg
      (train_coefficients_positive p P hT ε hε j).2.1.le
      (trainEstimates_core_pos p P hT ε hε j x).le)

/-- Each partition component is at most one. -/
theorem counterexample_partition_le_one (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (i : ℤ) (x : E3) :
    trainPartition p P ε i x ≤ 1 := by
  have h := train_partition_properties p P hT ε hε
  rw [← h.2.2.2 x]
  exact (h.2.2.1 x).le_tsum i (fun j _ => (h.2.1 j x).le)

/-- A nonnegative real power of a sum is bounded by the sum of the powers. -/
theorem counterexample_rpow_add_le (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) : (a + b) ^ t ≤ (2 : ℝ) ^ t * (a ^ t + b ^ t) := by
  have hm : 0 ≤ max a b := ha.trans (le_max_left _ _)
  calc
    (a + b) ^ t ≤ (2 * max a b) ^ t :=
      Real.rpow_le_rpow (add_nonneg ha hb) (by
        linarith [le_max_left a b, le_max_right a b]) ht
    _ = (2 : ℝ) ^ t * max (a ^ t) (b ^ t) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm, Real.rpow_max ha hb ht]
    _ ≤ (2 : ℝ) ^ t * (a ^ t + b ^ t) :=
      mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right (Real.rpow_nonneg hb t))
          (le_add_of_nonneg_left (Real.rpow_nonneg ha t))) (by positivity)

/-- Clipping at zero cannot increase the displacement from a nonnegative number. -/
theorem counterexample_clip_sub_le (a b : ℝ) (ha : 0 ≤ a) :
    |max 0 (a + b) - a| ≤ |b| := by
  by_cases h : 0 ≤ a + b
  · rw [max_eq_right h, add_sub_cancel_left]
  · rw [max_eq_left (le_of_not_ge h), zero_sub, abs_neg, abs_of_nonneg ha]
    linarith [neg_le_abs b]

/-- The mean value estimate for a real power on a nonnegative interval. -/
theorem counterexample_rpow_sub_le (r a b : ℝ) (hr : 1 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ r - b ^ r| ≤ r * (max a b) ^ (r - 1) * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => t ^ r) (f' := fun t : ℝ => r * t ^ (r - 1))
    (C := r * (max a b) ^ (r - 1))
    (s := Set.Icc 0 (max a b))
    (fun t _ => (Real.hasDerivAt_rpow_const (Or.inr hr)).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (by linarith : 0 ≤ r) (Real.rpow_nonneg ht.1 _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) (by linarith))
    (convex_Icc _ _) (x := b) (y := a)
    ⟨hb, le_max_right _ _⟩ ⟨ha, le_max_left _ _⟩
  simpa only [Real.norm_eq_abs] using h

/-- A clipped power increment has a mixed linear and pure-power majorant. -/
theorem counterexample_scalar_increment (p a b : ℝ) (hp : 1 < p) (ha : 0 ≤ a) :
    |(max 0 (a + b)) ^ p - a ^ p| ≤
      (p * (2 : ℝ) ^ (p - 1)) * (a ^ (p - 1) * |b| + |b| ^ p) := by
  have hm : max (max 0 (a + b)) a ≤ a + |b| := by
    refine max_le (max_le (by positivity) ?_) (le_add_of_nonneg_right (abs_nonneg _))
    linarith [le_abs_self b]
  have hmax : 0 ≤ max (max 0 (a + b)) a := ha.trans (le_max_right _ _)
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  calc
    _ ≤ p * (max (max 0 (a + b)) a) ^ (p - 1) *
        |max 0 (a + b) - a| :=
      counterexample_rpow_sub_le p _ _ hp.le (le_max_left _ _) ha
    _ ≤ p * (a + |b|) ^ (p - 1) * |b| :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hmax hm hp1) hp0)
        (counterexample_clip_sub_le a b ha) (abs_nonneg _)
        (by positivity)
    _ ≤ p * ((2 : ℝ) ^ (p - 1) * (a ^ (p - 1) + |b| ^ (p - 1))) * |b| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (counterexample_rpow_add_le a |b| (p - 1) ha (abs_nonneg _) hp1) hp0)
        (abs_nonneg _)
    _ = _ := by
      have hpow : |b| ^ (p - 1) * |b| = |b| ^ p := by
        calc
          |b| ^ (p - 1) * |b| = |b| ^ (p - 1) * |b| ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = _ := by
            rw [← Real.rpow_add_of_nonneg (abs_nonneg b) hp1 zero_le_one, sub_add_cancel]
      calc
        _ = p * (2 : ℝ) ^ (p - 1) *
            (a ^ (p - 1) * |b| + |b| ^ (p - 1) * |b|) := by ring
        _ = _ := by rw [hpow]

/-- The normalized potential estimate is applied to this mixed allocated source. -/
def counterexampleMixedSource (p : ℝ) (P : ProfileData) (ε m : ℝ)
    (i : ℤ) (y : E3) : ℝ :=
  trainPartition p P ε i y * trainSum p P ε y ^ (p - m) *
    trainEnvelope p P ε y ^ m

/-- Every mixed allocated source is continuous, integrable, and nonnegative. -/
theorem counterexample_mixed_source_properties (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (m : ℝ) (hm : 0 ≤ m ∧ m ≤ p) (i : ℤ) :
    Continuous (counterexampleMixedSource p P ε m i) ∧
      Integrable (counterexampleMixedSource p P ε m i) ∧
      ∀ y, 0 ≤ counterexampleMixedSource p P ε m i y := by
  have hs := train_sums_continuous p P hT ε hε 0
  have ht := train_partition_properties p P hT ε hε
  have hc : Continuous (counterexampleMixedSource p P ε m i) :=
    ((ht.1 i).mul (hs.1.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hm.2)))).mul
      (hs.2.1.rpow_const (fun _ => Or.inr hm.1))
  have hn (y : E3) : 0 ≤ counterexampleMixedSource p P ε m i y := by
    have h := counterexample_sums_nonneg p P hT ε hε.1 y
    exact mul_nonneg (mul_nonneg (ht.2.1 i y).le (Real.rpow_nonneg h.1 _))
      (Real.rpow_nonneg h.2 _)
  refine ⟨hc, ?_, hn⟩
  apply (train_mixed_integrability p P hT ε hε m hm).2.mono'
    hc.aestronglyMeasurable
  filter_upwards [] with y
  rw [Real.norm_eq_abs, abs_of_nonneg (hn y)]
  have h := counterexample_sums_nonneg p P hT ε hε.1 y
  unfold counterexampleMixedSource
  calc
    _ = trainPartition p P ε i y *
        (trainSum p P ε y ^ (p - m) * trainEnvelope p P ε y ^ m) := by ring
    _ ≤ 1 * (trainSum p P ε y ^ (p - m) * trainEnvelope p P ε y ^ m) :=
      mul_le_mul_of_nonneg_right (counterexample_partition_le_one p P hT ε hε i y)
        (mul_nonneg (Real.rpow_nonneg h.1 _) (Real.rpow_nonneg h.2 _))
    _ = _ := one_mul _

/-- Domination by the two endpoint mixed sources gives integrability of an allocation. -/
theorem counterexample_allocated_source (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (i : ℤ) (A B : ℝ) (f : E3 → ℝ) (hf : Continuous f)
    (hb : ∀ y, |f y| ≤ A * (trainSum p P ε y ^ (p - 1) * trainEnvelope p P ε y) +
      B * trainEnvelope p P ε y ^ p) :
    Continuous (fun y => trainPartition p P ε i y * f y) ∧
      Integrable (fun y => trainPartition p P ε i y * f y) ∧
      ∀ y, |trainPartition p P ε i y * f y| ≤
        A * counterexampleMixedSource p P ε 1 i y +
          B * counterexampleMixedSource p P ε p i y := by
  have hp : 1 ≤ p := by linarith [hT.1.1]
  have h1 := counterexample_mixed_source_properties p P hT ε hε 1
    ⟨zero_le_one, hp⟩ i
  have h2 := counterexample_mixed_source_properties p P hT ε hε p
    ⟨by linarith, le_rfl⟩ i
  have ht := train_partition_properties p P hT ε hε
  have hc := (ht.1 i).mul hf
  have hd (y : E3) : |trainPartition p P ε i y * f y| ≤
      A * counterexampleMixedSource p P ε 1 i y +
        B * counterexampleMixedSource p P ε p i y := by
    rw [abs_mul, abs_of_pos (ht.2.1 i y)]
    calc
      _ ≤ trainPartition p P ε i y *
          (A * (trainSum p P ε y ^ (p - 1) * trainEnvelope p P ε y) +
            B * trainEnvelope p P ε y ^ p) :=
        mul_le_mul_of_nonneg_left (hb y) (ht.2.1 i y).le
      _ = _ := by
        simp only [counterexampleMixedSource, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
        ring
  refine ⟨hc, ?_, hd⟩
  apply ((h1.2.1.const_mul A).add (h2.2.1.const_mul B)).mono'
    hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => by
    rw [Real.norm_eq_abs]
    exact hd y)

/-- A mixed source majorant controls the normalized Newton potential. -/
theorem counterexample_allocated_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (C : ℝ)
    (hC : ∀ m : ℝ, 1 ≤ m → m ≤ p → ∀ (i : ℤ) (x : E3),
      shiftedNewton (counterexampleMixedSource p P ε m i) x /
        (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤ C)
    (i : ℤ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f : E3 → ℝ) (hf : Continuous f)
    (hb : ∀ y, |f y| ≤ A * (trainSum p P ε y ^ (p - 1) * trainEnvelope p P ε y) +
      B * trainEnvelope p P ε y ^ p) (x : E3) :
    |shiftedNewton (fun y => trainPartition p P ε i y * f y) x| /
      (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤ C * (A + B) := by
  have hp : 1 ≤ p := by linarith [hT.1.1]
  have h := counterexample_allocated_source p P hT ε hε i A B f hf hb
  let g := counterexampleMixedSource p P ε 1 i
  let k := counterexampleMixedSource p P ε p i
  have hg := counterexample_mixed_source_properties p P hT ε hε 1
    ⟨zero_le_one, hp⟩ i
  have hk := counterexample_mixed_source_properties p P hT ε hε p
    ⟨by linarith, le_rfl⟩ i
  have hg' : Integrable (fun y => kernel (x + shift - y) * g y) :=
    (newton_integrable hg.1 hg.2.1 (x + shift)).1
  have hk' : Integrable (fun y => kernel (x + shift - y) * k y) :=
    (newton_integrable hk.1 hk.2.1 (x + shift)).1
  have habs : |shiftedNewton (fun y => trainPartition p P ε i y * f y) x| ≤
      A * shiftedNewton g x + B * shiftedNewton k x := by
    unfold shiftedNewton newton
    calc
      _ ≤ ∫ y, A * (kernel (x + shift - y) * g y) +
          B * (kernel (x + shift - y) * k y) := by
        rw [← Real.norm_eq_abs]
        apply norm_integral_le_of_norm_le ((hg'.const_mul A).add (hk'.const_mul B))
        filter_upwards [] with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _)]
        calc
          _ ≤ kernel (x + shift - y) * (A * g y + B * k y) :=
            mul_le_mul_of_nonneg_left (h.2.2 y) (kernel_nonneg _)
          _ = _ := by
            simp only [Pi.add_apply]
            ring
      _ = _ := by
        rw [integral_add (hg'.const_mul A) (hk'.const_mul B),
          integral_const_mul, integral_const_mul]
  let d := trainWeight p P (i - 1) * trainCore p P ε (i - 1) x
  have hd : 0 < d := mul_pos
    (train_coefficients_positive p P hT ε hε.1 (i - 1)).2.1
    (trainEstimates_core_pos p P hT ε hε.1 (i - 1) x)
  change _ / d ≤ _
  calc
    _ ≤ (A * shiftedNewton g x + B * shiftedNewton k x) / d :=
      (div_le_div_iff_of_pos_right hd).mpr habs
    _ = A * (shiftedNewton g x / d) + B * (shiftedNewton k x / d) := by ring
    _ ≤ A * C + B * C := add_le_add
      (mul_le_mul_of_nonneg_left (hC 1 le_rfl hp i x) hA)
      (mul_le_mul_of_nonneg_left (hC p hp le_rfl i x) hB)
    _ = C * (A + B) := by ring

/-- A continuous integrable source has a continuous normalized potential on each slice. -/
theorem counterexample_normalized_potential_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε)
    (f : ℤ → E3 → ℝ) (hc : ∀ j, Continuous (f j)) (hi : ∀ j, Integrable (f j))
    (c : ℝ) :
    Continuous (fun a : ℤ × E3 =>
      c * shiftedNewton (f a.1) (trainDenormalize P ε a.1 a.2) /
        (trainWeight p P a.1 * trainCore p P ε a.1
          (trainDenormalize P ε a.1 a.2))) := by
  apply continuous_prod_of_discrete_left.mpr
  intro j
  change Continuous (fun z : E3 =>
    c * shiftedNewton (f j) (trainDenormalize P ε j z) /
      (trainWeight p P j * trainCore p P ε j (trainDenormalize P ε j z)))
  have hn : Continuous (trainDenormalize P ε j) := by
    unfold trainDenormalize
    fun_prop
  have hcore : Continuous (trainCore p P ε j) := by
    unfold trainCore
    exact continuous_const.mul (hT.2.2.contDiff.continuous.comp (by
      unfold trainNormalize
      fun_prop))
  have hpot : Continuous (shiftedNewton (f j)) :=
    (newton_contDiff_one (hc j) (hi j)).continuous.comp (by fun_prop)
  have hnum : Continuous (fun z : E3 => c * shiftedNewton (f j)
      (trainDenormalize P ε j z)) :=
    (continuous_const : Continuous (fun _ : E3 => c)).mul (hpot.comp hn)
  have hden : Continuous (fun z : E3 => trainWeight p P j *
      trainCore p P ε j (trainDenormalize P ε j z)) :=
    (continuous_const : Continuous (fun _ : E3 => trainWeight p P j)).mul (hcore.comp hn)
  exact hnum.div hden (fun z => (mul_pos
    (train_coefficients_positive p P hT ε hε j).2.1
    (trainEstimates_core_pos p P hT ε hε j (trainDenormalize P ε j z))).ne')

/-- The unallocated increment is continuous and has an endpoint mixed majorant. -/
theorem counterexample_increment_source (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (q : ErrorSpace) :
    Continuous (fun y => (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ p -
      trainSum p P ε y ^ p) ∧
    ∀ y, |(max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ p -
      trainSum p P ε y ^ p| ≤
      (p * (2 : ℝ) ^ (p - 1) * ‖q‖) *
        (trainSum p P ε y ^ (p - 1) * trainEnvelope p P ε y) +
      (p * (2 : ℝ) ^ (p - 1) * ‖q‖ ^ p) * trainEnvelope p P ε y ^ p := by
  have hp : 1 < p := by linarith [hT.1.1]
  have hs := train_sums_continuous p P hT ε hε q
  refine ⟨(((continuous_const.max (hs.1.add hs.2.2)).rpow_const
    (fun _ => Or.inr (by linarith : 0 ≤ p))).sub
    (hs.1.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p)))), ?_⟩
  intro y
  have h := counterexample_sums_nonneg p P hT ε hε.1 y
  have he := error_sum_bound p P hT ε hε q y
  calc
    _ ≤ p * (2 : ℝ) ^ (p - 1) *
        (trainSum p P ε y ^ (p - 1) * |errorSum p P ε q y| +
          |errorSum p P ε q y| ^ p) :=
      counterexample_scalar_increment p _ _ hp h.1
    _ ≤ p * (2 : ℝ) ^ (p - 1) *
        (trainSum p P ε y ^ (p - 1) * (‖q‖ * trainEnvelope p P ε y) +
          (‖q‖ * trainEnvelope p P ε y) ^ p) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg h.1 _))
        (Real.rpow_le_rpow (abs_nonneg _) he (by linarith))) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (norm_nonneg _) h.2]
      ring

/-- The unallocated derivative source is continuous and has an endpoint mixed majorant. -/
theorem counterexample_derivative_source (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q v : ErrorSpace) :
    Continuous (fun y => (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
      errorSum p P ε v y) ∧
    ∀ y, |(max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
      errorSum p P ε v y| ≤
      ((2 : ℝ) ^ (p - 1) * ‖v‖) *
        (trainSum p P ε y ^ (p - 1) * trainEnvelope p P ε y) +
      ((2 : ℝ) ^ (p - 1) * ‖q‖ ^ (p - 1) * ‖v‖) * trainEnvelope p P ε y ^ p := by
  have hp : 0 ≤ p - 1 := by linarith [hT.1.1]
  have hs := train_sums_continuous p P hT ε hε q
  have hv := (train_sums_continuous p P hT ε hε v).2.2
  refine ⟨((continuous_const.max (hs.1.add hs.2.2)).rpow_const
    (fun _ => Or.inr hp)).mul hv, ?_⟩
  intro y
  have h := counterexample_sums_nonneg p P hT ε hε.1 y
  have hq := error_sum_bound p P hT ε hε q y
  have hv' := error_sum_bound p P hT ε hε v y
  have hm : max 0 (trainSum p P ε y + errorSum p P ε q y) ≤
      trainSum p P ε y + ‖q‖ * trainEnvelope p P ε y := by
    refine max_le (add_nonneg h.1 (mul_nonneg (norm_nonneg _) h.2)) ?_
    linarith [le_abs_self (errorSum p P ε q y)]
  have hpower : trainEnvelope p P ε y ^ (p - 1) * trainEnvelope p P ε y =
      trainEnvelope p P ε y ^ p := by
    calc
      _ = trainEnvelope p P ε y ^ (p - 1) *
          trainEnvelope p P ε y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add_of_nonneg h.2 hp zero_le_one, sub_add_cancel]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_max_left _ _) _)]
  calc
    _ ≤ (trainSum p P ε y + ‖q‖ * trainEnvelope p P ε y) ^ (p - 1) *
        (‖v‖ * trainEnvelope p P ε y) :=
      mul_le_mul (Real.rpow_le_rpow (le_max_left _ _) hm hp) hv'
        (abs_nonneg _) (Real.rpow_nonneg (add_nonneg h.1 (mul_nonneg (norm_nonneg q) h.2)) _)
    _ ≤ ((2 : ℝ) ^ (p - 1) *
        (trainSum p P ε y ^ (p - 1) + (‖q‖ * trainEnvelope p P ε y) ^ (p - 1))) *
          (‖v‖ * trainEnvelope p P ε y) :=
      mul_le_mul_of_nonneg_right
        (counterexample_rpow_add_le _ _ _ h.1 (mul_nonneg (norm_nonneg _) h.2) hp)
        (mul_nonneg (norm_nonneg _) h.2)
    _ = _ := by
      rw [Real.mul_rpow (norm_nonneg _) h.2]
      calc
        _ = ((2 : ℝ) ^ (p - 1) * ‖v‖) *
            (trainSum p P ε y ^ (p - 1) * trainEnvelope p P ε y) +
            ((2 : ℝ) ^ (p - 1) * ‖q‖ ^ (p - 1) * ‖v‖) *
              (trainEnvelope p P ε y ^ (p - 1) * trainEnvelope p P ε y) := by ring
        _ = _ := by rw [hpower]

/-- The allocated derivative source, with the multiplication parenthesized as in the operator. -/
theorem counterexample_derivative_density (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q v : ErrorSpace) (i : ℤ) :
    Continuous (fun y => trainPartition p P ε i y *
      (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
      errorSum p P ε v y) ∧
    Integrable (fun y => trainPartition p P ε i y *
      (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
      errorSum p P ε v y) := by
  have h := counterexample_derivative_source p P hT ε hε q v
  have h' := counterexample_allocated_source p P hT ε hε i _ _ _ h.1 h.2
  simpa only [← mul_assoc] using And.intro h'.1 h'.2.1

/-- The correction sum is additive, since its physical series converge absolutely. -/
theorem counterexample_error_sum_add (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (v w : ErrorSpace) (x : E3) :
    errorSum p P ε (v + w) x = errorSum p P ε v x + errorSum p P ε w x := by
  have hv : Summable (fun j : ℤ => errorComponent p P ε v j x) :=
    (train_pointwise_summability p P hT ε hε v x).2.2.of_norm_bounded
      (fun j => by rw [Real.norm_eq_abs])
  have hw : Summable (fun j : ℤ => errorComponent p P ε w j x) :=
    (train_pointwise_summability p P hT ε hε w x).2.2.of_norm_bounded
      (fun j => by rw [Real.norm_eq_abs])
  unfold errorSum
  have he (j : ℤ) : errorComponent p P ε (v + w) j x =
      errorComponent p P ε v j x + errorComponent p P ε w j x := by
    unfold errorComponent
    change _ * (v (j, trainNormalize P ε j x) + w (j, trainNormalize P ε j x)) = _
    ring
  simp_rw [he]
  exact hv.tsum_add hw

/-- The correction sum commutes with scalar multiplication. -/
theorem counterexample_error_sum_smul (p : ℝ) (P : ProfileData)
    (ε c : ℝ) (v : ErrorSpace) (x : E3) :
    errorSum p P ε (c • v) x = c * errorSum p P ε v x := by
  unfold errorSum
  have he (j : ℤ) : errorComponent p P ε (c • v) j x =
      c * errorComponent p P ε v j x := by
    unfold errorComponent
    change _ * (c * v (j, trainNormalize P ε j x)) = _
    ring
  simp_rw [he]
  rw [tsum_mul_left]

/-- The physical nonlinear increment in one allocated output component. -/
def nonlinearIncrementComponent (p : ℝ) (P : ProfileData) (ε : ℝ)
    (q : ErrorSpace) (j : ℤ) (x : E3) : ℝ :=
  shiftedNewton (fun y =>
    trainPartition p P ε (j + 1) y *
      ((max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ p -
        trainSum p P ε y ^ p)) x

/-- The normalized values of the nonlinear increment. -/
def nonlinearIncrementValue (p : ℝ) (P : ProfileData) (ε : ℝ)
    (q : ErrorSpace) (a : ℤ × E3) : ℝ :=
  nonlinearIncrementComponent p P ε q a.1 (trainDenormalize P ε a.1 a.2) /
    (trainWeight p P a.1 *
      trainCore p P ε a.1 (trainDenormalize P ε a.1 a.2))

/-- The nonlinear increment has continuous normalized values. -/
theorem nonlinear_increment_value_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) :
    Continuous (nonlinearIncrementValue p P ε q) := by
  have h := counterexample_increment_source p P hT ε hε q
  let f : ℤ → E3 → ℝ := fun j y => trainPartition p P ε (j + 1) y *
    ((max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ p - trainSum p P ε y ^ p)
  have hf (j : ℤ) := counterexample_allocated_source p P hT ε hε (j + 1) _ _ _ h.1 h.2
  have hc := counterexample_normalized_potential_continuous p P hT ε hε.1 f
    (fun j => (hf j).1) (fun j => (hf j).2.1) 1
  simp only [one_mul] at hc
  change Continuous (nonlinearIncrementValue p P ε q) at hc
  exact hc

/-- The mixed potential bound gives a uniform estimate for the normalized increment. -/
theorem counterexample_increment_value_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (_hε : 0 < ε ∧ ε ≤ 1) (q : ErrorSpace)
      (a : ℤ × E3), |nonlinearIncrementValue p P ε q a| ≤
        C * (‖q‖ + ‖q‖ ^ p) := by
  obtain ⟨C, hC, hmix⟩ := train_mixed_potential_bound p P hT
  have hp : 0 < p := by linarith [hT.1.1]
  refine ⟨C * (p * (2 : ℝ) ^ (p - 1)), by positivity, ?_⟩
  intro ε hε q a
  have h := counterexample_increment_source p P hT ε hε q
  have hb := counterexample_allocated_bound p P hT ε hε C (hmix ε hε.1 hε.2)
    (a.1 + 1) _ _ (by positivity) (by positivity) _ h.1 h.2
    (trainDenormalize P ε a.1 a.2)
  rw [add_sub_cancel_right] at hb
  unfold nonlinearIncrementValue nonlinearIncrementComponent
  rw [abs_div, abs_of_pos (mul_pos
    (train_coefficients_positive p P hT ε hε.1 a.1).2.1
    (trainEstimates_core_pos p P hT ε hε.1 a.1 (trainDenormalize P ε a.1 a.2)))]
  exact hb.trans_eq (by ring)

/-- The nonlinear increment has bounded normalized values. -/
theorem nonlinear_increment_value_bounded (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) :
    ∃ C : ℝ, ∀ x y : ℤ × E3,
      dist (nonlinearIncrementValue p P ε q x)
        (nonlinearIncrementValue p P ε q y) ≤ C := by
  obtain ⟨C, hC, h⟩ := counterexample_increment_value_bound p P hT
  let D := C * (‖q‖ + ‖q‖ ^ p)
  refine ⟨D + D, fun x y => ?_⟩
  rw [Real.dist_eq]
  calc
    _ ≤ |nonlinearIncrementValue p P ε q x| + |nonlinearIncrementValue p P ε q y| :=
      abs_sub _ _
    _ ≤ D + D := add_le_add (h ε hε q x) (h ε hε q y)

/-- The nonlinear increment as an element of the correction Banach space. -/
def nonlinearIncrement (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (q : ErrorSpace) : ErrorSpace where
  toFun := nonlinearIncrementValue p P ε q
  continuous_toFun := nonlinear_increment_value_continuous p P hT ε hε q
  map_bounded' := nonlinear_increment_value_bounded p P hT ε hε q

/-- The allocated nonlinear correction map, defined as residual plus increment. -/
def trainNonlinearMap (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (q : ErrorSpace) : ErrorSpace :=
  trainResidual p P hT ε hε + nonlinearIncrement p P hT ε hε q

/-- The increment has a global uniform bound in the correction norm. -/
theorem nonlinear_increment_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (q : ErrorSpace),
      ‖nonlinearIncrement p P hT ε hε q‖ ≤ C * (‖q‖ + ‖q‖ ^ p) := by
  obtain ⟨C, hC, h⟩ := counterexample_increment_value_bound p P hT
  refine ⟨C, hC, fun ε hε q => ?_⟩
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro a
  change ‖nonlinearIncrementValue p P ε q a‖ ≤ _
  rw [Real.norm_eq_abs]
  exact h ε hε q a

/-- The core at a positive physical scale is strictly positive. -/
theorem counterexample_core_pos (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε) (j : ℤ) (x : E3) :
    0 < trainCore p P ε j x := by
  unfold trainCore
  exact mul_pos
    (Real.rpow_pos_of_pos (train_coefficients_positive p P hT ε hε j).2.2 _)
    (hT.2.2.positive _)

/-- The uncorrected train is nonnegative by absolute convergence and packet positivity. -/
theorem counterexample_train_sum_nonneg (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (x : E3) :
    0 ≤ trainSum p P ε x := by
  have hp (j : ℤ) : 0 ≤ trainPacket p P ε j x := by
    unfold trainPacket
    exact mul_nonneg (train_coefficients_positive p P hT ε hε.1 j).1.le
      (counterexample_core_pos p P hT ε hε.1 j x).le
  unfold trainSum
  exact tsum_nonneg hp

/-- The zero normalized correction has zero physical sum. -/
theorem counterexample_error_sum_zero (p : ℝ) (P : ProfileData) (ε : ℝ) (x : E3) :
    errorSum p P ε 0 x = 0 := by
  simp [errorSum, errorComponent]

/-- The nonlinear increment vanishes at the zero correction. -/
theorem nonlinear_increment_zero (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    nonlinearIncrement p P hT ε hε 0 = 0 := by
  apply BoundedContinuousFunction.ext
  intro a
  change nonlinearIncrementValue p P ε 0 a = 0
  have hmax (y : E3) : max 0 (trainSum p P ε y) = trainSum p P ε y :=
    max_eq_right (counterexample_train_sum_nonneg p P hT ε hε y)
  unfold nonlinearIncrementValue nonlinearIncrementComponent shiftedNewton newton
  simp only [counterexample_error_sum_zero, add_zero, hmax,
    sub_self, mul_zero, integral_zero, zero_div]

/-- The decoded nonlinear map satisfies its physical allocated potential identity. -/
theorem train_nonlinear_physical_identity (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (i : ℤ) (x : E3) :
    errorComponent p P ε (trainNonlinearMap p P hT ε hε q) (i - 1) x =
      shiftedNewton (fun y =>
        trainPartition p P ε i y *
          (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ p) x -
        trainPacket p P ε (i - 1) x := by
  let f : E3 → ℝ := fun y => trainPartition p P ε i y * trainSum p P ε y ^ p
  let g : E3 → ℝ := fun y => trainPartition p P ε i y *
    ((max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ p - trainSum p P ε y ^ p)
  let k : E3 → ℝ := fun y => trainPacket p P ε i y ^ p
  have hp : 0 ≤ p := by linarith [hT.1.1]
  have hs := train_sums_continuous p P hT ε hε q
  have hpart := train_partition_properties p P hT ε hε
  have hscont : Continuous (fun y => trainSum p P ε y ^ p) :=
    hs.1.rpow_const (fun _ => Or.inr hp)
  have hsint : Integrable (fun y => trainSum p P ε y ^ p) := by
    simpa only [sub_zero, Real.rpow_zero, mul_one] using
      (train_mixed_integrability p P hT ε hε 0 ⟨le_rfl, hp⟩).2
  have hfcont : Continuous f := (hpart.1 i).mul hscont
  have hfint : Integrable f := by
    apply hsint.mono' hfcont.aestronglyMeasurable
    filter_upwards [] with y
    have hn := Real.rpow_nonneg (counterexample_sums_nonneg p P hT ε hε.1 y).1 p
    change ‖trainPartition p P ε i y * trainSum p P ε y ^ p‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpart.2.1 i y).le hn)]
    exact (mul_le_mul_of_nonneg_right
      (counterexample_partition_le_one p P hT ε hε i y) hn).trans_eq (one_mul _)
  have hkcont : Continuous k :=
    (trainEstimates_packet_continuous p P hT ε i).rpow_const (fun _ => Or.inr hp)
  have hkint : Integrable k := by
    apply hsint.mono' hkcont.aestronglyMeasurable
    filter_upwards [] with y
    have hpos := trainEstimates_packet_pos p P hT ε hε.1
    have hsum : Summable (fun j : ℤ => trainPacket p P ε j y) :=
      (train_pointwise_summability p P hT ε hε q y).1.of_norm_bounded
        (fun j => by rw [Real.norm_eq_abs])
    have hle : trainPacket p P ε i y ≤ trainSum p P ε y :=
      hsum.le_tsum i (fun j _ => (hpos j y).le)
    change ‖trainPacket p P ε i y ^ p‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hpos i y).le p)]
    exact Real.rpow_le_rpow (hpos i y).le hle hp
  have hg := counterexample_increment_source p P hT ε hε q
  have hg' := counterexample_allocated_source p P hT ε hε i _ _ _ hg.1 hg.2
  have hgcont : Continuous g := hg'.1
  have hgint : Integrable g := hg'.2.1
  have hf := (newton_integrable hfcont hfint (x + shift)).1
  have hk := (newton_integrable hkcont hkint (x + shift)).1
  have hgi := (newton_integrable hgcont hgint (x + shift)).1
  have hr : residualComponent p P ε (i - 1) x =
      shiftedNewton f x - shiftedNewton k x := by
    unfold residualComponent
    rw [sub_add_cancel]
    unfold shiftedNewton newton
    rw [← integral_sub hf hk]
    congr 1
    funext y
    dsimp [f, k, trainPartition]
    ring
  have hi : nonlinearIncrementComponent p P ε q (i - 1) x = shiftedNewton g x := by
    simp only [nonlinearIncrementComponent, sub_add_cancel, g]
  have hsum : shiftedNewton (fun y => trainPartition p P ε i y *
        (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ p) x =
      shiftedNewton f x + shiftedNewton g x := by
    unfold shiftedNewton newton
    rw [← integral_add hf hgi]
    congr 1
    funext y
    dsimp [f, g]
    ring
  have hpacket : shiftedNewton k x = trainPacket p P ε (i - 1) x :=
    train_packet_potential p P hT ε hε.1 i x
  let j := i - 1
  let z := trainNormalize P ε j x
  let d := trainWeight p P j * trainCore p P ε j x
  have hd : 0 < d := mul_pos
    (train_coefficients_positive p P hT ε hε.1 j).2.1
    (trainEstimates_core_pos p P hT ε hε.1 j x)
  have hscale := (train_coefficients_positive p P hT ε hε.1 j).2.2
  have hz : trainDenormalize P ε j z = x := by
    dsimp [z, trainDenormalize, trainNormalize]
    rw [smul_smul, mul_inv_cancel₀ hscale.ne', one_smul]
    abel
  change d * (residualValue p P ε (j, z) + nonlinearIncrementValue p P ε q (j, z)) = _
  simp only [residualValue, nonlinearIncrementValue, hz]
  change d * (residualComponent p P ε j x / d +
    nonlinearIncrementComponent p P ε q j x / d) = _
  calc
    _ = residualComponent p P ε j x + nonlinearIncrementComponent p P ε q j x := by
      field_simp [hd.ne']
    _ = _ := by
      dsimp only [j]
      rw [hr, hi, hsum, hpacket]
      ring

/-- The undamped affine base sequence is outside the weighted correction space. -/
theorem train_base_relative_unbounded (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    Filter.Tendsto
      (fun j : ℕ => trainAmplitude p (j : ℤ) / trainWeight p P (j : ℤ))
      Filter.atTop Filter.atTop := by
  have hp : 1 < p := by linarith [hT.1.1]
  have hη := (train_eta_bounds p P hT).2
  have hη0 : 0 < trainEta p P := Real.rpow_pos_of_pos hT.2.2.ratio_pos _
  have hpow : Filter.Tendsto (fun j : ℕ => (trainEta p P)⁻¹ ^ j)
      Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hη0).mpr hη)
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [Filter.tendsto_atTop.1 hpow (b / Real.exp (-1))] with j hj
  have hj0 : 0 ≤ (j : ℤ) := by positivity
  have ha : Real.exp (-1) ≤ trainAmplitude p (j : ℤ) := by
    unfold trainAmplitude
    rw [zpow_neg, zpow_natCast, Real.exp_le_exp]
    have hpj : 1 ≤ p ^ j := one_le_pow₀ hp.le
    have hinv : (p ^ j)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hpj
    linarith
  have hw : trainWeight p P (j : ℤ) = trainEta p P ^ j := by
    simp only [trainWeight, if_pos hj0, zpow_natCast]
  rw [hw, div_eq_mul_inv, ← inv_pow]
  exact ((div_le_iff₀ (Real.exp_pos (-1))).mp hj).trans
    (by rw [mul_comm]; gcongr)

/-- The physical derivative at an arbitrary correction, applied to a direction. -/
def nonlinearDerivativeComponent (p : ℝ) (P : ProfileData) (ε : ℝ)
    (q v : ErrorSpace) (j : ℤ) (x : E3) : ℝ :=
  p * shiftedNewton (fun y =>
    trainPartition p P ε (j + 1) y *
      (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
        errorSum p P ε v y) x

/-- The normalized values of the derivative at an arbitrary correction. -/
def nonlinearDerivativeValue (p : ℝ) (P : ProfileData) (ε : ℝ)
    (q v : ErrorSpace) (a : ℤ × E3) : ℝ :=
  nonlinearDerivativeComponent p P ε q v a.1 (trainDenormalize P ε a.1 a.2) /
    (trainWeight p P a.1 *
      trainCore p P ε a.1 (trainDenormalize P ε a.1 a.2))

/-- The derivative expression has continuous normalized values. -/
theorem nonlinear_derivative_value_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q v : ErrorSpace) :
    Continuous (nonlinearDerivativeValue p P ε q v) := by
  let f : ℤ → E3 → ℝ := fun j y => trainPartition p P ε (j + 1) y *
    (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
    errorSum p P ε v y
  have hc := counterexample_normalized_potential_continuous p P hT ε hε.1 f
    (fun j => (counterexample_derivative_density p P hT ε hε q v (j + 1)).1)
    (fun j => (counterexample_derivative_density p P hT ε hε q v (j + 1)).2) p
  exact hc

/-- The derivative is uniformly bounded in its direction at each fixed correction. -/
theorem counterexample_derivative_value_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (q : ErrorSpace) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ErrorSpace) (a : ℤ × E3),
      |nonlinearDerivativeValue p P ε q v a| ≤ C * ‖v‖ := by
  obtain ⟨C, hC, hmix⟩ := train_mixed_potential_bound p P hT
  have hp : 0 < p := by linarith [hT.1.1]
  let D := p * C * (2 : ℝ) ^ (p - 1) * (1 + ‖q‖ ^ (p - 1))
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro v a
  have h := counterexample_derivative_source p P hT ε hε q v
  have hb := counterexample_allocated_bound p P hT ε hε C (hmix ε hε.1 hε.2)
    (a.1 + 1) _ _ (by positivity) (by positivity) _ h.1 h.2
    (trainDenormalize P ε a.1 a.2)
  rw [add_sub_cancel_right] at hb
  have hd := mul_pos
    (train_coefficients_positive p P hT ε hε.1 a.1).2.1
    (trainEstimates_core_pos p P hT ε hε.1 a.1 (trainDenormalize P ε a.1 a.2))
  unfold nonlinearDerivativeValue nonlinearDerivativeComponent
  rw [abs_div, abs_of_pos hd, abs_mul, abs_of_pos hp]
  simp only [mul_assoc] at hb ⊢
  calc
    _ = p * (|shiftedNewton (fun y =>
        trainPartition p P ε (a.1 + 1) y *
          ((max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
            errorSum p P ε v y)) (trainDenormalize P ε a.1 a.2)| /
      (trainWeight p P a.1 * trainCore p P ε a.1 (trainDenormalize P ε a.1 a.2))) := by
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb hp.le).trans_eq (by dsimp [D]; ring)

/-- The derivative expression has bounded normalized values. -/
theorem nonlinear_derivative_value_bounded (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q v : ErrorSpace) :
    ∃ C : ℝ, ∀ x y : ℤ × E3,
      dist (nonlinearDerivativeValue p P ε q v x)
        (nonlinearDerivativeValue p P ε q v y) ≤ C := by
  obtain ⟨C, hC, h⟩ := counterexample_derivative_value_bound p P hT ε hε q
  refine ⟨C * ‖v‖ + C * ‖v‖, fun x y => ?_⟩
  rw [Real.dist_eq]
  calc
    _ ≤ |nonlinearDerivativeValue p P ε q v x| +
        |nonlinearDerivativeValue p P ε q v y| := abs_sub _ _
    _ ≤ _ := add_le_add (h v x) (h v y)

/-- The derivative expression applied to one correction direction. -/
def nonlinearDerivativeAction (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q v : ErrorSpace) : ErrorSpace where
  toFun := nonlinearDerivativeValue p P ε q v
  continuous_toFun := nonlinear_derivative_value_continuous p P hT ε hε q v
  map_bounded' := nonlinear_derivative_value_bounded p P hT ε hε q v

/-- The derivative expression is additive in its direction. -/
theorem nonlinear_derivative_action_add (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q v w : ErrorSpace) :
    nonlinearDerivativeAction p P hT ε hε q (v + w) =
      nonlinearDerivativeAction p P hT ε hε q v +
        nonlinearDerivativeAction p P hT ε hε q w := by
  apply BoundedContinuousFunction.ext
  intro a
  let x := trainDenormalize P ε a.1 a.2
  let i := a.1 + 1
  let f : ErrorSpace → E3 → ℝ := fun r y => trainPartition p P ε i y *
    (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
      errorSum p P ε r y
  have hint (r : ErrorSpace) : Integrable (fun y => kernel (x + shift - y) * f r y) :=
    (newton_integrable (counterexample_derivative_density p P hT ε hε q r i).1
      (counterexample_derivative_density p P hT ε hε q r i).2 (x + shift)).1
  have he : shiftedNewton (f (v + w)) x = shiftedNewton (f v) x + shiftedNewton (f w) x := by
    unfold shiftedNewton newton
    rw [← integral_add (hint v) (hint w)]
    congr 1
    funext y
    dsimp [f]
    rw [counterexample_error_sum_add p P hT ε hε]
    ring
  change p * shiftedNewton (f (v + w)) x / _ =
    p * shiftedNewton (f v) x / _ + p * shiftedNewton (f w) x / _
  rw [he]
  ring

/-- The derivative expression is homogeneous in its direction. -/
theorem nonlinear_derivative_action_smul (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (c : ℝ) (v : ErrorSpace) :
    nonlinearDerivativeAction p P hT ε hε q (c • v) =
      c • nonlinearDerivativeAction p P hT ε hε q v := by
  apply BoundedContinuousFunction.ext
  intro a
  let x := trainDenormalize P ε a.1 a.2
  let i := a.1 + 1
  let f : ErrorSpace → E3 → ℝ := fun r y => trainPartition p P ε i y *
    (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
      errorSum p P ε r y
  have he : shiftedNewton (f (c • v)) x = c * shiftedNewton (f v) x := by
    unfold shiftedNewton newton
    rw [← integral_const_mul]
    congr 1
    funext y
    dsimp [f]
    rw [counterexample_error_sum_smul]
    ring
  change p * shiftedNewton (f (c • v)) x / _ = c * (p * shiftedNewton (f v) x / _)
  rw [he]
  ring

/-- The derivative expression is continuous in its direction. -/
theorem nonlinear_derivative_action_continuous (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) :
    Continuous (nonlinearDerivativeAction p P hT ε hε q) := by
  obtain ⟨C, hC, h⟩ := counterexample_derivative_value_bound p P hT ε hε q
  let L : ErrorSpace →ₗ[ℝ] ErrorSpace :=
    { toFun := nonlinearDerivativeAction p P hT ε hε q
      map_add' := nonlinear_derivative_action_add p P hT ε hε q
      map_smul' := nonlinear_derivative_action_smul p P hT ε hε q }
  have hb (v : ErrorSpace) : ‖L v‖ ≤ C * ‖v‖ := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro a
    change ‖nonlinearDerivativeValue p P ε q v a‖ ≤ _
    rw [Real.norm_eq_abs]
    exact h v a
  exact (L.mkContinuous C hb).continuous

/-- The allocated bounded linear derivative at an arbitrary correction. -/
def nonlinearDerivative (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) : ErrorSpace →L[ℝ] ErrorSpace where
  toLinearMap :=
    { toFun := nonlinearDerivativeAction p P hT ε hε q
      map_add' := nonlinear_derivative_action_add p P hT ε hε q
      map_smul' := nonlinear_derivative_action_smul p P hT ε hε q }
  cont := nonlinear_derivative_action_continuous p P hT ε hε q

/-- The derivative at zero agrees with the previously constructed linear operator. -/
theorem nonlinear_derivative_zero (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    nonlinearDerivative p P hT ε hε 0 = linearZeroOperator p P hT ε hε := by
  apply ContinuousLinearMap.ext
  intro v
  apply BoundedContinuousFunction.ext
  intro a
  change nonlinearDerivativeValue p P ε 0 v a = linearZeroValue p P ε v a
  have hmax (y : E3) : max 0 (trainSum p P ε y) = trainSum p P ε y :=
    max_eq_right (counterexample_train_sum_nonneg p P hT ε hε y)
  unfold nonlinearDerivativeValue nonlinearDerivativeComponent linearZeroValue linearZeroComponent
  simp only [counterexample_error_sum_zero, add_zero, hmax]

/-- The quadratic and pure-power mixed sources dominate an allocated density. -/
theorem counterexample_quadratic_allocated_source (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (i : ℤ) (A B : ℝ) (f : E3 → ℝ) (hf : Continuous f)
    (hb : ∀ y, |f y| ≤ A * (trainSum p P ε y ^ (p - 2) * trainEnvelope p P ε y ^ 2) +
      B * trainEnvelope p P ε y ^ p) :
    Continuous (fun y => trainPartition p P ε i y * f y) ∧
      Integrable (fun y => trainPartition p P ε i y * f y) ∧
      ∀ y, |trainPartition p P ε i y * f y| ≤
        A * counterexampleMixedSource p P ε 2 i y +
          B * counterexampleMixedSource p P ε p i y := by
  have hp : 1 ≤ p := by linarith [hT.1.1]
  have hp2 : 2 ≤ p := by linarith [hT.1.1]
  have h1 := counterexample_mixed_source_properties p P hT ε hε 2
    ⟨by norm_num, hp2⟩ i
  have h2 := counterexample_mixed_source_properties p P hT ε hε p
    ⟨by linarith, le_rfl⟩ i
  have ht := train_partition_properties p P hT ε hε
  have hc := (ht.1 i).mul hf
  have hd (y : E3) : |trainPartition p P ε i y * f y| ≤
      A * counterexampleMixedSource p P ε 2 i y +
        B * counterexampleMixedSource p P ε p i y := by
    rw [abs_mul, abs_of_pos (ht.2.1 i y)]
    calc
      _ ≤ trainPartition p P ε i y *
          (A * (trainSum p P ε y ^ (p - 2) * trainEnvelope p P ε y ^ 2) +
            B * trainEnvelope p P ε y ^ p) :=
        mul_le_mul_of_nonneg_left (hb y) (ht.2.1 i y).le
      _ = _ := by
        simp only [counterexampleMixedSource, Real.rpow_two, sub_self, Real.rpow_zero, mul_one]
        ring
  refine ⟨hc, ?_, hd⟩
  apply ((h1.2.1.const_mul A).add (h2.2.1.const_mul B)).mono'
    hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => by
    rw [Real.norm_eq_abs]
    exact hd y)

/-- Quadratic and pure-power majorants bound the normalized Newton potential. -/
theorem counterexample_quadratic_allocated_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (C : ℝ)
    (hC : ∀ m : ℝ, 1 ≤ m → m ≤ p → ∀ (i : ℤ) (x : E3),
      shiftedNewton (counterexampleMixedSource p P ε m i) x /
        (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤ C)
    (i : ℤ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f : E3 → ℝ) (hf : Continuous f)
    (hb : ∀ y, |f y| ≤ A * (trainSum p P ε y ^ (p - 2) * trainEnvelope p P ε y ^ 2) +
      B * trainEnvelope p P ε y ^ p) (x : E3) :
    |shiftedNewton (fun y => trainPartition p P ε i y * f y) x| /
      (trainWeight p P (i - 1) * trainCore p P ε (i - 1) x) ≤ C * (A + B) := by
  have hp : 1 ≤ p := by linarith [hT.1.1]
  have hp2 : 2 ≤ p := by linarith [hT.1.1]
  have h := counterexample_quadratic_allocated_source p P hT ε hε i A B f hf hb
  let g := counterexampleMixedSource p P ε 2 i
  let k := counterexampleMixedSource p P ε p i
  have hg := counterexample_mixed_source_properties p P hT ε hε 2
    ⟨by norm_num, hp2⟩ i
  have hk := counterexample_mixed_source_properties p P hT ε hε p
    ⟨by linarith, le_rfl⟩ i
  have hg' : Integrable (fun y => kernel (x + shift - y) * g y) :=
    (newton_integrable hg.1 hg.2.1 (x + shift)).1
  have hk' : Integrable (fun y => kernel (x + shift - y) * k y) :=
    (newton_integrable hk.1 hk.2.1 (x + shift)).1
  have habs : |shiftedNewton (fun y => trainPartition p P ε i y * f y) x| ≤
      A * shiftedNewton g x + B * shiftedNewton k x := by
    unfold shiftedNewton newton
    calc
      _ ≤ ∫ y, A * (kernel (x + shift - y) * g y) +
          B * (kernel (x + shift - y) * k y) := by
        rw [← Real.norm_eq_abs]
        apply norm_integral_le_of_norm_le ((hg'.const_mul A).add (hk'.const_mul B))
        filter_upwards [] with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _)]
        calc
          _ ≤ kernel (x + shift - y) * (A * g y + B * k y) :=
            mul_le_mul_of_nonneg_left (h.2.2 y) (kernel_nonneg _)
          _ = _ := by
            simp only [Pi.add_apply]
            ring
      _ = _ := by
        rw [integral_add (hg'.const_mul A) (hk'.const_mul B),
          integral_const_mul, integral_const_mul]
  let d := trainWeight p P (i - 1) * trainCore p P ε (i - 1) x
  have hd : 0 < d := mul_pos
    (train_coefficients_positive p P hT ε hε.1 (i - 1)).2.1
    (trainEstimates_core_pos p P hT ε hε.1 (i - 1) x)
  change _ / d ≤ _
  calc
    _ ≤ (A * shiftedNewton g x + B * shiftedNewton k x) / d :=
      (div_le_div_iff_of_pos_right hd).mpr habs
    _ = A * (shiftedNewton g x / d) + B * (shiftedNewton k x / d) := by ring
    _ ≤ A * C + B * C := add_le_add
      (mul_le_mul_of_nonneg_left (hC 2 (by norm_num) hp2 i x) hA)
      (mul_le_mul_of_nonneg_left (hC p hp le_rfl i x) hB)
    _ = C * (A + B) := by ring

/-- Clipping at zero is nonexpansive on the real line. -/
theorem counterexample_clip_difference (a b : ℝ) :
    |max 0 a - max 0 b| ≤ |a - b| := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left (le_of_not_ge hb), sub_zero, abs_of_nonneg ha]
      linarith [le_abs_self (a - b)]
  · by_cases hb : 0 ≤ b
    · rw [max_eq_left (le_of_not_ge ha), max_eq_right hb, zero_sub,
        abs_neg, abs_of_nonneg hb]
      linarith [neg_le_abs (a - b)]
    · rw [max_eq_left (le_of_not_ge ha), max_eq_left (le_of_not_ge hb),
        sub_self, abs_zero]
      exact abs_nonneg _

/-- Two clipped slopes are controlled by their common radius and their displacement. -/
theorem counterexample_clipped_slope_bound (p a b c s : ℝ) (hp : 2 < p)
    (ha : 0 ≤ a) (hb : |b| ≤ s) (hc : |c| ≤ s) :
    |(max 0 (a + b)) ^ (p - 1) - (max 0 (a + c)) ^ (p - 1)| ≤
      ((p - 1) * (2 : ℝ) ^ (p - 2)) *
        (a ^ (p - 2) + s ^ (p - 2)) * |b - c| := by
  have hs : 0 ≤ s := (abs_nonneg b).trans hb
  have hp1 : 0 ≤ p - 1 := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hmax (z : ℝ) (hz : |z| ≤ s) : max 0 (a + z) ≤ a + s := by
    apply max_le (add_nonneg ha hs)
    linarith [le_abs_self z]
  have hm := max_le (hmax b hb) (hmax c hc)
  have hmn : 0 ≤ max (max 0 (a + b)) (max 0 (a + c)) :=
    (le_max_left 0 (a + b)).trans (le_max_left _ _)
  have hd := counterexample_clip_difference (a + b) (a + c)
  have he : a + b - (a + c) = b - c := by ring
  rw [he] at hd
  have hr := counterexample_rpow_sub_le (p - 1) (max 0 (a + b))
    (max 0 (a + c)) (by linarith) (le_max_left _ _) (le_max_left _ _)
  have he' : p - 1 - 1 = p - 2 := by ring
  rw [he'] at hr
  calc
    _ ≤ (p - 1) * (max (max 0 (a + b)) (max 0 (a + c))) ^ (p - 2) *
        |max 0 (a + b) - max 0 (a + c)| := hr
    _ ≤ (p - 1) * (a + s) ^ (p - 2) * |b - c| :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hmn hm hp2) hp1)
        hd (abs_nonneg _) (by positivity)
    _ ≤ (p - 1) * ((2 : ℝ) ^ (p - 2) * (a ^ (p - 2) + s ^ (p - 2))) *
        |b - c| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (counterexample_rpow_add_le a s (p - 2) ha hs hp2)
          hp1) (abs_nonneg _)
    _ = _ := by ring

/-- A clipped power has its expected derivative, including at the clipping point. -/
theorem counterexample_clipped_power_hasDerivAt (p : ℝ) (hp : 1 < p) (z : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ p)
      (p * (max 0 z) ^ (p - 1)) z := by
  refine hasDerivAt_of_hasDerivAt_of_ne'
    (f := fun t : ℝ => (max 0 t) ^ p)
    (g := fun t : ℝ => p * (max 0 t) ^ (p - 1)) (x := (0 : ℝ)) ?_ ?_ ?_ z
  · intro t ht
    rcases lt_or_gt_of_ne ht with hn | hpos
    · rw [max_eq_left hn.le, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero]
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      have hev : ∀ᶠ u in nhds t, u < 0 :=
        (isOpen_lt continuous_id continuous_const).mem_nhds hn
      filter_upwards [hev] with u hu
      rw [max_eq_left hu.le, Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [max_eq_right hpos.le]
      apply (Real.hasDerivAt_rpow_const (x := t) (p := p)
        (Or.inr hp.le)).congr_of_eventuallyEq
      have hev : ∀ᶠ u in nhds t, 0 < u :=
        (isOpen_lt continuous_const continuous_id).mem_nhds hpos
      filter_upwards [hev] with u hu
      rw [max_eq_right hu.le]
  · exact (((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).max
      continuous_id).rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p))).continuousAt
  · have hc : Continuous (fun t : ℝ => (max 0 t) ^ (p - 1)) :=
      ((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).max
        continuous_id).rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p - 1))
    exact ((continuous_const : Continuous (fun _ : ℝ => p)).mul hc).continuousAt

/-- Taylor's remainder for a clipped power on a real segment. -/
theorem counterexample_clipped_power_remainder (p a b c s : ℝ) (hp : 2 < p)
    (ha : 0 ≤ a) (hs : |b| + |c| ≤ s) :
    |(max 0 (a + b + c)) ^ p - (max 0 (a + b)) ^ p -
        p * (max 0 (a + b)) ^ (p - 1) * c| ≤
      (p * ((p - 1) * (2 : ℝ) ^ (p - 2))) *
        (a ^ (p - 2) + s ^ (p - 2)) * |c| ^ 2 := by
  let K : ℝ := (p - 1) * (2 : ℝ) ^ (p - 2)
  let F : ℝ → ℝ := fun t => (max 0 (a + b + t * c)) ^ p -
    (max 0 (a + b)) ^ p - t * (p * (max 0 (a + b)) ^ (p - 1) * c)
  let D : ℝ → ℝ := fun t => p *
    ((max 0 (a + (b + t * c))) ^ (p - 1) - (max 0 (a + b)) ^ (p - 1)) * c
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    have ht := ((hasDerivAt_id t).mul_const c).const_add (a + b)
    have h := (counterexample_clipped_power_hasDerivAt p (by linarith) _).comp t ht
    have h' := (h.sub_const ((max 0 (a + b)) ^ p)).sub
      ((hasDerivAt_id t).mul_const (p * (max 0 (a + b)) ^ (p - 1) * c))
    change HasDerivAt F _ t at h'
    refine h'.congr_deriv ?_
    simp only [D, id_eq, ← add_assoc]
    ring
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by linarith : 0 ≤ p - 1)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖D t‖ ≤ p * K * (a ^ (p - 2) + s ^ (p - 2)) * |c| ^ 2 := by
    have htc : |t * c| ≤ |c| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg c) ht.2.le
    have hb : |b| ≤ s := (le_add_of_nonneg_right (abs_nonneg c)).trans hs
    have hbc : |b + t * c| ≤ s :=
      (abs_add_le _ _).trans ((add_le_add (le_refl |b|) htc).trans hs)
    have h := counterexample_clipped_slope_bound p a (b + t * c) b s hp ha hbc hb
    rw [add_sub_cancel_left] at h
    have hn : 0 ≤ s := (abs_nonneg b).trans hb
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p)]
    calc
      _ ≤ p * (K * (a ^ (p - 2) + s ^ (p - 2)) * |t * c|) * |c| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by linarith))
          (abs_nonneg c)
      _ ≤ p * (K * (a ^ (p - 2) + s ^ (p - 2)) * |c|) * |c| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htc (by positivity)) (by linarith)) (abs_nonneg c)
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hD t).hasDerivWithinAt) hbound
  simpa only [F, K, one_mul, zero_mul, add_zero, sub_self, sub_zero, Real.norm_eq_abs] using h

/-- A nonnegative power multiplied by the squared base raises the exponent by two. -/
theorem counterexample_rpow_mul_sq (p a : ℝ) (hp : 2 ≤ p) (ha : 0 ≤ a) :
    a ^ (p - 2) * a ^ 2 = a ^ p := by
  rw [← Real.rpow_two a, ← Real.rpow_add_of_nonneg ha (sub_nonneg.mpr hp)
    (by norm_num), sub_add_cancel]

/-- The physical error sum commutes with subtraction. -/
theorem counterexample_error_sum_sub (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (v w : ErrorSpace) (x : E3) :
    errorSum p P ε (v - w) x = errorSum p P ε v x - errorSum p P ε w x := by
  have h := counterexample_error_sum_add p P hT ε hε (v - w) w x
  rw [sub_add_cancel] at h
  linarith only [h]

/-- The scalar Taylor density is bounded by the quadratic and pure-power mixed sources. -/
theorem counterexample_taylor_density_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (d : ℝ) (hd : 0 ≤ d) (q v : ErrorSpace) (hq : ‖q‖ ≤ d) (y : E3) :
    |(max 0 (trainSum p P ε y + errorSum p P ε q y + errorSum p P ε v y)) ^ p -
        (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ p -
        p * (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
          errorSum p P ε v y| ≤
      (p * ((p - 1) * (2 : ℝ) ^ (p - 2)) * ‖v‖ ^ 2) *
        (trainSum p P ε y ^ (p - 2) * trainEnvelope p P ε y ^ 2) +
      (p * ((p - 1) * (2 : ℝ) ^ (p - 2)) * (d + ‖v‖) ^ (p - 2) * ‖v‖ ^ 2) *
        trainEnvelope p P ε y ^ p := by
  let a := trainSum p P ε y
  let E := trainEnvelope p P ε y
  let b := errorSum p P ε q y
  let c := errorSum p P ε v y
  let K := p * ((p - 1) * (2 : ℝ) ^ (p - 2))
  have hp : 2 < p := by linarith [hT.1.1]
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by linarith : 0 ≤ p)
      (mul_nonneg (by linarith : 0 ≤ p - 1)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
  obtain ⟨ha, hE⟩ := counterexample_sums_nonneg p P hT ε hε.1 y
  have hb : |b| ≤ d * E :=
    (error_sum_bound p P hT ε hε q y).trans (mul_le_mul_of_nonneg_right hq hE)
  have hc : |c| ≤ ‖v‖ * E := error_sum_bound p P hT ε hε v y
  have hs : |b| + |c| ≤ (d + ‖v‖) * E := by
    rw [add_mul]
    exact add_le_add hb hc
  have hsq : |c| ^ 2 ≤ (‖v‖ * E) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hc 2
  change |(max 0 (a + b + c)) ^ p - (max 0 (a + b)) ^ p -
      p * (max 0 (a + b)) ^ (p - 1) * c| ≤
    K * ‖v‖ ^ 2 * (a ^ (p - 2) * E ^ 2) +
      K * (d + ‖v‖) ^ (p - 2) * ‖v‖ ^ 2 * E ^ p
  change 0 ≤ a at ha
  change 0 ≤ E at hE
  calc
    _ ≤ K * (a ^ (p - 2) + ((d + ‖v‖) * E) ^ (p - 2)) * |c| ^ 2 :=
      counterexample_clipped_power_remainder p a b c _ hp ha hs
    _ ≤ K * (a ^ (p - 2) + ((d + ‖v‖) * E) ^ (p - 2)) * (‖v‖ * E) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (add_nonneg hd (norm_nonneg v)) hE,
        ← counterexample_rpow_mul_sq p E hp.le hE]
      ring

/-- Taylor's density has the stated normalized potential, by absolute integrability. -/
theorem counterexample_taylor_value_eq (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q v : ErrorSpace) (a : ℤ × E3) :
    (trainNonlinearMap p P hT ε hε (q + v) -
      trainNonlinearMap p P hT ε hε q - nonlinearDerivative p P hT ε hε q v) a =
      shiftedNewton (fun y => trainPartition p P ε (a.1 + 1) y *
        ((max 0 (trainSum p P ε y + errorSum p P ε q y + errorSum p P ε v y)) ^ p -
          (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ p -
          p * (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
            errorSum p P ε v y)) (trainDenormalize P ε a.1 a.2) /
        (trainWeight p P a.1 * trainCore p P ε a.1 (trainDenormalize P ε a.1 a.2)) := by
  let x := trainDenormalize P ε a.1 a.2
  let i := a.1 + 1
  let d := trainWeight p P a.1 * trainCore p P ε a.1 x
  let g : ErrorSpace → E3 → ℝ := fun r y => trainPartition p P ε i y *
    ((max 0 (trainSum p P ε y + errorSum p P ε r y)) ^ p - trainSum p P ε y ^ p)
  let k : E3 → ℝ := fun y => trainPartition p P ε i y *
    (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) * errorSum p P ε v y
  have hg (r : ErrorSpace) : Integrable (fun y => kernel (x + shift - y) * g r y) := by
    have h := counterexample_increment_source p P hT ε hε r
    have h' := counterexample_allocated_source p P hT ε hε i _ _ _ h.1 h.2
    exact (newton_integrable h'.1 h'.2.1 (x + shift)).1
  have hk : Integrable (fun y => kernel (x + shift - y) * k y) := by
    have h := counterexample_derivative_density p P hT ε hε q v i
    exact (newton_integrable h.1 h.2 (x + shift)).1
  let f : E3 → ℝ := fun y =>
    (max 0 (trainSum p P ε y + errorSum p P ε q y + errorSum p P ε v y)) ^ p -
      (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ p -
      p * (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
        errorSum p P ε v y
  have he : shiftedNewton (g (q + v)) x - shiftedNewton (g q) x -
      p * shiftedNewton k x = shiftedNewton (fun y => trainPartition p P ε i y * f y) x := by
    have hsub : Integrable (fun y => kernel (x + shift - y) * g (q + v) y -
        kernel (x + shift - y) * g q y) :=
      (hg (q + v)).sub (hg q)
    have hmul : Integrable (fun y => p * (kernel (x + shift - y) * k y)) :=
      hk.const_mul p
    unfold shiftedNewton newton
    rw [← integral_const_mul p, ← integral_sub (hg (q + v)) (hg q)]
    rw [← integral_sub hsub hmul]
    congr 1
    funext y
    dsimp [g, k, f]
    rw [counterexample_error_sum_add p P hT ε hε]
    have ha : trainSum p P ε y + (errorSum p P ε q y + errorSum p P ε v y) =
        trainSum p P ε y + errorSum p P ε q y + errorSum p P ε v y := by ring
    rw [ha]
    ring
  change (trainResidual p P hT ε hε a + shiftedNewton (g (q + v)) x / d) -
    (trainResidual p P hT ε hε a + shiftedNewton (g q) x / d) -
    p * shiftedNewton k x / d =
    shiftedNewton (fun y => trainPartition p P ε i y * f y) x / d
  rw [← he]
  ring

/-- Uniform Taylor bounds follow from the mixed potential estimates. -/
theorem counterexample_nonlinear_taylor_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1),
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ q v : ErrorSpace, ‖q‖ ≤ d →
        ‖trainNonlinearMap p P hT ε hε (q + v) -
            trainNonlinearMap p P hT ε hε q -
            nonlinearDerivative p P hT ε hε q v‖ ≤
          C * ((1 + d ^ (p - 2)) * ‖v‖ ^ 2 + ‖v‖ ^ p) := by
  obtain ⟨M, hM, hmix⟩ := train_mixed_potential_bound p P hT
  have hp : 2 < p := by linarith [hT.1.1]
  let K : ℝ := p * ((p - 1) * (2 : ℝ) ^ (p - 2))
  let B : ℝ := (2 : ℝ) ^ (p - 2)
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos (by linarith : 0 < p)
      (mul_pos (by linarith : 0 < p - 1)
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
  have hB : 1 ≤ B := Real.one_le_rpow (by norm_num) (by linarith)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  refine ⟨M * K * B, by positivity, ?_⟩
  intro ε hε d hd _ q v hq
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro a
  rw [Real.norm_eq_abs, counterexample_taylor_value_eq p P hT ε hε q v a]
  let x := trainDenormalize P ε a.1 a.2
  let f : E3 → ℝ := fun y =>
    (max 0 (trainSum p P ε y + errorSum p P ε q y + errorSum p P ε v y)) ^ p -
      (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ p -
      p * (max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) *
        errorSum p P ε v y
  have hs := train_sums_continuous p P hT ε hε q
  have hv := (train_sums_continuous p P hT ε hε v).2.2
  have hqv := hs.1.add hs.2.2
  have hc : Continuous f := by
    unfold f
    exact (((continuous_const.max (hqv.add hv)).rpow_const (fun _ => Or.inr (by linarith))).sub
      ((continuous_const.max hqv).rpow_const (fun _ => Or.inr (by linarith)))).sub
      ((continuous_const.mul ((continuous_const.max hqv).rpow_const
        (fun _ => Or.inr (by linarith)))).mul hv)
  have hb := counterexample_quadratic_allocated_bound p P hT ε hε M
    (hmix ε hε.1 hε.2) (a.1 + 1) (K * ‖v‖ ^ 2)
    (K * (d + ‖v‖) ^ (p - 2) * ‖v‖ ^ 2) (by positivity) (by positivity) f hc
    (counterexample_taylor_density_bound p P hT ε hε d hd.le q v hq) x
  rw [add_sub_cancel_right] at hb
  have hden := mul_pos (train_coefficients_positive p P hT ε hε.1 a.1).2.1
    (trainEstimates_core_pos p P hT ε hε.1 a.1 x)
  change |shiftedNewton (fun y => trainPartition p P ε (a.1 + 1) y * f y) x /
      (trainWeight p P a.1 * trainCore p P ε a.1 x)| ≤ _
  rw [abs_div, abs_of_pos hden]
  have hpw : (d + ‖v‖) ^ (p - 2) ≤ B * (d ^ (p - 2) + ‖v‖ ^ (p - 2)) :=
    counterexample_rpow_add_le d ‖v‖ (p - 2) hd.le (norm_nonneg v) (by linarith)
  calc
    _ ≤ M * (K * ‖v‖ ^ 2 + K * (d + ‖v‖) ^ (p - 2) * ‖v‖ ^ 2) := hb
    _ = (M * K) * ((1 + (d + ‖v‖) ^ (p - 2)) * ‖v‖ ^ 2) := by ring
    _ ≤ (M * K) * ((B + B * (d ^ (p - 2) + ‖v‖ ^ (p - 2))) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add hB hpw)
        (sq_nonneg _)) (by positivity)
    _ = _ := by
      rw [← counterexample_rpow_mul_sq p ‖v‖ hp.le (norm_nonneg v)]
      ring

/-- Differences of derivative densities have a quadratic mixed majorant. -/
theorem counterexample_slope_density_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q r v : ErrorSpace) (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1) (y : E3) :
    |p * ((max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) -
        (max 0 (trainSum p P ε y + errorSum p P ε r y)) ^ (p - 1)) *
        errorSum p P ε v y| ≤
      (p * ((p - 1) * (2 : ℝ) ^ (p - 2)) * ‖q - r‖ * ‖v‖) *
        (trainSum p P ε y ^ (p - 2) * trainEnvelope p P ε y ^ 2) +
      (p * ((p - 1) * (2 : ℝ) ^ (p - 2)) * ‖q - r‖ * ‖v‖) *
        trainEnvelope p P ε y ^ p := by
  let a := trainSum p P ε y
  let E := trainEnvelope p P ε y
  let b := errorSum p P ε q y
  let c := errorSum p P ε r y
  let w := errorSum p P ε v y
  let K := (p - 1) * (2 : ℝ) ^ (p - 2)
  have hp : 2 < p := by linarith [hT.1.1]
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by linarith : 0 ≤ p - 1)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  obtain ⟨ha, hE⟩ := counterexample_sums_nonneg p P hT ε hε.1 y
  change 0 ≤ a at ha
  change 0 ≤ E at hE
  have hb : |b| ≤ E :=
    (error_sum_bound p P hT ε hε q y).trans (mul_le_of_le_one_left hE hq)
  have hc : |c| ≤ E :=
    (error_sum_bound p P hT ε hε r y).trans (mul_le_of_le_one_left hE hr)
  have hbc : |b - c| ≤ ‖q - r‖ * E := by
    change |errorSum p P ε q y - errorSum p P ε r y| ≤ ‖q - r‖ * E
    rw [← counterexample_error_sum_sub p P hT ε hε q r y]
    exact error_sum_bound p P hT ε hε (q - r) y
  have hw : |w| ≤ ‖v‖ * E := error_sum_bound p P hT ε hε v y
  have h := counterexample_clipped_slope_bound p a b c E hp ha hb hc
  change |p * ((max 0 (a + b)) ^ (p - 1) -
    (max 0 (a + c)) ^ (p - 1)) * w| ≤
    p * K * ‖q - r‖ * ‖v‖ * (a ^ (p - 2) * E ^ 2) +
      p * K * ‖q - r‖ * ‖v‖ * E ^ p
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p)]
  calc
    _ ≤ p * (K * (a ^ (p - 2) + E ^ (p - 2)) * |b - c|) * |w| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by linarith)) (abs_nonneg w)
    _ ≤ p * (K * (a ^ (p - 2) + E ^ (p - 2)) * (‖q - r‖ * E)) * (‖v‖ * E) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbc
        (by positivity)) (by linarith)) hw (abs_nonneg w) (by positivity)
    _ = _ := by rw [← counterexample_rpow_mul_sq p E hp.le hE]; ring

/-- Subtracting two derivative values gives the potential of the difference density. -/
theorem counterexample_slope_value_eq (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q r v : ErrorSpace) (a : ℤ × E3) :
    ((nonlinearDerivative p P hT ε hε q - nonlinearDerivative p P hT ε hε r) v) a =
      shiftedNewton (fun y => trainPartition p P ε (a.1 + 1) y *
        (p * ((max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) -
          (max 0 (trainSum p P ε y + errorSum p P ε r y)) ^ (p - 1)) *
          errorSum p P ε v y)) (trainDenormalize P ε a.1 a.2) /
        (trainWeight p P a.1 * trainCore p P ε a.1 (trainDenormalize P ε a.1 a.2)) := by
  let x := trainDenormalize P ε a.1 a.2
  let i := a.1 + 1
  let d := trainWeight p P a.1 * trainCore p P ε a.1 x
  let k : ErrorSpace → E3 → ℝ := fun u y => trainPartition p P ε i y *
    (max 0 (trainSum p P ε y + errorSum p P ε u y)) ^ (p - 1) * errorSum p P ε v y
  have hk (u : ErrorSpace) : Integrable (fun y => kernel (x + shift - y) * k u y) := by
    have h := counterexample_derivative_density p P hT ε hε u v i
    exact (newton_integrable h.1 h.2 (x + shift)).1
  let f : E3 → ℝ := fun y =>
    p * ((max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) -
      (max 0 (trainSum p P ε y + errorSum p P ε r y)) ^ (p - 1)) * errorSum p P ε v y
  have he : p * shiftedNewton (k q) x - p * shiftedNewton (k r) x =
      shiftedNewton (fun y => trainPartition p P ε i y * f y) x := by
    unfold shiftedNewton newton
    rw [← mul_sub, ← integral_sub (hk q) (hk r), ← integral_const_mul]
    congr 1
    funext y
    dsimp [k, f]
    ring
  change p * shiftedNewton (k q) x / d - p * shiftedNewton (k r) x / d =
    shiftedNewton (fun y => trainPartition p P ε i y * f y) x / d
  rw [← sub_div, he]

/-- The nonlinear map is Fréchet differentiable at every point of the unit ball. -/
theorem train_nonlinear_hasFDerivAt (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (hq : ‖q‖ ≤ 1) :
    HasFDerivAt (trainNonlinearMap p P hT ε hε)
      (nonlinearDerivative p P hT ε hε q) q := by
  obtain ⟨C, hC, h⟩ := counterexample_nonlinear_taylor_bound p P hT
  have hp : 2 ≤ p := by linarith [hT.1.1]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have h3C : 0 < 3 * C := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ErrorSpace)
    (lt_min zero_lt_one (div_pos hc h3C))] with v hv
  have hv' : ‖v‖ < min 1 (c / (3 * C)) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hv1 := hv'.le.trans (min_le_left _ _)
  have hvc : 3 * C * ‖v‖ ≤ c := by
    have hh := hv'.le.trans (min_le_right _ _)
    exact (by
      rw [mul_comm]
      exact (le_div_iff₀ h3C).mp hh)
  have hpw : ‖v‖ ^ p ≤ ‖v‖ ^ (2 : ℕ) := by
    by_cases hz : ‖v‖ = 0
    · rw [hz, Real.zero_rpow (by linarith : p ≠ 0)]
      norm_num
    · rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge
        (lt_of_le_of_ne (norm_nonneg v) (fun hzero => hz hzero.symm)) hv1 hp
  have hb := h ε hε 1 zero_lt_one le_rfl q v hq
  rw [Real.one_rpow] at hb
  calc
    _ ≤ C * ((1 + 1) * ‖v‖ ^ 2 + ‖v‖ ^ p) := hb
    _ ≤ C * ((1 + 1) * ‖v‖ ^ 2 + ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hpw) hC.le
    _ = (3 * C * ‖v‖) * ‖v‖ := by ring
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hvc (norm_nonneg _)

/-- A uniform Fréchet remainder estimate is valid throughout the unit ball. -/
theorem train_nonlinear_derivative_remainder (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1),
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ q v : ErrorSpace, ‖q‖ ≤ d →
        ‖trainNonlinearMap p P hT ε hε (q + v) -
            trainNonlinearMap p P hT ε hε q -
            nonlinearDerivative p P hT ε hε q v‖ ≤
          C * ((1 + d ^ (p - 2)) * ‖v‖ ^ 2 + ‖v‖ ^ p) := by
  exact counterexample_nonlinear_taylor_bound p P hT

/-- The derivative is uniformly Lipschitz on the full closed unit ball. -/
theorem train_nonlinear_derivative_lipschitz (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1),
      ∀ q r : ErrorSpace, ‖q‖ ≤ 1 → ‖r‖ ≤ 1 →
        ‖nonlinearDerivative p P hT ε hε q -
            nonlinearDerivative p P hT ε hε r‖ ≤ C * ‖q - r‖ := by
  obtain ⟨M, hM, hmix⟩ := train_mixed_potential_bound p P hT
  have hp : 2 < p := by linarith [hT.1.1]
  let K := p * ((p - 1) * (2 : ℝ) ^ (p - 2))
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos (by linarith : 0 < p)
      (mul_pos (by linarith : 0 < p - 1)
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
  refine ⟨2 * M * K, by positivity, ?_⟩
  intro ε hε q r hq hr
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro a
  rw [Real.norm_eq_abs, counterexample_slope_value_eq p P hT ε hε q r v a]
  let x := trainDenormalize P ε a.1 a.2
  let f : E3 → ℝ := fun y =>
    p * ((max 0 (trainSum p P ε y + errorSum p P ε q y)) ^ (p - 1) -
      (max 0 (trainSum p P ε y + errorSum p P ε r y)) ^ (p - 1)) * errorSum p P ε v y
  have hs := train_sums_continuous p P hT ε hε q
  have hr' := (train_sums_continuous p P hT ε hε r).2.2
  have hv := (train_sums_continuous p P hT ε hε v).2.2
  have hc : Continuous f := by
    unfold f
    exact (continuous_const.mul
      (((continuous_const.max (hs.1.add hs.2.2)).rpow_const
        (fun _ => Or.inr (by linarith))).sub
        ((continuous_const.max (hs.1.add hr')).rpow_const
          (fun _ => Or.inr (by linarith))))).mul hv
  have hb := counterexample_quadratic_allocated_bound p P hT ε hε M
    (hmix ε hε.1 hε.2) (a.1 + 1) (K * ‖q - r‖ * ‖v‖)
    (K * ‖q - r‖ * ‖v‖) (by positivity) (by positivity) f hc
    (counterexample_slope_density_bound p P hT ε hε q r v hq hr) x
  rw [add_sub_cancel_right] at hb
  have hden := mul_pos (train_coefficients_positive p P hT ε hε.1 a.1).2.1
    (trainEstimates_core_pos p P hT ε hε.1 a.1 x)
  change |shiftedNewton (fun y => trainPartition p P ε (a.1 + 1) y * f y) x /
      (trainWeight p P a.1 * trainCore p P ε a.1 x)| ≤ _
  rw [abs_div, abs_of_pos hden]
  exact hb.trans_eq (by ring)

/-- The nonlinear remainder after subtracting the residual and zero derivative. -/
def trainRemainder (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (q : ErrorSpace) : ErrorSpace :=
  trainNonlinearMap p P hT ε hε q - trainResidual p P hT ε hε -
    linearZeroOperator p P hT ε hε q

/-- The nonlinear remainder vanishes at zero. -/
theorem train_remainder_zero (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    trainRemainder p P hT ε hε 0 = 0 := by
  simp [trainRemainder, trainNonlinearMap, nonlinear_increment_zero]

/-- The direct two-point remainder estimate holds on every smaller closed ball. -/
theorem train_remainder_lipschitz (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1),
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ q r : ErrorSpace,
        ‖q‖ ≤ d → ‖r‖ ≤ d →
        ‖trainRemainder p P hT ε hε q - trainRemainder p P hT ε hε r‖ ≤
          C * d * ‖q - r‖ := by
  obtain ⟨C, hC, hLip⟩ := train_nonlinear_derivative_lipschitz p P hT
  refine ⟨C, hC, ?_⟩
  intro ε hε d hd hd1 q r hq hr
  let S : Set ErrorSpace := Metric.closedBall 0 d
  have hS : Convex ℝ S := convex_closedBall _ _
  have hmem (v : ErrorSpace) : v ∈ S ↔ ‖v‖ ≤ d := by
    simp [S, Metric.mem_closedBall, dist_zero_right]
  have hderiv (v : ErrorSpace) (hv : v ∈ S) :
      HasFDerivWithinAt (trainRemainder p P hT ε hε)
        (nonlinearDerivative p P hT ε hε v - linearZeroOperator p P hT ε hε) S v := by
    have hv1 := ((hmem v).mp hv).trans hd1
    exact (((train_nonlinear_hasFDerivAt p P hT ε hε v hv1).sub_const
      (trainResidual p P hT ε hε)).sub
      (linearZeroOperator p P hT ε hε).hasFDerivAt).hasFDerivWithinAt
  have hb (v : ErrorSpace) (hv : v ∈ S) :
      ‖nonlinearDerivative p P hT ε hε v - linearZeroOperator p P hT ε hε‖ ≤ C * d := by
    rw [← nonlinear_derivative_zero p P hT ε hε]
    have h := hLip ε hε v 0 (((hmem v).mp hv).trans hd1) (by simp)
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((hmem v).mp hv) hC.le)
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hb hS
    ((hmem r).mpr hr) ((hmem q).mpr hq)

/-- One common constant bounds the residual, linear defect, and nonlinear remainder. -/
def HasTrainBounds (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (C : ℝ) : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1),
    ‖trainResidual p P hT ε hε‖ ≤ C * ε ^ trainZeta ∧
    ‖linearZeroOperator p P hT ε hε - idealOperator p P hT‖ ≤
      C * ε ^ trainZeta ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ q r : ErrorSpace,
      ‖q‖ ≤ d → ‖r‖ ≤ d →
      ‖trainRemainder p P hT ε hε q - trainRemainder p P hT ε hε r‖ ≤
        C * d * ‖q - r‖

/-- A common estimate constant can be fixed before the physical scale is chosen. -/
theorem exists_train_bounds (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 1 ≤ C ∧ HasTrainBounds p P hT C := by
  obtain ⟨A, hA, hres⟩ := train_residual_bound p P hT
  obtain ⟨B, hB, hlin⟩ := train_linear_comparison p P hT
  obtain ⟨D, hD, hrem⟩ := train_remainder_lipschitz p P hT
  let C : ℝ := 1 + A + B + D
  have hCA : A ≤ C := by dsimp [C]; linarith
  have hCB : B ≤ C := by dsimp [C]; linarith
  have hCD : D ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro ε hε
  have ht : 0 ≤ ε ^ trainZeta := Real.rpow_nonneg hε.1.le _
  refine ⟨(hres ε hε).trans (mul_le_mul_of_nonneg_right hCA ht),
    (hlin ε hε).trans (mul_le_mul_of_nonneg_right hCB ht), ?_⟩
  intro d hd hd1 q r hq hr
  exact (hrem ε hε d hd hd1 q r hq hr).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hd.le) (norm_nonneg _))

/-- The smallness threshold chosen after fixing the inverse and estimate constants. -/
def trainSmallness (p M C : ℝ) : ℝ :=
  min 1 (min (trainAmplitude p 0 / (8 * M * C))
    (1 / (4 * M * C * (1 + 2 * M * C))))

/-- The largest physical scale allowed by the explicit contraction estimates. -/
def trainScaleThreshold (p M C : ℝ) : ℝ :=
  trainSmallness p M C ^ 4

/-- The radius of the closed correction ball at a physical scale. -/
def trainCorrectionRadius (M C ε : ℝ) : ℝ :=
  2 * M * C * ε ^ trainZeta

/-- The complete closed correction ball with the amplitude phase fixed. -/
def trainPhaseBall (ell : Core →L[ℝ] ℝ) (r : ℝ) : Set ErrorSpace :=
  {q | amplitudePhase ell q = 0 ∧ ‖q‖ ≤ r}

/-- The contraction map obtained by applying the phased bilateral inverse. -/
def trainContractionMap (p : ℝ) (P : ProfileData) (hT : TrainAdmissible p P)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (R : ErrorSpace →L[ℝ] ErrorSpace) (q : ErrorSpace) : ErrorSpace :=
  R (trainResidual p P hT ε hε +
    (linearZeroOperator p P hT ε hε - idealOperator p P hT) q +
    trainRemainder p P hT ε hε q)

/-- The central packet has an amplitude strictly between zero and one. -/
theorem counterexample_amplitude_zero_bounds (p : ℝ) :
    0 < trainAmplitude p 0 ∧ trainAmplitude p 0 < 1 := by
  constructor
  · exact Real.exp_pos _
  · unfold trainAmplitude
    rw [Real.exp_lt_one_iff]
    norm_num

/-- The explicit smallness threshold is positive and at most one. -/
theorem train_smallness_positive (p M C : ℝ)
    (hM : 1 ≤ M) (hC : 1 ≤ C) :
    0 < trainSmallness p M C ∧ trainSmallness p M C ≤ 1 ∧
    0 < trainScaleThreshold p M C ∧ trainScaleThreshold p M C ≤ 1 := by
  have hM0 : 0 < M := by linarith
  have hC0 : 0 < C := by linarith
  have hs : 0 < trainSmallness p M C := by
    unfold trainSmallness
    exact lt_min zero_lt_one
      (lt_min (div_pos (counterexample_amplitude_zero_bounds p).1 (by positivity))
        (div_pos zero_lt_one (by positivity)))
  have hs1 : trainSmallness p M C ≤ 1 := min_le_left _ _
  refine ⟨hs, hs1, pow_pos hs _, ?_⟩
  unfold trainScaleThreshold
  calc
    trainSmallness p M C ^ 4 ≤ (1 : ℝ) ^ 4 := by gcongr
    _ = 1 := by norm_num

/-- Taking the positive quarter power recovers the prescribed smallness bound. -/
theorem counterexample_scale_root_le (p M C ε : ℝ)
    (hM : 1 ≤ M) (hC : 1 ≤ C)
    (hε : 0 < ε ∧ ε ≤ trainScaleThreshold p M C) :
    ε ^ trainZeta ≤ trainSmallness p M C := by
  have hs := (train_smallness_positive p M C hM hC).1
  calc
    ε ^ trainZeta ≤ trainScaleThreshold p M C ^ trainZeta :=
      Real.rpow_le_rpow hε.1.le hε.2 (by norm_num [trainZeta])
    _ = trainSmallness p M C := by
      unfold trainScaleThreshold
      rw [← Real.rpow_natCast (trainSmallness p M C) 4, ← Real.rpow_mul hs.le]
      norm_num [trainZeta]

/-- The correction radius preserves positivity at the zeroth packet. -/
theorem train_correction_radius_bound (p M C ε : ℝ)
    (hM : 1 ≤ M) (hC : 1 ≤ C)
    (hε : 0 < ε ∧ ε ≤ trainScaleThreshold p M C) :
    0 < trainCorrectionRadius M C ε ∧
    trainCorrectionRadius M C ε ≤ trainAmplitude p 0 / 4 ∧
    trainCorrectionRadius M C ε < 1 := by
  have hM0 : 0 < M := by linarith
  have hC0 : 0 < C := by linarith
  have ht := counterexample_scale_root_le p M C ε hM hC hε
  have ht' : ε ^ trainZeta ≤ trainAmplitude p 0 / (8 * M * C) :=
    ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hprod := (le_div_iff₀ (show 0 < 8 * M * C by positivity)).mp ht'
  have hrad : trainCorrectionRadius M C ε ≤ trainAmplitude p 0 / 4 := by
    unfold trainCorrectionRadius
    nlinarith only [hprod]
  have hrad_pos : 0 < trainCorrectionRadius M C ε := by
    unfold trainCorrectionRadius
    exact mul_pos (mul_pos (mul_pos (by norm_num) hM0) hC0)
      (Real.rpow_pos_of_pos hε.1 trainZeta)
  exact ⟨hrad_pos, hrad,
    hrad.trans_lt (by linarith [(counterexample_amplitude_zero_bounds p).2])⟩

/-- The phased closed ball is complete. -/
theorem train_phase_ball_complete (ell : Core →L[ℝ] ℝ) (r : ℝ) :
    IsComplete (trainPhaseBall ell r) := by
  have hc : IsClosed {q : ErrorSpace | amplitudePhase ell q = 0} :=
    isClosed_eq (amplitudePhase ell).continuous continuous_const
  have hd : IsClosed {q : ErrorSpace | ‖q‖ ≤ r} :=
    isClosed_le continuous_norm continuous_const
  exact (hc.inter hd).isComplete

/-- The explicit scale makes the contraction coefficient at most one quarter. -/
theorem counterexample_contraction_factor (p M C ε : ℝ)
    (hM : 1 ≤ M) (hC : 1 ≤ C)
    (hε : 0 < ε ∧ ε ≤ trainScaleThreshold p M C) :
    M * (C * ε ^ trainZeta + C * trainCorrectionRadius M C ε) ≤ (1 / 4 : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hC0 : 0 < C := by linarith
  have ht := counterexample_scale_root_le p M C ε hM hC hε
  have ht' : ε ^ trainZeta ≤ 1 / (4 * M * C * (1 + 2 * M * C)) :=
    ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hprod := (le_div_iff₀
    (show 0 < 4 * M * C * (1 + 2 * M * C) by positivity)).mp ht'
  unfold trainCorrectionRadius
  nlinarith only [hprod]

/-- The two-point contraction estimate before imposing the explicit smallness threshold. -/
theorem counterexample_contraction_difference (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ)
    (R : ErrorSpace →L[ℝ] ErrorSpace) (M C : ℝ)
    (hM : 1 ≤ M) (hR : HasTrainInverse p P hT ell R M)
    (hB : HasTrainBounds p P hT C)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1)
    (q r : ErrorSpace) (hq : ‖q‖ ≤ d) (hr : ‖r‖ ≤ d) :
    ‖trainContractionMap p P hT ε hε R q - trainContractionMap p P hT ε hε R r‖ ≤
      M * (C * ε ^ trainZeta + C * d) * ‖q - r‖ := by
  let L : ErrorSpace →L[ℝ] ErrorSpace :=
    linearZeroOperator p P hT ε hε - idealOperator p P hT
  let N : ErrorSpace → ErrorSpace := trainRemainder p P hT ε hε
  have hm : 0 ≤ M := by linarith
  have hdiff :
      trainContractionMap p P hT ε hε R q - trainContractionMap p P hT ε hε R r =
        R (L (q - r) + (N q - N r)) := by
    change R (trainResidual p P hT ε hε + L q + N q) -
      R (trainResidual p P hT ε hε + L r + N r) = _
    rw [← map_sub, map_sub L]
    congr 1
    abel
  have hL : ‖L (q - r)‖ ≤ C * ε ^ trainZeta * ‖q - r‖ :=
    (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hB ε hε).2.1 (norm_nonneg _))
  have hN : ‖N q - N r‖ ≤ C * d * ‖q - r‖ :=
    (hB ε hε).2.2 d hd hd1 q r hq hr
  rw [hdiff]
  calc
    ‖R (L (q - r) + (N q - N r))‖ ≤ M * ‖L (q - r) + (N q - N r)‖ :=
      (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR.2.2.2 (norm_nonneg _))
    _ ≤ M * (‖L (q - r)‖ + ‖N q - N r‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hm
    _ ≤ M * (C * ε ^ trainZeta * ‖q - r‖ + C * d * ‖q - r‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hL hN) hm
    _ = _ := by ring

/-- The contraction sends its phased ball into a smaller concentric ball. -/
theorem train_contraction_invariant (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ)
    (R : ErrorSpace →L[ℝ] ErrorSpace) (M C : ℝ)
    (hM : 1 ≤ M) (hC : 1 ≤ C)
    (hR : HasTrainInverse p P hT ell R M) (hB : HasTrainBounds p P hT C)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (hsmall : ε ≤ trainScaleThreshold p M C)
    (q : ErrorSpace) (hq : q ∈ trainPhaseBall ell (trainCorrectionRadius M C ε)) :
    trainContractionMap p P hT ε hε R q ∈
      trainPhaseBall ell ((3 / 4 : ℝ) * trainCorrectionRadius M C ε) := by
  have hrad := train_correction_radius_bound p M C ε hM hC ⟨hε.1, hsmall⟩
  have hfac := counterexample_contraction_factor p M C ε hM hC ⟨hε.1, hsmall⟩
  let d := trainCorrectionRadius M C ε
  let G := trainContractionMap p P hT ε hε R
  have hq' : ‖q‖ ≤ d := hq.2
  have hdiff : ‖G q - G 0‖ ≤ (1 / 4 : ℝ) * ‖q‖ := by
    have h := counterexample_contraction_difference p P hT ell R M C hM hR hB ε hε
      d hrad.1 hrad.2.2.le q 0 hq' (by simpa only [norm_zero] using hrad.1.le)
    have h' := h.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg (q - 0)))
    simpa only [sub_zero] using h'
  have hzero : G 0 = R (trainResidual p P hT ε hε) := by
    simp [G, trainContractionMap, train_remainder_zero]
  have hG0 : ‖G 0‖ ≤ d / 2 := by
    rw [hzero]
    calc
      ‖R (trainResidual p P hT ε hε)‖ ≤ M * ‖trainResidual p P hT ε hε‖ :=
        (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR.2.2.2 (norm_nonneg _))
      _ ≤ M * (C * ε ^ trainZeta) :=
        mul_le_mul_of_nonneg_left (hB ε hε).1 (by linarith)
      _ = d / 2 := by dsimp [d, trainCorrectionRadius]; ring
  change amplitudePhase ell (G q) = 0 ∧ ‖G q‖ ≤ (3 / 4 : ℝ) * d
  refine ⟨hR.1 _, ?_⟩
  calc
    ‖G q‖ = ‖(G q - G 0) + G 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖G q - G 0‖ + ‖G 0‖ := norm_add_le _ _
    _ ≤ (3 / 4 : ℝ) * d := by linarith

/-- The contraction has Lipschitz constant at most one quarter on its ball. -/
theorem train_contraction_lipschitz (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ)
    (R : ErrorSpace →L[ℝ] ErrorSpace) (M C : ℝ)
    (hM : 1 ≤ M) (hC : 1 ≤ C)
    (hR : HasTrainInverse p P hT ell R M) (hB : HasTrainBounds p P hT C)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (hsmall : ε ≤ trainScaleThreshold p M C)
    (q r : ErrorSpace)
    (hq : q ∈ trainPhaseBall ell (trainCorrectionRadius M C ε))
    (hr : r ∈ trainPhaseBall ell (trainCorrectionRadius M C ε)) :
    ‖trainContractionMap p P hT ε hε R q -
        trainContractionMap p P hT ε hε R r‖ ≤ (1 / 4 : ℝ) * ‖q - r‖ := by
  have hrad := train_correction_radius_bound p M C ε hM hC ⟨hε.1, hsmall⟩
  have hfac := counterexample_contraction_factor p M C ε hM hC ⟨hε.1, hsmall⟩
  exact (counterexample_contraction_difference p P hT ell R M C hM hR hB ε hε
    (trainCorrectionRadius M C ε) hrad.1 hrad.2.2.le q r hq.2 hr.2).trans
    (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))

/-- A contraction fixed point solves the allocated correction equation. -/
theorem train_contraction_fixedPoint_solves (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ)
    (R : ErrorSpace →L[ℝ] ErrorSpace) (M : ℝ)
    (hR : HasTrainInverse p P hT ell R M)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (q : ErrorSpace)
    (hq : trainContractionMap p P hT ε hε R q = q) :
    trainNonlinearMap p P hT ε hε q = q := by
  let f : ErrorSpace := trainResidual p P hT ε hε +
    (linearZeroOperator p P hT ε hε - idealOperator p P hT) q +
    trainRemainder p P hT ε hε q
  have hf : R f = q := hq
  have he := congrArg (fun A : ErrorSpace →L[ℝ] ErrorSpace => A f) hR.2.1
  change R f - idealOperator p P hT (R f) = f at he
  rw [hf] at he
  calc
    trainNonlinearMap p P hT ε hε q = f + idealOperator p P hT q := by
      dsimp [f, trainRemainder]
      rw [sub_apply]
      abel
    _ = q := by rw [← he, sub_add_cancel]

/-- The phased contraction has a fixed correction with the prescribed bound. -/
theorem exists_train_fixed_point (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ)
    (R : ErrorSpace →L[ℝ] ErrorSpace) (M C : ℝ)
    (hM : 1 ≤ M) (hC : 1 ≤ C)
    (hR : HasTrainInverse p P hT ell R M) (hB : HasTrainBounds p P hT C)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (hsmall : ε ≤ trainScaleThreshold p M C) :
    ∃ q : ErrorSpace, amplitudePhase ell q = 0 ∧
      ‖q‖ ≤ trainCorrectionRadius M C ε ∧
      ‖q‖ ≤ trainAmplitude p 0 / 4 ∧
      trainNonlinearMap p P hT ε hε q = q := by
  let d := trainCorrectionRadius M C ε
  let G := trainContractionMap p P hT ε hε R
  let S := trainPhaseBall ell d
  have hrad := train_correction_radius_bound p M C ε hM hC ⟨hε.1, hsmall⟩
  have hm : Set.MapsTo G S S := by
    intro q hq
    have h := train_contraction_invariant p P hT ell R M C hM hC hR hB ε hε hsmall q hq
    change amplitudePhase ell (G q) = 0 ∧ ‖G q‖ ≤ d
    exact ⟨h.1, h.2.trans (by dsimp [d]; linarith [hrad.1])⟩
  let k : NNReal := ⟨1 / 4, by norm_num⟩
  have hk_lt : k < 1 := by
    change (1 / 4 : ℝ) < 1
    norm_num
  have hk : ContractingWith k (hm.restrict G S S) := by
    refine ⟨hk_lt, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro q r
    change dist (G (q : ErrorSpace)) (G (r : ErrorSpace)) ≤
      (1 / 4 : ℝ) * dist (q : ErrorSpace) (r : ErrorSpace)
    simp only [dist_eq_norm]
    exact train_contraction_lipschitz p P hT ell R M C hM hC hR hB ε hε hsmall
      q r q.property r.property
  have hz : (0 : ErrorSpace) ∈ S := by
    change amplitudePhase ell 0 = 0 ∧ ‖(0 : ErrorSpace)‖ ≤ d
    exact ⟨map_zero _, by simpa only [norm_zero] using hrad.1.le⟩
  obtain ⟨q, hq, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    (train_phase_ball_complete ell d) hm hk hz (edist_ne_top _ _)
  exact ⟨q, hq.1, hq.2, hq.2.trans hrad.2.1,
    train_contraction_fixedPoint_solves p P hT ell R M hR ε hε q hfix⟩

/-- A corrected physical packet. -/
def correctedPacket (p : ℝ) (P : ProfileData) (ε : ℝ)
    (q : ErrorSpace) (i : ℤ) (x : E3) : ℝ :=
  trainPacket p P ε i x + errorComponent p P ε q i x

/-- The total physical function obtained by summing the corrected train. -/
def assembledTrain (p : ℝ) (P : ProfileData) (ε : ℝ)
    (q : ErrorSpace) (x : E3) : ℝ :=
  trainSum p P ε x + errorSum p P ε q x

/-- The corrected packet series converges absolutely to the assembled train. -/
theorem corrected_train_summation (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) :
    LocallyNormallySummable (correctedPacket p P ε q) ∧
    (∀ x : E3, Summable (fun i : ℤ => |correctedPacket p P ε q i x|)) ∧
    (∀ x : E3, assembledTrain p P ε q x =
      ∑' i : ℤ, correctedPacket p P ε q i x) ∧
    Continuous (assembledTrain p P ε q) := by
  have hP := (train_local_summability p P hT ε hε).1
  have hE := error_local_summability p P hT ε hε q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K hK δ hδ
    obtain ⟨N, hN⟩ := hP K hK (δ / 2) (by positivity)
    obtain ⟨M, hM⟩ := hE K hK (δ / 2) (by positivity)
    refine ⟨max N M, ?_⟩
    intro t ht x hx
    have hNM : (N : ℤ) ≤ ((max N M : ℕ) : ℤ) := by exact_mod_cast le_max_left N M
    have hMM : (M : ℤ) ≤ ((max N M : ℕ) : ℤ) := by exact_mod_cast le_max_right N M
    have hN' (j : ℤ) (hj : j ∈ t) : (N : ℤ) < |j| := hNM.trans_lt (ht j hj)
    have hM' (j : ℤ) (hj : j ∈ t) : (M : ℤ) < |j| := hMM.trans_lt (ht j hj)
    calc
      (∑ j ∈ t, |correctedPacket p P ε q j x|) ≤
          ∑ j ∈ t, (|trainPacket p P ε j x| + |errorComponent p P ε q j x|) :=
        Finset.sum_le_sum (fun j _ => abs_add_le _ _)
      _ < δ := by
        rw [Finset.sum_add_distrib]
        linarith [hN t hN' x hx, hM t hM' x hx]
  · intro x
    obtain ⟨ha, _, hb⟩ := train_pointwise_summability p P hT ε hε q x
    exact (ha.add hb).of_norm_bounded (fun j => by
      simp only [Real.norm_eq_abs, abs_abs, correctedPacket]
      exact abs_add_le _ _)
  · intro x
    obtain ⟨ha, _, hb⟩ := train_pointwise_summability p P hT ε hε q x
    have ha' : Summable (fun j : ℤ => trainPacket p P ε j x) :=
      ha.of_norm_bounded (fun j => by rw [Real.norm_eq_abs])
    have hb' : Summable (fun j : ℤ => errorComponent p P ε q j x) :=
      hb.of_norm_bounded (fun j => by rw [Real.norm_eq_abs])
    unfold assembledTrain trainSum errorSum correctedPacket
    exact (ha'.tsum_add hb').symm
  · exact (train_sums_continuous p P hT ε hε q).1.add
      (train_sums_continuous p P hT ε hε q).2.2

/-- Every corrected packet of a fixed correction is an allocated positive potential. -/
theorem corrected_packet_potential (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (hq : trainNonlinearMap p P hT ε hε q = q)
    (i : ℤ) (x : E3) :
    correctedPacket p P ε q (i - 1) x =
      shiftedNewton (fun y =>
        trainPartition p P ε i y * (max 0 (assembledTrain p P ε q y)) ^ p) x ∧
    0 ≤ correctedPacket p P ε q (i - 1) x := by
  have h := train_nonlinear_physical_identity p P hT ε hε q i x
  rw [hq] at h
  have heq : correctedPacket p P ε q (i - 1) x =
      shiftedNewton (fun y =>
        trainPartition p P ε i y * (max 0 (assembledTrain p P ε q y)) ^ p) x := by
    unfold correctedPacket assembledTrain
    rw [h]
    abel
  refine ⟨heq, ?_⟩
  rw [heq]
  unfold shiftedNewton newton
  apply integral_nonneg
  intro y
  exact mul_nonneg (kernel_nonneg _)
    (mul_nonneg ((train_partition_properties p P hT ε hε).2.1 i y).le
      (Real.rpow_nonneg (le_max_left _ _) _))

/-- The zeroth corrected packet gives a strictly positive global lower bound. -/
theorem corrected_train_positive (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (hq : trainNonlinearMap p P hT ε hε q = q)
    (hsmall : ‖q‖ ≤ trainAmplitude p 0 / 4) (x : E3) :
    (3 * trainAmplitude p 0 / 4) * trainCore p P ε 0 x ≤
      correctedPacket p P ε q 0 x ∧
    correctedPacket p P ε q 0 x ≤ assembledTrain p P ε q x ∧
    0 < assembledTrain p P ε q x := by
  have hcore := counterexample_core_pos p P hT ε hε.1 0 x
  have hw : trainWeight p P 0 = 1 := by simp [trainWeight]
  have herror := error_component_bound p P hT ε hε.1 q 0 x
  rw [hw, mul_one] at herror
  have hlower : - (‖q‖ * trainCore p P ε 0 x) ≤ errorComponent p P ε q 0 x :=
    (abs_le.mp herror).1
  have hmul := mul_le_mul_of_nonneg_right hsmall hcore.le
  have h0 : (3 * trainAmplitude p 0 / 4) * trainCore p P ε 0 x ≤
      correctedPacket p P ε q 0 x := by
    unfold correctedPacket trainPacket
    nlinarith only [hlower, hmul]
  have hn (j : ℤ) : 0 ≤ correctedPacket p P ε q j x := by
    have h := (corrected_packet_potential p P hT ε hε q hq (j + 1) x).2
    simpa only [add_sub_cancel_right] using h
  have hsum := (corrected_train_summation p P hT ε hε q).2
  have hs : Summable (fun j : ℤ => correctedPacket p P ε q j x) :=
    (hsum.1 x).of_norm_bounded (fun j => by rw [Real.norm_eq_abs])
  have hle : correctedPacket p P ε q 0 x ≤ assembledTrain p P ε q x := by
    rw [hsum.2.1 x]
    exact hs.le_tsum 0 (fun j _ => hn j)
  have hp : 0 < (3 * trainAmplitude p 0 / 4) * trainCore p P ε 0 x :=
    mul_pos (by linarith [(counterexample_amplitude_zero_bounds p).1]) hcore
  exact ⟨h0, hle, hp.trans_le (h0.trans hle)⟩

/-- Every bounded correction has a uniform finite pth-power mass estimate. -/
theorem assembled_train_mass_bound (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ q : ErrorSpace, ‖q‖ ≤ 1 →
        Integrable (fun x => |assembledTrain p P ε q x| ^ p) ∧
        (∫ x, |assembledTrain p P ε q x| ^ p) ≤ C * ε ^ beta p := by
  obtain ⟨C, hC, hLp⟩ := train_lp_bound p P hT
  have hp : 0 < p := by linarith [hT.1.1]
  refine ⟨(2 : ℝ) ^ p * (2 * C ^ p), by positivity, ?_⟩
  intro ε hε hε1 q hq
  let S := trainSum p P ε
  let E := trainEnvelope p P ε
  obtain ⟨hS, hE, hL⟩ := hLp ε hε hε1
  have hnon (y : E3) := counterexample_sums_nonneg p P hT ε hε y
  have hmajor (y : E3) : |assembledTrain p P ε q y| ^ p ≤
      (2 : ℝ) ^ p * (|S y| ^ p + |E y| ^ p) := by
    have he := error_sum_bound p P hT ε ⟨hε, hε1⟩ q y
    have he' : |errorSum p P ε q y| ≤ E y := he.trans
      ((mul_le_mul_of_nonneg_right hq (hnon y).2).trans_eq (one_mul _))
    have ha : |assembledTrain p P ε q y| ≤ S y + E y := by
      unfold assembledTrain
      calc
        _ ≤ |S y| + |errorSum p P ε q y| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_of_nonneg (hnon y).1]
          exact add_le_add (le_refl (S y)) he'
    calc
      _ ≤ (S y + E y) ^ p := Real.rpow_le_rpow (abs_nonneg _) ha hp.le
      _ ≤ _ := by
        rw [abs_of_nonneg (hnon y).1, abs_of_nonneg (hnon y).2]
        exact counterexample_rpow_add_le _ _ _ (hnon y).1 (hnon y).2 hp.le
  have hcont := (corrected_train_summation p P hT ε ⟨hε, hε1⟩ q).2.2.2
  have hm : Integrable (fun y => (2 : ℝ) ^ p * (|S y| ^ p + |E y| ^ p)) :=
    (hS.add hE).const_mul _
  have hint : Integrable (fun y => |assembledTrain p P ε q y| ^ p) := by
    apply hm.mono' (hcont.abs.rpow_const (fun _ => Or.inr hp.le)).aestronglyMeasurable
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hmajor y
  have hLpnon (f : E3 → ℝ) : 0 ≤ trainLpNorm p f := by
    unfold trainLpNorm
    exact Real.rpow_nonneg (integral_nonneg (fun y => Real.rpow_nonneg (abs_nonneg _) _)) _
  have hLpPower (f : E3 → ℝ) :
      trainLpNorm p f ^ p = ∫ y, |f y| ^ p := by
    unfold trainLpNorm
    rw [← Real.rpow_mul (integral_nonneg
      (fun y => Real.rpow_nonneg (abs_nonneg _) _))]
    rw [one_div_mul_cancel hp.ne', Real.rpow_one]
  have hSle : trainLpNorm p S ≤ C * ε ^ (beta p / p) := by
    exact (le_add_of_nonneg_right (hLpnon E)).trans hL
  have hEle : trainLpNorm p E ≤ C * ε ^ (beta p / p) := by
    exact (le_add_of_nonneg_left (hLpnon S)).trans hL
  have hpow : (C * ε ^ (beta p / p)) ^ p = C ^ p * ε ^ beta p := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
    rw [div_mul_cancel₀ (beta p) hp.ne']
  have hSmass : (∫ y, |S y| ^ p) ≤ C ^ p * ε ^ beta p := by
    rw [← hLpPower, ← hpow]
    exact Real.rpow_le_rpow (hLpnon S) hSle hp.le
  have hEmass : (∫ y, |E y| ^ p) ≤ C ^ p * ε ^ beta p := by
    rw [← hLpPower, ← hpow]
    exact Real.rpow_le_rpow (hLpnon E) hEle hp.le
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ y, (2 : ℝ) ^ p * (|S y| ^ p + |E y| ^ p) :=
      integral_mono hint hm hmajor
    _ = (2 : ℝ) ^ p * ((∫ y, |S y| ^ p) + (∫ y, |E y| ^ p)) := by
      rw [integral_const_mul, integral_add hS hE]
    _ ≤ (2 : ℝ) ^ p * (C ^ p * ε ^ beta p + C ^ p * ε ^ beta p) :=
      mul_le_mul_of_nonneg_left (add_le_add hSmass hEmass) (by positivity)
    _ = _ := by ring

/-- Summing nonnegative allocations gives the exact shifted potential equation. -/
theorem assembled_train_potential (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (hq : trainNonlinearMap p P hT ε hε q = q)
    (hsmall : ‖q‖ ≤ trainAmplitude p 0 / 4) (x : E3) :
    assembledTrain p P ε q x =
      shiftedNewton (fun y => assembledTrain p P ε q y ^ p) x := by
  let u := assembledTrain p P ε q
  have hp : 0 ≤ p := by linarith [hT.1.1]
  have hu (y : E3) : 0 < u y :=
    (corrected_train_positive p P hT ε hε q hq hsmall y).2.2
  have huc := (corrected_train_summation p P hT ε hε q).2.2.2
  have hq1 : ‖q‖ ≤ 1 := by linarith [(counterexample_amplitude_zero_bounds p).2]
  obtain ⟨_, _, hmass⟩ := assembled_train_mass_bound p P hT
  have hint : Integrable (fun y => u y ^ p) := by
    have h := (hmass ε hε.1 hε.2 q hq1).1
    change Integrable (fun y => |u y| ^ p) at h
    have habs (y : E3) : |u y| = u y := abs_of_pos (hu y)
    simpa only [habs] using h
  have hc : Continuous (fun y => u y ^ p) := huc.rpow_const (fun _ => Or.inr hp)
  let f : ℤ → E3 → ℝ := fun j y => trainPartition p P ε (j + 1) y * u y ^ p
  let F : ℤ → E3 → ℝ := fun j y => kernel (x + shift - y) * f j y
  have hpart := train_partition_properties p P hT ε hε
  have hfc (j : ℤ) : Continuous (f j) := (hpart.1 (j + 1)).mul hc
  have hfi (j : ℤ) : Integrable (f j) := by
    apply hint.mono' (hfc j).aestronglyMeasurable
    filter_upwards [] with y
    have hn := Real.rpow_nonneg (hu y).le p
    change ‖trainPartition p P ε (j + 1) y * u y ^ p‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpart.2.1 (j + 1) y).le hn)]
    exact (mul_le_mul_of_nonneg_right
      (counterexample_partition_le_one p P hT ε hε (j + 1) y) hn).trans_eq (one_mul _)
  have hFi (j : ℤ) : Integrable (F j) :=
    (newton_integrable (hfc j) (hfi j) (x + shift)).1
  have hFn (j : ℤ) (y : E3) : 0 ≤ F j y := by
    exact mul_nonneg (kernel_nonneg _) (mul_nonneg
      (hpart.2.1 (j + 1) y).le (Real.rpow_nonneg (hu y).le p))
  have he (j : ℤ) : correctedPacket p P ε q j x = ∫ y, F j y := by
    have h := (corrected_packet_potential p P hT ε hε q hq (j + 1) x).1
    rw [add_sub_cancel_right] at h
    change correctedPacket p P ε q j x =
      shiftedNewton (fun y => trainPartition p P ε (j + 1) y * (max 0 (u y)) ^ p) x at h
    have hmax (y : E3) : max 0 (u y) = u y := max_eq_right (hu y).le
    simpa only [hmax, shiftedNewton, newton, F, f] using h
  have hnorm (j : ℤ) : (∫ y, ‖F j y‖) = correctedPacket p P ε q j x := by
    rw [he j]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by
      change ‖F j y‖ = F j y
      rw [Real.norm_eq_abs, abs_of_nonneg (hFn j y)])
  have hs := corrected_train_summation p P hT ε hε q
  have hsum : Summable (fun j : ℤ => ∫ y, ‖F j y‖) := by
    simp_rw [hnorm]
    exact (hs.2.1 x).of_norm_bounded (fun j => by rw [Real.norm_eq_abs])
  let e : ℤ ≃ ℤ :=
    { toFun := fun j => j + 1
      invFun := fun j => j - 1
      left_inv := fun j => add_sub_cancel_right j 1
      right_inv := fun j => sub_add_cancel j 1 }
  have hpoint (y : E3) : (∑' j : ℤ, F j y) = kernel (x + shift - y) * u y ^ p := by
    have hshift : (∑' j : ℤ, trainPartition p P ε (j + 1) y) = 1 := by
      calc
        _ = ∑' j : ℤ, trainPartition p P ε j y := e.tsum_eq _
        _ = 1 := hpart.2.2.2 y
    change (∑' j : ℤ, kernel (x + shift - y) *
      (trainPartition p P ε (j + 1) y * u y ^ p)) = _
    rw [tsum_mul_left, tsum_mul_right, hshift, one_mul]
  calc
    assembledTrain p P ε q x = ∑' j : ℤ, correctedPacket p P ε q j x := hs.2.2.1 x
    _ = ∑' j : ℤ, ∫ y, F j y := by simp_rw [he]
    _ = ∫ y, (∑' j : ℤ, F j y) := integral_tsum_of_summable_integral_norm hFi hsum
    _ = shiftedNewton (fun y => assembledTrain p P ε q y ^ p) x := by
      unfold shiftedNewton newton
      simp_rw [hpoint, u]

/-- The assembled positive solution is unbounded along its forward packet centers. -/
theorem assembled_train_unbounded (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (q : ErrorSpace) (hq : trainNonlinearMap p P hT ε hε q = q)
    (hsmall : ‖q‖ ≤ trainAmplitude p 0 / 4) :
    Filter.Tendsto
      (fun j : ℕ => assembledTrain p P ε q (trainCenter (j : ℤ)))
      Filter.atTop Filter.atTop := by
  have hp : 1 < p := by linarith [hT.1.1]
  have ha0 := (counterexample_amplitude_zero_bounds p).1
  have hα : 0 < alpha p := by linarith [(train_exponent_bounds p P hT).1]
  have hr := hT.2.2.ratio_pos
  have hη0 : 0 < trainEta p P := Real.rpow_pos_of_pos hr _
  have hη1 := (train_eta_bounds p P hT).2
  have hAmp (j : ℕ) : trainAmplitude p 0 ≤ trainAmplitude p (j : ℤ) := by
    rw [show trainAmplitude p 0 = Real.exp (-1) by simp [trainAmplitude]]
    unfold trainAmplitude
    rw [zpow_neg, zpow_natCast, Real.exp_le_exp]
    have hj : 1 ≤ p ^ j := one_le_pow₀ hp.le
    have h := (inv_le_one₀ (by positivity : 0 < p ^ j)).mpr hj
    linarith
  have hWeight (j : ℕ) : trainWeight p P (j : ℤ) ≤ 1 := by
    have hj : 0 ≤ (j : ℤ) := by positivity
    simp only [trainWeight, if_pos hj, zpow_natCast]
    exact pow_le_one₀ hη0.le hη1.le
  have hscale (j : ℕ) : trainScale P ε (j : ℤ) ^ (-alpha p) =
      ε ^ (-alpha p) * (P.ratio ^ alpha p) ^ j := by
    unfold trainScale
    rw [← Real.rpow_intCast P.ratio (-(j : ℤ)), Int.cast_neg, Int.cast_natCast,
      Real.mul_rpow hε.1.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
      ← Real.rpow_natCast (P.ratio ^ alpha p) j, ← Real.rpow_mul hr.le]
    rw [show -(j : ℝ) * -alpha p = alpha p * (j : ℝ) by ring]
  have hcore (j : ℕ) : trainCore p P ε (j : ℤ) (trainCenter (j : ℤ)) =
      ε ^ (-alpha p) * (P.ratio ^ alpha p) ^ j * profileValue P 0 := by
    simp only [trainCore, trainNormalize, sub_self, smul_zero, hscale]
  let c := (3 * trainAmplitude p 0 / 4) * ε ^ (-alpha p) * profileValue P 0
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hε.1 _))
      (hT.2.2.positive 0)
  have hlower (j : ℕ) : c * (P.ratio ^ alpha p) ^ j ≤
      assembledTrain p P ε q (trainCenter (j : ℤ)) := by
    let i : ℤ := j
    let x := trainCenter i
    have hpos := counterexample_core_pos p P hT ε hε.1 i x
    have hw : ‖q‖ * trainWeight p P i ≤ trainAmplitude p 0 / 4 :=
      ((mul_le_mul_of_nonneg_left (hWeight j) (norm_nonneg q)).trans_eq
        (mul_one _)).trans hsmall
    have he := (abs_le.mp (error_component_bound p P hT ε hε.1 q i x)).1
    have hm := mul_le_mul_of_nonneg_right hw hpos.le
    have ha := mul_le_mul_of_nonneg_right (hAmp j) hpos.le
    have hl : (3 * trainAmplitude p 0 / 4) * trainCore p P ε i x ≤
        correctedPacket p P ε q i x := by
      unfold correctedPacket trainPacket
      linarith only [he, hm, ha]
    have hnon (k : ℤ) : 0 ≤ correctedPacket p P ε q k x := by
      have h := (corrected_packet_potential p P hT ε hε q hq (k + 1) x).2
      simpa only [add_sub_cancel_right] using h
    have hs := corrected_train_summation p P hT ε hε q
    have hsum : Summable (fun k : ℤ => correctedPacket p P ε q k x) :=
      (hs.2.1 x).of_norm_bounded (fun k => by rw [Real.norm_eq_abs])
    have hle : correctedPacket p P ε q i x ≤ assembledTrain p P ε q x := by
      rw [hs.2.2.1 x]
      exact hsum.le_tsum i (fun k _ => hnon k)
    calc
      _ = (3 * trainAmplitude p 0 / 4) * trainCore p P ε i x := by
        change _ = (3 * trainAmplitude p 0 / 4) *
          trainCore p P ε (j : ℤ) (trainCenter (j : ℤ))
        rw [hcore j]
        dsimp [c]
        ring
      _ ≤ _ := hl.trans hle
  have hpow : Filter.Tendsto (fun j : ℕ => (P.ratio ^ alpha p) ^ j)
      Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hT.2.1.1 hα)
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [Filter.tendsto_atTop.1 hpow (b / c)] with j hj
  exact ((div_le_iff₀ hc).mp hj).trans (by rw [mul_comm]; exact hlower j)

/-- Admissible profile and core data yield a positive shifted-potential solution. -/
theorem exists_train_potential (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) :
    ∃ u : E3 → ℝ, Continuous u ∧ (∀ x : E3, 0 < u x) ∧
      Integrable (fun x => u x ^ p) ∧
      ∀ x : E3, u x = shiftedNewton (fun y => u y ^ p) x := by
  obtain ⟨R, hR⟩ := train_bilateral_inverse p P hT ell K hK
  let M := trainInverseBound p P ell K
  have hM : 1 ≤ M := train_inverse_bound_ge_one p P hT ell K hK
  obtain ⟨C, hC, hB⟩ := exists_train_bounds p P hT
  let ε := trainScaleThreshold p M C
  have hs := train_smallness_positive p M C hM hC
  have hε : 0 < ε ∧ ε ≤ 1 := ⟨hs.2.2.1, hs.2.2.2⟩
  obtain ⟨q, _, _, hqsmall, hq⟩ :=
    exists_train_fixed_point p P hT ell R M C hM hC hR hB ε hε le_rfl
  have hpos (x : E3) : 0 < assembledTrain p P ε q x :=
    (corrected_train_positive p P hT ε hε q hq hqsmall x).2.2
  have hq1 : ‖q‖ ≤ 1 := by
    linarith [(counterexample_amplitude_zero_bounds p).2]
  obtain ⟨_, _, hmass⟩ := assembled_train_mass_bound p P hT
  have hint := (hmass ε hε.1 hε.2 q hq1).1
  have habs : (fun x : E3 => |assembledTrain p P ε q x| ^ p) =
      (fun x : E3 => assembledTrain p P ε q x ^ p) := by
    funext x
    rw [abs_of_pos (hpos x)]
  rw [habs] at hint
  exact ⟨assembledTrain p P ε q, (corrected_train_summation p P hT ε hε q).2.2.2,
    hpos, hint, assembled_train_potential p P hT ε hε q hq hqsmall⟩

/-- Admissible profile and core data give a classical shifted Lane–Emden solution. -/
theorem classical_solution_from_train (p : ℝ) (P : ProfileData)
    (hT : TrainAdmissible p P) (ell : Core →L[ℝ] ℝ) (K : ℝ)
    (hK : IsCoreSplitting p P hT.2.2 ell K) :
    ∃ u : E3 → ℝ, ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧
      Integrable (fun x => u x ^ p) ∧
        ∀ x, -(Laplacian.laplacian u x) = u (x + shift) ^ p := by
  obtain ⟨u, hu, hpos, hint, heq⟩ := exists_train_potential p P hT ell K hK
  have hp : 1 < p := by linarith [hT.1.1]
  obtain ⟨hC2, hPDE⟩ := potential_solution_regular hp hu hpos hint heq
  exact ⟨u, hC2, hpos, hint, hPDE⟩

/-- A positive subcritical classical solution exists in Euclidean dimension three. -/
theorem counterexample :
    ∃ p : ℝ, (9 / 2 : ℝ) < p ∧ p < 5 ∧
      ∃ u : E3 → ℝ, ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧
        Integrable (fun x => u x ^ p) ∧
          ∀ x, -(Laplacian.laplacian u x) = u (x + shift) ^ p := by
  obtain ⟨p, P, hT, ell, K, hK⟩ := exists_admissible_train_data
  exact ⟨p, hT.1.1, hT.1.2, classical_solution_from_train p P hT ell K hK⟩

/-- The same counterexample is expressed using the published coordinate Laplacian. -/
theorem counterexample_coordinates :
    ∃ p : ℝ, (9 / 2 : ℝ) < p ∧ p < 5 ∧
      ∃ u : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧
        ∀ x, -(OpenProblems.QEDE109.laplacian u x) = u (x + piShift) ^ p := by
  obtain ⟨p, hp, hp5, u, hu, hpos, _, heq⟩ := counterexample
  exact ⟨p, hp, hp5, toPi u, solution_transport hu hpos heq⟩

/-- A dimension three witness negates the universal shifted nonexistence claim. -/
theorem not_claim : ¬ OpenProblems.QEDE109.Claim := by
  intro hclaim
  obtain ⟨p, hpLower, hpUpper, u, hu, hpos, heq⟩ := counterexample_coordinates
  have hpOne : 1 < p :=
    lt_trans (by norm_num : (1 : ℝ) < 9 / 2) hpLower
  have hpCritical : p < ((3 : ℝ) + 2) / ((3 : ℝ) - 2) := by
    norm_num
    exact hpUpper
  have he : piShift ≠ 0 := by
    intro hz
    have hzero := congrFun hz (0 : Fin 3)
    simp [piShift] at hzero
  exact hclaim 3 (by decide) p hpOne hpCritical piShift he ⟨u, hu, hpos, heq⟩

end QED.E109
end

end

/-- QED-E109 is false: a positive solution exists in dimension three. -/
theorem solution : ¬ OpenProblems.QEDE109.Claim := QED.E109.not_claim
