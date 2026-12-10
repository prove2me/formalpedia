-- Prove2me | Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
-- name    : EulerChunk3641_008c
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T05:47:34.92513+00:00
-- url     : https://prove2.me/theorems/cd852169-c399-5e2c-96db-6a30ad785684
-- title:
--   Euler blowup chunk 008c (#3641)
-- statement:
--   Chunk 008c of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2).
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_23.hex_26.Def_EulerChunk3641_005
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.ContinuousMap.Algebra

import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_be.hex_b0.Def_EulerChunk3641_008b
section EulerChunkUnit

/-!
# The genuine transverse Gram inverse

The inverse of `Q*Q`, for `Q = F R⊥`, is constructed from the lower frame
bound.  Its inverse identities and derivative follow from the already proved
coercive operator inverse, not from an assumed matrix inverse.
-/

noncomputable section

namespace EulerTransverseGramInverse

open InnerProductSpace ContinuousLinearMap EulerCoerciveProjection EulerInverseRegularity

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Taking an adjoint is an actual bounded real-linear map. -/
def realAdjoint : (U →L[ℝ] E) →L[ℝ] (E →L[ℝ] U) :=
  ({ toFun := fun Q => Q.adjoint
     map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
     map_smul' := fun a A => by simp } :
      (U →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] U)).mkContinuous 1
    (fun Q => by
      change ‖Q.adjoint‖ ≤ (1 : ℝ) * ‖Q‖
      rw [LinearIsometryEquiv.norm_map, one_mul])

/-- The transverse Gram matrix as a genuine bounded operator. -/
def gram (Q : U →L[ℝ] E) : U →L[ℝ] U := Q.adjoint.comp Q

/-- The Gram quadratic form is precisely the squared physical-frame norm. -/
theorem gram_inner (Q : U →L[ℝ] E) (x : U) :
    ⟪gram Q x, x⟫_ℝ = ‖Q x‖ ^ 2 := by
  simp only [gram, comp_apply, adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- A lower frame bound is a coercivity bound for the actual Gram matrix. -/
theorem gram_coercive (Q : U →L[ℝ] E) (c : ℝ)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) (x : U) :
    c * ‖x‖ ^ 2 ≤ ⟪gram Q x, x⟫_ℝ := by
  rw [gram_inner]
  exact hQ x

/-- The Gram inverse is constructed by the actual coercive solver. -/
def gramInverse (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) : U →L[ℝ] U :=
  coerciveInverse (gram Q) c hc (gram_coercive Q c hQ)

/-- The constructed Gram inverse is a right inverse. -/
theorem gram_inverse_apply (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) (x : U) :
    gram Q (gramInverse Q c hc hQ x) = x :=
  operator_inverse_apply (gram Q) c hc (gram_coercive Q c hQ) x

/-- The constructed Gram inverse is a left inverse. -/
theorem inverse_gram_apply (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) (x : U) :
    gramInverse Q c hc hQ (gram Q x) = x :=
  inverse_operator_apply (gram Q) c hc (gram_coercive Q c hQ) x

/-- The inverse norm retains the quantitative lower frame bound. -/
theorem gramInverse_norm (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) :
    ‖gramInverse Q c hc hQ‖ ≤ c⁻¹ :=
  coerciveInverse_norm_le (gram Q) c hc (gram_coercive Q c hQ)

/-- A canonical bounded left inverse for the physical transverse frame. -/
def frameLeftInverse (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) : E →L[ℝ] U :=
  (gramInverse Q c hc hQ).comp Q.adjoint

/-- The canonical left inverse recovers every transverse coordinate. -/
theorem frameLeftInverse_apply (Q : U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ x, c * ‖x‖ ^ 2 ≤ ‖Q x‖ ^ 2) (x : U) :
    frameLeftInverse Q c hc hQ (Q x) = x :=
  inverse_gram_apply Q c hc hQ x

/-- Differentiating the actual adjoint commutes with the real derivative. -/
theorem hasDerivAt_adjoint (Q : ℝ → U →L[ℝ] E) (Q₁ : U →L[ℝ] E) (t : ℝ)
    (hQ : HasDerivAt Q Q₁ t) :
    HasDerivAt (fun s => (Q s).adjoint) Q₁.adjoint t := by
  exact ((realAdjoint (U := U) (E := E)).hasFDerivAt).comp_hasDerivAt t hQ

/-- The Gram derivative is the literal product rule. -/
theorem hasDerivAt_gram (Q : ℝ → U →L[ℝ] E) (Q₁ : U →L[ℝ] E) (t : ℝ)
    (hQ : HasDerivAt Q Q₁ t) :
    HasDerivAt (fun s => gram (Q s))
      (Q₁.adjoint.comp (Q t) + (Q t).adjoint.comp Q₁) t :=
  (hasDerivAt_adjoint Q Q₁ t hQ).clm_comp hQ

/-- The constructed Gram inverse has the actual inverse derivative. -/
theorem hasDerivAt_gramInverse (Q : ℝ → U →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hQ : ∀ s x, c * ‖x‖ ^ 2 ≤ ‖Q s x‖ ^ 2)
    (Q₁ : U →L[ℝ] E) (t : ℝ) (hd : HasDerivAt Q Q₁ t) :
    HasDerivAt (fun s => gramInverse (Q s) c hc (hQ s))
      (-(gramInverse (Q t) c hc (hQ t)).comp
        ((Q₁.adjoint.comp (Q t) + (Q t).adjoint.comp Q₁).comp
          (gramInverse (Q t) c hc (hQ t)))) t :=
  hasDerivAt_coerciveInverse (fun s => gram (Q s)) c hc
    (fun s => gram_coercive (Q s) c (hQ s)) t _ (hasDerivAt_gram Q Q₁ t hd)

open MeasureTheory Set EulerTimeLp EulerVolterraConvolution

/-- The adjoint of a continuous coefficient path is a continuous coefficient path. -/
def adjointPath (T : ℝ) (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    C(Icc (0 : ℝ) T, E →L[ℝ] U) :=
  ⟨fun t => (Q t).adjoint, (realAdjoint (U := U) (E := E)).continuous.comp Q.continuous⟩

/-- The actual Bochner multiplier adjoint is pointwise transposition of the coefficient. -/
theorem timeMultiplier_adjoint (T : ℝ) (hT : 0 ≤ T)
    (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E)) :
    (timeMultiplier T hT Q).adjoint = timeMultiplier T hT (adjointPath T Q) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeMultiplier_ae T hT Q v,
    timeMultiplier_ae T hT (adjointPath T Q) u] with t hQ hQT
  rw [hQ, hQT]
  exact (adjoint_inner_left (Q (projIcc 0 T hT t)) (v t) (u t)).symm

end EulerTransverseGramInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Factorial bounds for genuine operator-valued derivatives

These estimates use actual iterated Fréchet derivatives and bounded linear or
bilinear maps. They transfer coefficient bounds to the time multipliers,
transported variational forms, and right sides of the constructed inverses.
-/

noncomputable section

open scoped ContDiff

namespace EulerOperatorGevreyCalculus

open ContinuousLinearMap EulerGevrey EulerTransverseGramInverse

/-- Enlarging the radius enlarges the factorial majorant. -/
theorem majorant_radius_mono (R S : ℝ) (hR : 0 ≤ R) (hRS : R ≤ S) (d n : ℕ) :
    majorant R d n ≤ majorant S d n := by
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hRS (n+d)) (sq_nonneg _)

section Normed

variable {P E F G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A constant field satisfies the order-zero multiplier bound. -/
theorem const_bound (v : E) (R C : ℝ) (hR : 0 ≤ R) (hv : ‖v‖ ≤ C)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun _ : P => v) x‖ ≤ C * majorant R 0 n := by
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero, majorant, Nat.add_zero,
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using hv
  | succ n =>
    rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact mul_nonneg ((norm_nonneg v).trans hv) (majorant_nonneg R hR 0 (n+1))

/-- Bounded linear maps preserve every factorial shift. -/
theorem linear_bound (L : E →L[ℝ] F) (f : P → E) (hf : ContDiff ℝ ∞ f)
    (R A : ℝ) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ A * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => L (f y)) x‖ ≤ (‖L‖*A) * majorant R d n := by
  exact (L.norm_iteratedFDeriv_comp_left hf.contDiffAt ENat.LEInfty.out).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg L))

/-- A linear contraction does not enlarge a factorial multiplier constant. -/
theorem contraction_bound (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (f : P → E) (hf : ContDiff ℝ ∞ f)
    (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ A * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => L (f y)) x‖ ≤ A * majorant R d n := by
  apply (linear_bound L f hf R A d hb n x).trans
  exact mul_le_mul_of_nonneg_right
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hA)
    (majorant_nonneg R hR d n)

/-- The shifted product bound for any bilinear contraction. -/
theorem bilinear_bound (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1)
    (f : P → E) (g : P → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (R A C : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hC : 0 ≤ C) (d e : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ A * majorant R d n)
    (hc : ∀ n x, ‖iteratedFDeriv ℝ n g x‖ ≤ C * majorant R e n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => B (f y) (g y)) x‖ ≤
      (3*A*C) * majorant R (d+e) n := by
  have hp := sequence_product_majorant R A C hR hA hC d e
    (fun k => ‖iteratedFDeriv ℝ k f x‖) (fun k => ‖iteratedFDeriv ℝ k g x‖)
    (fun k => by simpa only [abs_norm] using hb k x)
    (fun k => by simpa only [abs_norm] using hc k x) n
  exact (B.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg x ENat.LEInfty.out hB).trans
    ((le_abs_self _).trans (by simpa using hp))

/-- Actual operator application has the shifted factorial product bound. -/
theorem clm_apply_bound (A : P → E →L[ℝ] F) (u : P → E)
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (d e : ℕ)
    (hcoeff : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R d n)
    (hfield : ∀ n x, ‖iteratedFDeriv ℝ n u x‖ ≤ D * majorant R e n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => A y (u y)) x‖ ≤
      (3*C*D) * majorant R (d+e) n :=
  bilinear_bound (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) norm_id_le
    A u hA hu R C D hR hC hD d e hcoeff hfield n x

/-- Composition of actual parameterized operators has the same product bound. -/
theorem clm_comp_bound (A : P → F →L[ℝ] G) (B : P → E →L[ℝ] F)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (d e : ℕ)
    (hcoeff : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R d n)
    (hfield : ∀ n x, ‖iteratedFDeriv ℝ n B x‖ ≤ D * majorant R e n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => (A y).comp (B y)) x‖ ≤
      (3*C*D) * majorant R (d+e) n :=
  bilinear_bound (ContinuousLinearMap.compL ℝ E F G) (norm_compL_le ℝ E F G)
    A B hA hB R C D hR hC hD d e hcoeff hfield n x

/-- Adding actual jets adds the multiplier constants. -/
theorem add_bound (f g : P → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (R A B : ℝ) (d : ℕ)
    (ha : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ A * majorant R d n)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n g x‖ ≤ B * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => f y + g y) x‖ ≤ (A+B) * majorant R d n := by
  rw [fun_iteratedFDeriv_add_apply (hf.contDiffAt.of_le ENat.LEInfty.out) (hg.contDiffAt.of_le ENat.LEInfty.out)]
  exact (norm_add_le _ _).trans (by simpa only [add_mul] using add_le_add (ha n x) (hb n x))

/-- Subtracting actual jets adds the multiplier constants. -/
theorem sub_bound (f g : P → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (R A B : ℝ) (d : ℕ)
    (ha : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ A * majorant R d n)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n g x‖ ≤ B * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => f y - g y) x‖ ≤ (A+B) * majorant R d n := by
  change ‖iteratedFDeriv ℝ n (f-g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le ENat.LEInfty.out) (hg.contDiffAt.of_le ENat.LEInfty.out)]
  exact (norm_sub_le _ _).trans (by simpa only [add_mul] using add_le_add (ha n x) (hb n x))

/-- Composition with a fixed operator on the right costs its operator norm. -/
theorem clm_comp_const_right_bound (A : P → F →L[ℝ] G) (B : E →L[ℝ] F)
    (hA : ContDiff ℝ ∞ A) (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => (A y).comp B) x‖ ≤ (‖B‖*C) * majorant R d n := by
  let L : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) := (compL ℝ E F G).flip B
  have hL : ‖L‖ ≤ ‖B‖ := by
    apply opNorm_le_bound _ (norm_nonneg B)
    intro a
    exact (opNorm_comp_le a B).trans_eq (mul_comm _ _)
  exact (linear_bound L A hA R C d hb n x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hC) (majorant_nonneg R hR d n))

/-- Composition with a fixed operator on the left costs its operator norm. -/
theorem clm_comp_const_left_bound (A : F →L[ℝ] G) (B : P → E →L[ℝ] F)
    (hB : ContDiff ℝ ∞ B) (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n B x‖ ≤ C * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => A.comp (B y)) x‖ ≤ (‖A‖*C) * majorant R d n := by
  let L : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) := compL ℝ E F G A
  have hL : ‖L‖ ≤ ‖A‖ := by
    apply opNorm_le_bound _ (norm_nonneg A)
    intro b
    exact opNorm_comp_le A b
  exact (linear_bound L B hB R C d hb n x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hC) (majorant_nonneg R hR d n))

/-- Negating a field leaves all factorial bounds unchanged. -/
theorem neg_bound (f : P → E) (R C : ℝ) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => -f y) x‖ ≤ C * majorant R d n := by
  change ‖iteratedFDeriv ℝ n (-f) x‖ ≤ _
  simpa only [iteratedFDeriv_neg_apply, norm_neg] using hb n x

end Normed

section Hilbert

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Taking the actual Hilbert adjoint preserves the multiplier constant. -/
theorem adjoint_bound (A : P → U →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => (A y).adjoint) x‖ ≤ C * majorant R d n := by
  have hL : ‖realAdjoint (U := U) (E := E)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro a
    change ‖a.adjoint‖ ≤ 1 * ‖a‖
    simp only [LinearIsometryEquiv.norm_map, one_mul, le_refl]
  exact contraction_bound (P := P) (E := U →L[ℝ] E) (F := E →L[ℝ] U)
    (realAdjoint (U := U) (E := E)) hL A hA R C hR hC d hb n x

end Hilbert

end EulerOperatorGevreyCalculus
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual ordered parameter derivatives and their factorial word sums

The parameter estimates are stated for the genuine iterated Fréchet
derivative. Evaluation on an ordered family of directions gives the mixed
word derivative. Summing all words changes the radius by one fixed alphabet
factor, independent of the derivative order and factorial shift.
-/

noncomputable section

namespace EulerParameterWordGevrey

open Finset EulerGevrey

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The actual mixed differential evaluated on an ordered word of directions. -/
def wordDerivative (directions : ι → P) (f : P → E) {n : ℕ} (w : Fin n → ι) (x : P) : E :=
  iteratedFDeriv ℝ n f x (fun j => directions (w j))

/-- The sum of the actual norms over all ordered words. -/
def wordSum (directions : ι → P) (f : P → E) (n : ℕ) (x : P) : ℝ :=
  ∑ w : Fin n → ι, ‖wordDerivative directions f w x‖

omit [Fintype ι] in
/-- Unit directions do not enlarge the norm of the actual differential. -/
theorem wordDerivative_norm (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (f : P → E) {n : ℕ} (w : Fin n → ι) (x : P) :
    ‖wordDerivative directions f w x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  have hp : (∏ j : Fin n, ‖directions (w j)‖) ≤ 1 :=
    prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hd (w j))
  exact ((iteratedFDeriv ℝ n f x).le_opNorm (fun j => directions (w j))).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (norm_nonneg _))

/-- Summing the actual word norms costs precisely the number of words. -/
theorem wordSum_le (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (f : P → E) (n : ℕ) (x : P) :
    wordSum directions f n x ≤ (Fintype.card ι : ℝ)^n * ‖iteratedFDeriv ℝ n f x‖ := by
  have h := sum_le_sum (fun (w : Fin n → ι) (_ : w ∈ univ) => wordDerivative_norm directions hd f w x)
  simpa only [wordSum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow] using h

/-- The actual word sum has a factorial bound with one dimension-dependent radius enlargement. -/
theorem wordSum_gevrey (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (f : P → E) (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ C*majorant R d n)
    (n : ℕ) (x : P) :
    wordSum directions f n x ≤
      C * majorant (max 1 (Fintype.card ι : ℝ) * R) d n := by
  let m : ℝ := max 1 (Fintype.card ι : ℝ)
  have hm : 1 ≤ m := le_max_left _ _
  have hcard : (Fintype.card ι : ℝ) ≤ m := le_max_right _ _
  have hpow : (Fintype.card ι : ℝ)^n ≤ m^(n+d) :=
    (pow_le_pow_left₀ (by positivity) hcard n).trans
      (pow_le_pow_right₀ hm (Nat.le_add_right n d))
  have hM : 0 ≤ majorant R d n := majorant_nonneg R hR d n
  calc
    wordSum directions f n x ≤ (Fintype.card ι : ℝ)^n * ‖iteratedFDeriv ℝ n f x‖ :=
      wordSum_le directions hd f n x
    _ ≤ (Fintype.card ι : ℝ)^n * (C*majorant R d n) :=
      mul_le_mul_of_nonneg_left (hb n x) (by positivity)
    _ ≤ m^(n+d) * (C*majorant R d n) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg hC hM)
    _ = C*majorant (m*R) d n := by simp only [majorant, mul_pow]; ring

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual directional word calculus without changing radius

The word derivative and word sum are the existing ordered evaluations of
the genuine iterated Fréchet derivative. Fixed bounded maps commute with
every word and act boundedly on the same sum, without a dimension factor.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E F ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine derivative in one prescribed constant direction. -/
def directional (directions : ι → P) (f : P → E) (i : ι) : P → E :=
  fun x => fderiv ℝ f x (directions i)

theorem directional_contDiff (directions : ι → P) (f : P → E) (hf : ContDiff ℝ ∞ f) (i : ι) :
    ContDiff ℝ ∞ (directional directions f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem wordDerivative_zero (directions : ι → P) (f : P → E)
    (w : Fin 0 → ι) (x : P) : wordDerivative directions f w x = f x :=
  iteratedFDeriv_zero_apply _

/-- Every bounded linear map commutes with the actual ordered spatial derivative. -/
theorem wordDerivative_comp_clm (directions : ι → P) (L : E →L[ℝ] F)
    (f : P → E) (hf : ContDiff ℝ ∞ f) {n : ℕ} (w : Fin n → ι) (x : P) :
    wordDerivative directions (L ∘ f) w x = L (wordDerivative directions f w x) :=
  congrArg (fun D : P [×n]→L[ℝ] F => D (fun j => directions (w j)))
    (L.iteratedFDeriv_comp_left (x := x) hf.contDiffAt ENat.LEInfty.out)

theorem wordDerivative_add (directions : ι → P) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {n : ℕ} (w : Fin n → ι) (x : P) :
    wordDerivative directions (f+g) w x =
      wordDerivative directions f w x+wordDerivative directions g w x :=
  congrArg (fun D : P [×n]→L[ℝ] E => D (fun j => directions (w j)))
    (iteratedFDeriv_add_apply (x := x) (hf.contDiffAt.of_le ENat.LEInfty.out) (hg.contDiffAt.of_le ENat.LEInfty.out))

theorem wordDerivative_sub (directions : ι → P) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {n : ℕ} (w : Fin n → ι) (x : P) :
    wordDerivative directions (f-g) w x =
      wordDerivative directions f w x-wordDerivative directions g w x :=
  congrArg (fun D : P [×n]→L[ℝ] E => D (fun j => directions (w j)))
    (iteratedFDeriv_sub_apply (x := x) (hf.contDiffAt.of_le ENat.LEInfty.out) (hg.contDiffAt.of_le ENat.LEInfty.out))

/-- Removing the last word letter differentiates the function in that direction first. -/
theorem wordDerivative_snoc (directions : ι → P) (f : P → E) (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (w : Fin n → ι) (i : ι) (x : P) :
    wordDerivative directions f (Fin.snoc w i) x =
      wordDerivative directions (directional directions f i) w x := by
  change iteratedFDeriv ℝ (n+1) f x (directions ∘ Fin.snoc w i) = _
  rw [Fin.comp_snoc, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  exact (wordDerivative_comp_clm directions (ContinuousLinearMap.apply ℝ E (directions i))
    (fderiv ℝ f) (hf.fderiv_right (m := ∞) (by simp)) w x).symm

variable [Fintype ι]

theorem wordSum_zero (directions : ι → P) (f : P → E) (x : P) :
    wordSum directions f 0 x = ‖f x‖ := by
  simp only [wordSum, wordDerivative_zero, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, pow_zero, one_smul]

theorem wordSum_nonneg (directions : ι → P) (f : P → E) (n : ℕ) (x : P) :
    0 ≤ wordSum directions f n x := sum_nonneg (fun _ _ => norm_nonneg _)

/-- The genuine word sum decomposes as the sum of its first directional derivatives. -/
theorem wordSum_succ (directions : ι → P) (f : P → E) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : P) :
    wordSum directions f (n+1) x = ∑ i, wordSum directions (directional directions f i) n x := by
  calc
    _ = ∑ z : ι × (Fin n → ι), ‖wordDerivative directions (directional directions f z.1) z.2 x‖ :=
      Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n+1) => ι)).symm
        (fun w => ‖wordDerivative directions f w x‖)
        (fun z => ‖wordDerivative directions (directional directions f z.1) z.2 x‖)
        (fun w => by
          change ‖wordDerivative directions f w x‖ =
            ‖wordDerivative directions (directional directions f (w (Fin.last n))) (Fin.init w) x‖
          have h := wordDerivative_snoc directions f hf (Fin.init w) (w (Fin.last n)) x
          simpa only [Fin.snoc_init_self] using congrArg norm h)
    _ = _ := Fintype.sum_prod_type _

/-- A fixed bounded map preserves the radius and factorial shift in the actual word sum. -/
theorem wordSum_comp_clm_le (directions : ι → P) (L : E →L[ℝ] F)
    (f : P → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    wordSum directions (L ∘ f) n x ≤ ‖L‖*wordSum directions f n x := by
  unfold wordSum
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  rw [wordDerivative_comp_clm directions L f hf w x]
  exact L.le_opNorm _

theorem wordSum_add_le (directions : ι → P) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : P) :
    wordSum directions (f+g) n x ≤ wordSum directions f n x+wordSum directions g n x := by
  unfold wordSum
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [wordDerivative_add directions f g hf hg w x]
  exact norm_add_le _ _

theorem wordSum_sub_le (directions : ι → P) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : P) :
    wordSum directions (f-g) n x ≤ wordSum directions f n x+wordSum directions g n x := by
  unfold wordSum
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [wordDerivative_sub directions f g hf hg w x]
  exact norm_sub_le _ _

/-- Subtracting a frozen coefficient has no positive-order derivative. -/
theorem wordSum_sub_const_succ (directions : ι → P) (f : P → E)
    (hf : ContDiff ℝ ∞ f) (c : E) (n : ℕ) (x : P) :
    wordSum directions (f-fun _ => c) (n+1) x = wordSum directions f (n+1) x := by
  unfold wordSum wordDerivative
  rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le ENat.LEInfty.out) contDiffAt_const]
  simp only [iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine word-sum product estimates

The binomial convolution is proved directly for the sum over ordered
directional words. The forcing and solution word sums stay unchanged;
there is no dimension factor or enlargement of their radius.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset EulerJetProductBounds
open scoped ContDiff

variable {P E F G ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The ordinary product rule in a fixed direction, as an equality of actual functions. -/
theorem directional_bilinear (directions : ι → P) (B : E →L[ℝ] F →L[ℝ] G)
    (f : P → E) (g : P → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : ι) :
    directional directions (fun x => B (f x) (g x)) i =
      (fun x => B (f x) (directional directions g i x))+
      (fun x => B (directional directions f i x) (g x)) := by
  funext x
  dsimp only [directional]
  rw [B.fderiv_of_bilinear (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

variable [Fintype ι]

theorem sum_convolution_right (A : ℕ → ℝ) (B : ι → ℕ → ℝ) (n : ℕ) :
    (∑ i, leibnizConvolution A (B i) n) = leibnizConvolution A (fun k => ∑ i, B i k) n := by
  simp only [leibnizConvolution]
  rw [sum_comm]
  exact sum_congr rfl (fun k _ => (mul_sum ..).symm)

theorem sum_convolution_left (A : ι → ℕ → ℝ) (B : ℕ → ℝ) (n : ℕ) :
    (∑ i, leibnizConvolution (A i) B n) = leibnizConvolution (fun k => ∑ i, A i k) B n := by
  simp only [leibnizConvolution]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_mul, ← mul_sum]

/-- Sharp binomial convolution of the actual directional word sums. -/
theorem wordSum_bilinear_le (directions : ι → P) (B : E →L[ℝ] F →L[ℝ] G)
    (f : P → E) (g : P → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (x : P) :
    wordSum directions (fun y => B (f y) (g y)) n x ≤
      ‖B‖*leibnizConvolution (fun k => wordSum directions f k x)
        (fun k => wordSum directions g k x) n := by
  induction n generalizing f g with
  | zero =>
    simp only [wordSum_zero, leibnizConvolution, Nat.zero_add, sum_range_one,
      Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    exact ((B (f x)).le_opNorm (g x)).trans
      ((mul_le_mul_of_nonneg_right (B.le_opNorm (f x)) (norm_nonneg (g x))).trans_eq (mul_assoc _ _ _))
  | succ n ih =>
    have hp : ContDiff ℝ ∞ (fun y => B (f y) (g y)) := (B.contDiff.comp hf).clm_apply hg
    rw [wordSum_succ directions _ hp n x]
    have ht (i : ι) :
        wordSum directions (directional directions (fun y => B (f y) (g y)) i) n x ≤
          ‖B‖ * (leibnizConvolution (fun k => wordSum directions f k x)
            (fun k => wordSum directions (directional directions g i) k x) n +
          leibnizConvolution (fun k => wordSum directions (directional directions f i) k x)
            (fun k => wordSum directions g k x) n) := by
      rw [directional_bilinear directions B f g hf hg i]
      apply (wordSum_add_le directions _ _
        ((B.contDiff.comp hf).clm_apply (directional_contDiff directions g hg i))
        ((B.contDiff.comp (directional_contDiff directions f hf i)).clm_apply hg) n x).trans
      exact (add_le_add (ih f (directional directions g i) hf (directional_contDiff directions g hg i))
        (ih (directional directions f i) g (directional_contDiff directions f hf i) hg)).trans_eq
          (mul_add _ _ _).symm
    apply (sum_le_sum (fun i _ => ht i)).trans_eq
    rw [← mul_sum, sum_add_distrib, sum_convolution_right, sum_convolution_left]
    simp_rw [← wordSum_succ directions g hg, ← wordSum_succ directions f hf]
    rw [leibnizConvolution_succ]

/-- Operator application has product constant one in the actual word-sum norm. -/
theorem wordSum_clm_apply_le (directions : ι → P) (A : P → E →L[ℝ] F)
    (f : P → E) (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    wordSum directions (fun y => A y (f y)) n x ≤
      leibnizConvolution (fun k => wordSum directions A k x)
        (fun k => wordSum directions f k x) n := by
  let B : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := (ContinuousLinearMap.apply ℝ F).flip
  have hB : ‖B‖ ≤ 1 := by
    simp only [B, opNorm_flip, ContinuousLinearMap.apply]
    apply opNorm_le_bound _ zero_le_one
    intro z
    simp only [coe_id', id_eq, one_mul]
    rfl
  have h := wordSum_bilinear_le directions B A f hA hf n x
  exact h.trans ((mul_le_mul_of_nonneg_right hB
    (sum_nonneg (fun k _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (wordSum_nonneg directions A k x)) (wordSum_nonneg directions f (n-k) x)))).trans_eq (one_mul _))

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! Smoothness and exact concatenation of genuine directional word derivatives. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem wordDerivative_contDiff (directions : ι → P) (f : P → E)
    (hf : ContDiff ℝ ∞ f) {n : ℕ} (w : Fin n → ι) :
    ContDiff ℝ ∞ (wordDerivative directions f w) := by
  induction n generalizing f with
  | zero =>
    have he : wordDerivative directions f w = f := funext (wordDerivative_zero directions f w)
    rwa [he]
  | succ n ih =>
    have he : wordDerivative directions f w =
        wordDerivative directions (directional directions f (w (Fin.last n))) (Fin.init w) := by
      funext x
      simpa only [Fin.snoc_init_self] using
        wordDerivative_snoc directions f hf (Fin.init w) (w (Fin.last n)) x
    rw [he]
    exact ih _ (directional_contDiff directions f hf (w (Fin.last n))) (Fin.init w)

/-- The sum over all words can be decomposed for any scalar expression on words. -/
theorem sum_words_snoc [Fintype ι] (n : ℕ) (a : (Fin (n+1) → ι) → ℝ) :
    (∑ w, a w) = ∑ i, ∑ w : Fin n → ι, a (Fin.snoc w i) := by
  calc
    _ = ∑ z : ι × (Fin n → ι), a (Fin.snoc z.2 z.1) :=
      ((Fin.snocEquiv (fun _ : Fin (n+1) => ι)).sum_comp a).symm
    _ = _ := Fintype.sum_prod_type _

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Fixed Sobolev blocks of genuine external parameter words

The fixed base order is kept inside each actual external word. Product
bounds place its finite cost on coefficient blocks, preserving the input
and output external radius and factorial shift.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset EulerJetProductBounds
open scoped ContDiff

variable {P E F ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- The fixed-order sum of the actual spatial derivative norms. -/
def baseSize (directions : ι → P) (q : ℕ) (f : P → E) (x : P) : ℝ :=
  ∑ k ∈ range (q+1), wordSum directions f k x

/-- A fixed Sobolev base norm inside the sum of actual external words. -/
def block (directions : ι → P) (q : ℕ) (f : P → E) (n : ℕ) (x : P) : ℝ :=
  ∑ w : Fin n → ι, baseSize directions q (wordDerivative directions f w) x

/-- The finite base-order Leibniz constant belongs only to the coefficient block. -/
def coefficientBlock (directions : ι → P) (q : ℕ) (f : P → E) (n : ℕ) (x : P) : ℝ :=
  (2 : ℝ)^q*block directions q f n x

theorem baseSize_nonneg (directions : ι → P) (q : ℕ) (f : P → E) (x : P) :
    0 ≤ baseSize directions q f x := sum_nonneg (fun k _ => wordSum_nonneg directions f k x)

theorem block_nonneg (directions : ι → P) (q : ℕ) (f : P → E) (n : ℕ) (x : P) :
    0 ≤ block directions q f n x := sum_nonneg (fun _w _ => baseSize_nonneg directions q _ x)

theorem coefficientBlock_nonneg (directions : ι → P) (q : ℕ) (f : P → E) (n : ℕ) (x : P) :
    0 ≤ coefficientBlock directions q f n x :=
  mul_nonneg (by positivity) (block_nonneg directions q f n x)

theorem baseSize_zero (directions : ι → P) (f : P → E) (x : P) :
    baseSize directions 0 f x = ‖f x‖ := by
  simp only [baseSize, Nat.zero_add, sum_range_one, wordSum_zero]

theorem baseSize_succ (directions : ι → P) (q : ℕ) (f : P → E)
    (hf : ContDiff ℝ ∞ f) (x : P) :
    baseSize directions (q+1) f x = ‖f x‖+∑ i, baseSize directions q (directional directions f i) x := by
  unfold baseSize
  rw [sum_range_succ']
  simp only [wordSum_zero, wordSum_succ directions f hf]
  rw [sum_comm, add_comm]

theorem baseSize_mono (directions : ι → P) (f : P → E) (x : P) {p q : ℕ} (hpq : p ≤ q) :
    baseSize directions p f x ≤ baseSize directions q f x :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hpq 1))
    (fun k _ _ => wordSum_nonneg directions f k x)

theorem norm_le_baseSize (directions : ι → P) (q : ℕ) (f : P → E) (x : P) :
    ‖f x‖ ≤ baseSize directions q f x :=
  (baseSize_zero directions f x).symm.trans_le (baseSize_mono directions f x (Nat.zero_le q))

theorem baseSize_add_le (directions : ι → P) (q : ℕ) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : P) :
    baseSize directions q (f+g) x ≤ baseSize directions q f x+baseSize directions q g x := by
  unfold baseSize
  rw [← sum_add_distrib]
  exact sum_le_sum (fun k _ => wordSum_add_le directions f g hf hg k x)

theorem baseSize_sub_le (directions : ι → P) (q : ℕ) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : P) :
    baseSize directions q (f-g) x ≤ baseSize directions q f x+baseSize directions q g x := by
  unfold baseSize
  rw [← sum_add_distrib]
  exact sum_le_sum (fun k _ => wordSum_sub_le directions f g hf hg k x)

theorem baseSize_clm_apply_le (directions : ι → P) (q : ℕ)
    (A : P → E →L[ℝ] F) (f : P → E) (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (x : P) :
    baseSize directions q (fun y => A y (f y)) x ≤
      (2 : ℝ)^q*baseSize directions q A x*baseSize directions q f x := by
  apply (sum_le_sum (fun k _ => wordSum_clm_apply_le directions A f hA hf k x)).trans
  exact EulerH6Pressure.base_convolution_bound q (fun k => wordSum directions A k x)
    (fun k => wordSum directions f k x)
    (fun k => wordSum_nonneg directions A k x) (fun k => wordSum_nonneg directions f k x)

theorem block_zero (directions : ι → P) (q : ℕ) (f : P → E) (x : P) :
    block directions q f 0 x = baseSize directions q f x := by
  have he (w : Fin 0 → ι) : wordDerivative directions f w = f :=
    funext (wordDerivative_zero directions f w)
  simp only [block, he, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_smul]

theorem block_succ (directions : ι → P) (q : ℕ) (f : P → E) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : P) :
    block directions q f (n+1) x = ∑ i, block directions q (directional directions f i) n x := by
  unfold block
  rw [sum_words_snoc]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro w _
  exact congrArg (fun g : P → E => baseSize directions q g x)
    (funext (wordDerivative_snoc directions f hf w i))

theorem coefficientBlock_succ (directions : ι → P) (q : ℕ) (f : P → E) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : P) :
    coefficientBlock directions q f (n+1) x =
      ∑ i, coefficientBlock directions q (directional directions f i) n x := by
  simp only [coefficientBlock, block_succ directions q f hf, mul_sum]

theorem block_add_le (directions : ι → P) (q : ℕ) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : P) :
    block directions q (f+g) n x ≤ block directions q f n x+block directions q g n x := by
  unfold block
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have he : wordDerivative directions (f+g) w =
      wordDerivative directions f w+wordDerivative directions g w :=
    funext (wordDerivative_add directions f g hf hg w)
  rw [he]
  exact baseSize_add_le directions q _ _ (wordDerivative_contDiff directions f hf w)
    (wordDerivative_contDiff directions g hg w) x

/-- Direct Leibniz in external words with fixed Sobolev blocks. -/
theorem block_clm_apply_le (directions : ι → P) (q : ℕ)
    (A : P → E →L[ℝ] F) (f : P → E) (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : P) :
    block directions q (fun y => A y (f y)) n x ≤
      leibnizConvolution (fun k => coefficientBlock directions q A k x)
        (fun k => block directions q f k x) n := by
  let B : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := (ContinuousLinearMap.apply ℝ F).flip
  induction n generalizing A f with
  | zero =>
    simpa only [leibnizConvolution, Nat.zero_add, sum_range_one, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.sub_zero, block_zero, coefficientBlock] using
      baseSize_clm_apply_le directions q A f hA hf x
  | succ n ih =>
    have hp : ContDiff ℝ ∞ (fun y => A y (f y)) := hA.clm_apply hf
    rw [block_succ directions q _ hp n x]
    have ht (i : ι) :
        block directions q (directional directions (fun y => A y (f y)) i) n x ≤
          leibnizConvolution (fun k => coefficientBlock directions q A k x)
            (fun k => block directions q (directional directions f i) k x) n +
          leibnizConvolution (fun k => coefficientBlock directions q (directional directions A i) k x)
            (fun k => block directions q f k x) n := by
      have he := directional_bilinear directions B A f hA hf i
      change directional directions (fun y => A y (f y)) i =
        (fun y => A y (directional directions f i y))+
        (fun y => directional directions A i y (f y)) at he
      rw [he]
      exact (block_add_le directions q _ _ (hA.clm_apply (directional_contDiff directions f hf i))
        ((directional_contDiff directions A hA i).clm_apply hf) n x).trans
        (add_le_add (ih A (directional directions f i) hA (directional_contDiff directions f hf i))
          (ih (directional directions A i) f (directional_contDiff directions A hA i) hf))
    apply (sum_le_sum (fun i _ => ht i)).trans_eq
    rw [sum_add_distrib, sum_convolution_right, sum_convolution_left]
    simp_rw [← block_succ directions q f hf, ← coefficientBlock_succ directions q A hA]
    rw [leibnizConvolution_succ]

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! Fixed bounded maps preserve the actual fixed-Sobolev external word sums. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E F ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

theorem baseSize_comp_clm_le (directions : ι → P) (q : ℕ) (L : E →L[ℝ] F)
    (f : P → E) (hf : ContDiff ℝ ∞ f) (x : P) :
    baseSize directions q (L ∘ f) x ≤ ‖L‖*baseSize directions q f x := by
  unfold baseSize
  rw [mul_sum]
  exact sum_le_sum (fun k _ => wordSum_comp_clm_le directions L f hf k x)

/-- The exact same external radius and fixed Sobolev order pass through
every fixed continuous linear map, with just its operator norm. -/
theorem block_comp_clm_le (directions : ι → P) (q : ℕ) (L : E →L[ℝ] F)
    (f : P → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    block directions q (L ∘ f) n x ≤ ‖L‖*block directions q f n x := by
  unfold block
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  have he : wordDerivative directions (L ∘ f) w = L ∘ wordDerivative directions f w :=
    funext (wordDerivative_comp_clm directions L f hf w)
  rw [he]
  exact baseSize_comp_clm_le directions q L _ (wordDerivative_contDiff directions f hf w) x

theorem coefficientBlock_comp_clm_le (directions : ι → P) (q : ℕ) (L : E →L[ℝ] F)
    (f : P → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    coefficientBlock directions q (L ∘ f) n x ≤ ‖L‖*coefficientBlock directions q f n x :=
  (mul_le_mul_of_nonneg_left (block_comp_clm_le directions q L f hf n x) (by positivity)).trans_eq
    (by unfold coefficientBlock; ring)

theorem block_sub_le (directions : ι → P) (q : ℕ) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : P) :
    block directions q (f-g) n x ≤ block directions q f n x+block directions q g n x := by
  unfold block
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have he : wordDerivative directions (f-g) w =
      wordDerivative directions f w-wordDerivative directions g w :=
    funext (wordDerivative_sub directions f g hf hg w)
  rw [he]
  exact baseSize_sub_le directions q _ _ (wordDerivative_contDiff directions f hf w)
    (wordDerivative_contDiff directions g hg w) x

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual ordered derivative sums depend only on the local function germ. -/

noncomputable section

namespace EulerParameterWordGevrey

open scoped Topology

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

omit [Fintype ι] in
/-- Equality on a genuine neighborhood identifies every actual ordered word derivative. -/
theorem wordDerivative_eq_of_eventuallyEq (directions : ι → P) {f g : P → E} {x : P}
    (h : f =ᶠ[𝓝 x] g) {n : ℕ} (w : Fin n → ι) :
    wordDerivative directions f w x = wordDerivative directions g w x := by
  unfold wordDerivative
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]

/-- The identical external-word sum transfers across local equality, with no radius factor. -/
theorem wordSum_eq_of_eventuallyEq (directions : ι → P) {f g : P → E} {x : P}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) : wordSum directions f n x = wordSum directions g n x := by
  unfold wordSum
  apply Finset.sum_congr rfl
  intro w _
  rw [wordDerivative_eq_of_eventuallyEq directions h w]

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! Local equality preserves genuine fixed-Sobolev external derivative blocks. -/

noncomputable section

namespace EulerParameterWordGevrey

open scoped Topology

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- A fixed finite Sobolev sum depends only on the actual function germ. -/
theorem baseSize_eq_of_eventuallyEq (directions : ι → P) (q : ℕ) {f g : P → E} {x : P}
    (h : f =ᶠ[𝓝 x] g) : baseSize directions q f x = baseSize directions q g x := by
  unfold baseSize
  exact Finset.sum_congr rfl (fun k _ => wordSum_eq_of_eventuallyEq directions h k)

/-- All inner and external word derivatives agree under equality on a neighborhood. -/
theorem block_eq_of_eventuallyEq (directions : ι → P) (q : ℕ) {f g : P → E} {x : P}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) : block directions q f n x = block directions q g n x := by
  unfold block
  apply Finset.sum_congr rfl
  intro w _
  apply baseSize_eq_of_eventuallyEq directions q
  filter_upwards [h.iteratedFDeriv ℝ n] with y hy
  exact congrArg (fun D : P [×n]→L[ℝ] E => D (fun j => directions (w j))) hy

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Continuous paths and actual mixed translations in supported cylinder L²

Inclusion and measurable-set projection act on actual continuous L² paths.
Projected translations form globally defined parameter families. Whenever a
translated compact support lies in the target region, the projection is the
identity, so these families are the true mixed translations there.
-/

noncomputable section

namespace EulerLpCylinderPaths

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpSupportedSubspace EulerLpCylinderTranslation EulerLpSupportedTranslation EulerParameterWordGevrey
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]

abbrev Supported (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Set Space) (hS : MeasurableSet S) :=
  supportedSpace (V := V) (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set Space) (hS : MeasurableSet S)

private local instance : NormedAddCommGroup (CylinderL2 period V) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 period V) := inferInstance
private local instance : NormedAddCommGroup (Supported period V S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period V S hS) := inferInstance
private local instance : NormedAddCommGroup C(K,CylinderL2 period V) := inferInstance
private local instance : NormedSpace ℝ C(K,CylinderL2 period V) := inferInstance
private local instance : NormedAddCommGroup C(K,Supported period V S hS) := inferInstance
private local instance : NormedSpace ℝ C(K,Supported period V S hS) := inferInstance

/-- Inclusion of a supported path into the genuine ordinary L² path space. -/
def includePath : C(K,Supported period V S hS) →L[ℝ] C(K,CylinderL2 period V) :=
  (Supported period V S hS).subtypeL.compLeftContinuous ℝ K

/-- Projection of each ordinary L² value to the fixed supported subspace. -/
def projectPath : C(K,CylinderL2 period V) →L[ℝ] C(K,Supported period V S hS) :=
  (projection (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem includePath_apply (f : C(K,Supported period V S hS)) (t : K) :
    includePath period S hS f t = (f t : CylinderL2 period V) := rfl

omit [CompactSpace K] in
@[simp] theorem projectPath_apply (f : C(K,CylinderL2 period V)) (t : K) :
    projectPath period S hS f t = projection (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS) (f t) := rfl

/-- Time-path inclusion is a contraction (indeed an isometry). -/
theorem includePath_norm : ‖includePath (K := K) (V := V) period S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro t
  exact f.norm_coe_le_norm t

/-- Supported projection is a contraction also in the uniform time norm. -/
theorem projectPath_norm : ‖projectPath (K := K) (V := V) period S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro t
  exact (cutoff_norm (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS) (f t)).trans (f.norm_coe_le_norm t)

omit [CompactSpace K] in
/-- Projecting an already supported continuous path fixes it. -/
theorem project_include (f : C(K,Supported period V S hS)) :
    projectPath period S hS (includePath period S hS f) = f := by
  apply ContinuousMap.ext
  intro t
  exact projection_supported (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS) (f t)

/-- A globally defined actual mixed translation followed by supported projection. -/
def translatedData (u : CylinderL2 period V) (a : LiftTangent) : Supported period V S hS :=
  projection (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS) (translate period a u)

/-- The corresponding globally defined family of actual continuous forcing paths. -/
def translatedForcing (f : C(K,CylinderL2 period V)) (a : LiftTangent) :
    C(K,Supported period V S hS) :=
  projectPath period S hS (pathTranslate period a f)

/-- On the allowed translation neighborhood, projected data are exact translations. -/
theorem translatedData_eq_intoLarger (S₀ : Set Space) (hS₀ : MeasurableSet S₀)
    (u : Supported period V S₀ hS₀) (a : LiftTangent)
    (ha : shiftedSet a.1 S₀ ⊆ S) :
    translatedData period S hS (u : CylinderL2 period V) a = EulerLpCylinderTranslation.intoLarger period a S₀ S hS₀ hS ha u := by
  exact projection_supported (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS) (EulerLpCylinderTranslation.intoLarger period a S₀ S hS₀ hS ha u)

omit [CompactSpace K] in
/-- The same exact identity holds for whole continuous forcing paths. -/
theorem translatedForcing_eq_intoLarger (S₀ : Set Space) (hS₀ : MeasurableSet S₀)
    (f : C(K,Supported period V S₀ hS₀)) (a : LiftTangent)
    (ha : shiftedSet a.1 S₀ ⊆ S) :
    translatedForcing period S hS (includePath period S₀ hS₀ f) a =
      (EulerLpCylinderTranslation.intoLarger period a S₀ S hS₀ hS ha).toContinuousLinearMap.compLeftContinuous ℝ K f := by
  apply ContinuousMap.ext
  intro t
  exact translatedData_eq_intoLarger period S hS S₀ hS₀ (f t) a ha

/-- Smoothness is inherited from the true ordinary L² translation orbit. -/
theorem translatedData_contDiff (u : CylinderL2 period V)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a u)) :
    ContDiff ℝ ∞ (translatedData period S hS u) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := CylinderL2 period V)
    (F := Supported period V S hS) (projection (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS))).comp hu

/-- The supported parameter family has no larger actual derivative norm. -/
theorem norm_iteratedFDeriv_translatedData_le (u : CylinderL2 period V)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a u)) (n : ℕ) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (translatedData period S hS u) a‖ ≤
      ‖iteratedFDeriv ℝ n (fun b : LiftTangent => translate period b u) a‖ := by
  have h := (projection (V := V) (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)).norm_iteratedFDeriv_comp_left
    (hu.contDiffAt (x := a)) (n := n) ENat.LEInfty.out
  exact h.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (projection_norm (V := V) (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)) (norm_nonneg _))

/-- Uniform-time orbit smoothness is preserved by the fixed support projection. -/
theorem translatedForcing_contDiff (f : C(K,CylinderL2 period V))
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a f)) :
    ContDiff ℝ ∞ (translatedForcing period S hS f) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := C(K,CylinderL2 period V))
    (F := C(K,Supported period V S hS)) (projectPath period S hS)).comp hf

/-- The projected forcing jets are bounded by the genuine uniform-time spatial orbit jets. -/
theorem norm_iteratedFDeriv_translatedForcing_le (f : C(K,CylinderL2 period V))
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a f))
    (n : ℕ) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (translatedForcing period S hS f) a‖ ≤
      ‖iteratedFDeriv ℝ n (fun b : LiftTangent => pathTranslate period b f) a‖ := by
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := LiftTangent)
    (F := C(K,CylinderL2 period V)) (G := C(K,Supported period V S hS))
    (projectPath (K := K) (V := V) period S hS) (hf.contDiffAt (x := a)) (n := n) ENat.LEInfty.out
  exact h.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (projectPath_norm (K := K) (V := V) period S hS) (norm_nonneg _))


variable {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q : ℕ)

/-- The true mixed initial-data derivative blocks are unchanged by support projection. -/
theorem translatedData_block_le (u : CylinderL2 period V)
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a u)) (n : ℕ) (a : LiftTangent) :
    block directions q (translatedData period S hS u) n a ≤
      block directions q (fun b : LiftTangent => translate period b u) n a := by
  have h := block_comp_clm_le directions q
    (projection (V := V) (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS))
    (fun b : LiftTangent => translate period b u) hu n a
  exact h.trans ((mul_le_mul_of_nonneg_right
    (projection_norm (V := V) (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS))
    (block_nonneg directions q _ n a)).trans_eq (one_mul _))

/-- The true mixed forcing derivative blocks are unchanged by support projection. -/
theorem translatedForcing_block_le (f : C(K,CylinderL2 period V))
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a f))
    (n : ℕ) (a : LiftTangent) :
    block directions q (translatedForcing period S hS f) n a ≤
      block directions q (fun b : LiftTangent => pathTranslate period b f) n a := by
  have h := block_comp_clm_le directions q (projectPath (V := V) period S hS)
    (fun b : LiftTangent => pathTranslate period b f) hf n a
  exact h.trans ((mul_le_mul_of_nonneg_right
    (projectPath_norm (K := K) (V := V) period S hS)
    (block_nonneg directions q _ n a)).trans_eq (one_mul _))

/-- Inclusion transfers the same fixed-Hq block to actual cylinder L². -/
theorem includePath_block_le (u : LiftTangent → C(K,Supported period V S hS))
    (hu : ContDiff ℝ ∞ u) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b => includePath period S hS (u b)) n a ≤ block directions q u n a := by
  have h := block_comp_clm_le directions q (includePath (V := V) period S hS) u hu n a
  exact h.trans ((mul_le_mul_of_nonneg_right
    (includePath_norm (K := K) (V := V) period S hS)
    (block_nonneg directions q u n a)).trans_eq (one_mul _))

end EulerLpCylinderPaths
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual mixed translation orbits are smooth everywhere as soon as they are smooth at zero. -/

noncomputable section

namespace EulerLpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap EulerLiftedGradientSpace
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
@[simp] theorem pathTranslate_zero (f : C(K,CylinderL2 period V)) : pathTranslate period 0 f = f := by
  apply ContinuousMap.ext
  intro t
  exact translate_zero period (f t)

omit [CompactSpace K] in
/-- The true uniform-time mixed translations obey the group law. -/
theorem pathTranslate_add (a b : LiftTangent) (f : C(K,CylinderL2 period V)) :
    pathTranslate period a (pathTranslate period b f) = pathTranslate period (a+b) f := by
  apply ContinuousMap.ext
  intro t
  exact translate_add period a b (f t)

/-- Local smoothness at zero propagates to the whole genuine mixed translation orbit. -/
theorem pathOrbit_contDiff_of_zero (f : C(K,CylinderL2 period V))
    (hzero : ContDiffAt ℝ ∞ (fun a : LiftTangent => pathTranslate period a f) 0) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a f) := by
  apply contDiff_iff_contDiffAt.2
  intro a
  have hshift : ContDiffAt ℝ ∞ (fun b : LiftTangent => pathTranslate period (b-a) f) a := by
    have hz : ContDiffAt ℝ ∞ (fun b : LiftTangent => pathTranslate period b f) (a-a) := by
      simpa only [sub_self] using hzero
    exact ContDiffAt.comp (f := fun b : LiftTangent => b-a) a hz
      (contDiffAt_id.sub contDiffAt_const)
  have h := (pathTranslate (K := K) (V := V) period a).contDiff.contDiffAt.comp a hshift
  have he : (fun b : LiftTangent => pathTranslate period a (pathTranslate period (b-a) f)) =
      (fun b : LiftTangent => pathTranslate period b f) := by
    funext b
    rw [pathTranslate_add]
    congr 1
    abel_nf
  change ContDiffAt ℝ ∞ (fun b : LiftTangent => pathTranslate period a (pathTranslate period (b-a) f)) a at h
  rwa [he] at h

end EulerLpCylinderTranslation
end
end EulerChunkUnit


