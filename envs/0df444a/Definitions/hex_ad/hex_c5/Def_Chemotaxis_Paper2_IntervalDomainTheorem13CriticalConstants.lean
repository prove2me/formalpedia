-- Prove2me | Definitions.hex_ad.hex_c5.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalConstants
-- name    : Chemotaxis_Paper2_IntervalDomainTheorem13CriticalConstants
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:30.495071+00:00
-- url     : https://prove2.me/theorems/adc5d0aa-c71a-539c-a95c-8d009d797d03
-- title:
--   Optimal interval elliptic constant and critical logistic coefficient
-- statement:
--   The admissible elliptic constants are the $C>0$ such that $A\le C(A+B)$ for every $A,B\ge0$. This scalar condition uses the equality of the Hessian and Laplacian magnitudes in one dimension. The admissible set is $[1,\infty)$, so its infimum is $1$ at every exponent. With this value, the elliptic coefficient, threshold, profile, and critical coefficient are
--   $$
--   \begin{aligned}
--   M^*(s)&=\nu^s\left[\frac{8^s}{s}\left(2^s+\frac{1}{\mu^s}\right)+\frac{2^{2s}}{(s-1)s^s}\right],\\
--   q_*&=\max\{1,N\alpha/2\},\\
--   F(q)&=M^*\!\left(\frac{q+\alpha}{\gamma}\right)^{\gamma/(q+\alpha)},\\
--   K&=\liminf_{q\downarrow q_*}F(q).
--   \end{aligned}
--   $$
--   The accompanying facts give positivity and continuity of $M^*$ at $s>1$ and of $F$ at $(q+\alpha)/\gamma>1$. They also give $q_*\ge1$ and $q_*>0$. If $(q_*+\alpha)/\gamma>1$, then $K=F(q_*)>0$, and the interval constant is taken with its nonnegativity property.
--
--   Their role is to specify the critical logistic coefficient from the interval elliptic estimate rather than leave it as an arbitrary nonnegative scalar.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CriticalConstants.lean, lines 25-201, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2
/-- Scalar admissibility relation obtained from (1.16) after the
one-dimensional identity `|D^2 f| = |Delta f|`. -/
def intervalHessianAdmissibleConstants : Set ℝ :=
  {C | 0 < C ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → A ≤ C * (A + B)}
lemma intervalHessianAdmissibleConstants_eq_Ici :
    intervalHessianAdmissibleConstants = Set.Ici 1 := by
  ext C
  constructor
  · intro h
    exact intervalHessianOptimalConstant_minimal_aux h.2
  · intro h
    refine ⟨lt_of_lt_of_le zero_lt_one h, ?_⟩
    intro A B hA hB
    have hab : A ≤ A + B := by linarith
    have hscale : A + B ≤ C * (A + B) := by
      calc
        A + B = 1 * (A + B) := by ring
        _ ≤ C * (A + B) :=
          mul_le_mul_of_nonneg_right h (add_nonneg hA hB)
    exact hab.trans hscale
where
  intervalHessianOptimalConstant_minimal_aux
      {C : ℝ}
      (hC : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → A ≤ C * (A + B)) :
      1 ≤ C := by
    have h := hC 1 0 (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
/-- The interval realization of the optimal elliptic constant (1.17), as
the infimum of the admissible one-dimensional constants. -/
def intervalHessianOptimalConstant (_q : ℝ) : ℝ :=
  sInf intervalHessianAdmissibleConstants
lemma intervalHessianOptimalConstant_eq_one (q : ℝ) :
    intervalHessianOptimalConstant q = 1 := by
  rw [intervalHessianOptimalConstant,
    intervalHessianAdmissibleConstants_eq_Ici, csInf_Ici]
/-- Formula (1.18) specialized to `N = 1`, hence `C^*_{1,q} = 1`.
The formula is only consumed under `1 < q`, exactly as in Proposition 2.2. -/
def intervalPaperMstar (p : CM2Params) (q : ℝ) : ℝ :=
  p.ν ^ q *
    (((8 : ℝ) ^ q / q) * intervalHessianOptimalConstant q *
        ((2 : ℝ) ^ q + 1 / p.μ ^ q) +
      (2 : ℝ) ^ (2 * q) / ((q - 1) * q ^ q))
lemma intervalPaperMstar_pos
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    0 < intervalPaperMstar p q := by
  unfold intervalPaperMstar
  rw [intervalHessianOptimalConstant_eq_one, mul_one]
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hfirst :
      0 < ((8 : ℝ) ^ q / q) * ((2 : ℝ) ^ q + 1 / p.μ ^ q) := by
    exact mul_pos
      (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hq0)
      (add_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (one_div_pos.mpr (Real.rpow_pos_of_pos p.hμ _)))
  have hsecond :
      0 < (2 : ℝ) ^ (2 * q) / ((q - 1) * q ^ q) := by
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos hq1 (Real.rpow_pos_of_pos hq0 _))
  exact mul_pos (Real.rpow_pos_of_pos p.hν _) (add_pos hfirst hsecond)
lemma intervalPaperMstar_continuousAt
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    ContinuousAt (intervalPaperMstar p) q := by
  unfold intervalPaperMstar
  simp only [intervalHessianOptimalConstant_eq_one, mul_one]
  have hq0 : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq)
  have hq1 : q - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  have hnu : ContinuousAt (fun r : ℝ => p.ν ^ r) q :=
    continuousAt_const.rpow continuousAt_id (Or.inl p.hν.ne')
  have h8 : ContinuousAt (fun r : ℝ => (8 : ℝ) ^ r) q :=
    continuousAt_const.rpow continuousAt_id (Or.inl (by norm_num))
  have h2 : ContinuousAt (fun r : ℝ => (2 : ℝ) ^ (2 * r)) q :=
    continuousAt_const.rpow (continuousAt_const.mul continuousAt_id)
      (Or.inl (by norm_num))
  have hqq : ContinuousAt (fun r : ℝ => r ^ r) q :=
    continuousAt_id.rpow continuousAt_id (Or.inl hq0)
  have hmuq : ContinuousAt (fun r : ℝ => p.μ ^ r) q :=
    continuousAt_const.rpow continuousAt_id (Or.inl p.hμ.ne')
  exact hnu.mul
    (((h8.div continuousAt_id hq0).mul
      ((continuousAt_const.rpow continuousAt_id (Or.inl (by norm_num))).add
        (continuousAt_const.div hmuq
          (ne_of_gt (Real.rpow_pos_of_pos p.hμ _))))).add
      (h2.div ((continuousAt_id.sub continuousAt_const).mul hqq)
        (mul_ne_zero hq1
          ((Real.rpow_ne_zero (lt_trans zero_lt_one hq).le hq0).2 hq0))))
/-- The paper's `q_* = max{1,N alpha/2}`. -/
def theorem13CriticalQStar (p : CM2Params) : ℝ :=
  max 1 (((p.N : ℝ) * p.α) / 2)
lemma one_le_theorem13CriticalQStar (p : CM2Params) :
    1 ≤ theorem13CriticalQStar p := by
  exact le_max_left _ _
lemma theorem13CriticalQStar_pos (p : CM2Params) :
    0 < theorem13CriticalQStar p :=
  zero_lt_one.trans_le (one_le_theorem13CriticalQStar p)
/-- The function whose right lower limit is the constant `K` in (1.19). -/
def theorem13CriticalProfile (p : CM2Params) (q : ℝ) : ℝ :=
  intervalPaperMstar p ((q + p.α) / p.γ) ^ (p.γ / (q + p.α))
/-- Formula (1.19), with the right-sided approach encoded by `nhdsWithin`.
-/
def theorem13CriticalK (p : CM2Params) : ℝ :=
  liminf (theorem13CriticalProfile p) (𝓝[>] theorem13CriticalQStar p)
lemma theorem13CriticalProfile_pos
    (p : CM2Params) {q : ℝ}
    (hs : 1 < (q + p.α) / p.γ) :
    0 < theorem13CriticalProfile p q := by
  unfold theorem13CriticalProfile
  exact Real.rpow_pos_of_pos (intervalPaperMstar_pos p hs) _
lemma theorem13CriticalProfile_continuousAt
    (p : CM2Params) {q : ℝ}
    (hs : 1 < (q + p.α) / p.γ) :
    ContinuousAt (theorem13CriticalProfile p) q := by
  unfold theorem13CriticalProfile
  have hsum : q + p.α ≠ 0 := by
    have hpos : 0 < q + p.α := by
      have hdiv : 0 < (q + p.α) / p.γ := zero_lt_one.trans hs
      have hprod := mul_pos hdiv p.hγ
      have heq : ((q + p.α) / p.γ) * p.γ = q + p.α := by
        field_simp [p.hγ.ne']
      rwa [heq] at hprod
    exact ne_of_gt hpos
  have hscont : ContinuousAt (fun r : ℝ => (r + p.α) / p.γ) q :=
    (continuousAt_id.add continuousAt_const).div_const p.γ
  have hbase : ContinuousAt
      (fun r : ℝ => intervalPaperMstar p ((r + p.α) / p.γ)) q :=
    ContinuousAt.comp (x := q)
      (f := fun r : ℝ => (r + p.α) / p.γ)
      (g := intervalPaperMstar p)
      (intervalPaperMstar_continuousAt p hs) hscont
  have hexp : ContinuousAt (fun r : ℝ => p.γ / (r + p.α)) q :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const) hsum
  exact hbase.rpow hexp
    (Or.inl (ne_of_gt (intervalPaperMstar_pos p hs)))
lemma theorem13CriticalK_eq_profile
    (p : CM2Params)
    (hs : 1 < (theorem13CriticalQStar p + p.α) / p.γ) :
    theorem13CriticalK p =
      theorem13CriticalProfile p (theorem13CriticalQStar p) := by
  unfold theorem13CriticalK
  have ht : Tendsto (theorem13CriticalProfile p)
      (𝓝[>] theorem13CriticalQStar p)
      (𝓝 (theorem13CriticalProfile p (theorem13CriticalQStar p))) :=
    (theorem13CriticalProfile_continuousAt p hs).tendsto.mono_left inf_le_left
  exact ht.liminf_eq
lemma theorem13CriticalK_pos
    (p : CM2Params)
    (hs : 1 < (theorem13CriticalQStar p + p.α) / p.γ) :
    0 < theorem13CriticalK p := by
  rw [theorem13CriticalK_eq_profile p hs]
  exact theorem13CriticalProfile_pos p hs
/-- The literal paper constant package, now realized rather than supplied as
an arbitrary nonnegative scalar. -/
def theorem13PaperConstants (p : CM2Params)
    (hs : 1 < (theorem13CriticalQStar p + p.α) / p.γ) :
    Paper2Constants p where
  K := theorem13CriticalK p
  K_nonneg := (theorem13CriticalK_pos p hs).le
end Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
end
end


