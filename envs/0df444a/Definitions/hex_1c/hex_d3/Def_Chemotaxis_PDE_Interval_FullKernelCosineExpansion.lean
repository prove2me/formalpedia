-- Prove2me | Definitions.hex_1c.hex_d3.Def_Chemotaxis_PDE_Interval_FullKernelCosineExpansion
-- name    : Chemotaxis_PDE_Interval_FullKernelCosineExpansion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:06:31.004306+00:00
-- url     : https://prove2.me/theorems/1cd358d1-fe83-5b69-88d6-595a7c68ef94
-- title:
--   Cosine representation of the Neumann heat kernel and propagator
-- statement:
--   For every $t>0$, the weights $e^{-t(m\pi)^2}$ are summable over $m\in\mathbb Z$. For every real $\theta$, so are the terms $e^{-t(m\pi)^2}\cos(m\pi\theta)$. The periodized Neumann kernel agrees pointwise with its cosine representation for every $x,y\in\mathbb R$.
--   $$
--   K(t,x,y)=\sum_{m\in\mathbb Z}e^{-t(m\pi)^2}\cos(m\pi x)\cos(m\pi y).
--   $$
--   For continuous $f\colon\mathbb R\to\mathbb R$, let $\widehat f_n$ denote its unit interval cosine coefficients and let $\lambda_n=(n\pi)^2$ for $n\ge0$. For $t>0$, the propagator agrees with the cosine heat series on $(0,1)$ and the agreement extends to $[0,1]$.
--   $$
--   [S(t)f](x)=\sum_{n=0}^{\infty}e^{-t\lambda_n}\widehat f_n\cos(n\pi x),\qquad x\in[0,1].
--   $$
--   For continuous $f$ with $|\widehat f_n|\le M$ for every $n\ge0$, the spatial map $x\mapsto[S(t)f](x)$ is $C^2$ on $\mathbb R$ for every $t>0$.
--
--   The identities identify the image and spectral forms of Neumann heat propagation and give their agreement at both endpoints as well as in the interior.
-- source:
--   Chemotaxis/PDE/Interval/FullKernelCosineExpansion.lean, lines 35-130, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_71.hex_25.Def_Chemotaxis_PDE_Interval_IntervalFullKernelInterchange
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
namespace Chemotaxis.FullKernelCosineExpansion
/-- Summability over `ℤ` of the spectral heat weights `e^{−t(mπ)²}`. -/
theorem expWeightSummable (t : ℝ) (ht : 0 < t) :
    Summable (fun m : ℤ => Real.exp (-t * ((m : ℝ) * Real.pi) ^ 2)) := by
  have hc : (-(t * Real.pi ^ 2) : ℝ) < 0 :=
    neg_lt_zero.mpr (by positivity)
  have hbase : Summable (fun n : ℕ =>
      Real.exp (-(t * Real.pi ^ 2) * (n : ℝ) ^ 2)) := by
    refine Real.summable_exp_nat_mul_of_ge hc
      (f := fun n : ℕ => (n : ℝ) ^ 2) (fun i => ?_)
    have hnat : i ≤ i ^ 2 := by nlinarith [Nat.zero_le i]
    calc (i : ℝ) = ((i : ℕ) : ℝ) := rfl
      _ ≤ ((i ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (i : ℝ) ^ 2 := by push_cast; ring
  apply Summable.of_nat_of_neg
  · refine hbase.congr fun n => ?_
    congr 1
    push_cast
    ring
  · refine hbase.congr fun n => ?_
    congr 1
    push_cast
    ring
/-- Summability over `ℤ` of the spectral cosine kernel terms
`e^{−t(mπ)²} cos(mπθ)`. -/
theorem expCosSummable (t : ℝ) (ht : 0 < t) (θ : ℝ) :
    Summable (fun m : ℤ => Real.exp (-t * ((m : ℝ) * Real.pi) ^ 2) *
      Real.cos ((m : ℝ) * Real.pi * θ)) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
    (expWeightSummable t ht)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
/-- **Pointwise kernel identity, hypothesis-free.**  For every `t > 0` and
`x y : ℝ`, the full periodised-image Neumann kernel equals the cosine
spectral kernel. -/
theorem intervalNeumannFullKernel_eq_cosineKernel_of_pos
    (t : ℝ) (ht : 0 < t) (x y : ℝ) :
    intervalNeumannFullKernel t x y =
      ∑' m : ℤ, Real.exp (-t * ((m : ℝ) * Real.pi) ^ 2) *
        (Real.cos ((m : ℝ) * Real.pi * x) * Real.cos ((m : ℝ) * Real.pi * y)) :=
  intervalNeumannFullKernel_eq_cosineKernel t ht x y
    (latticeGaussianSummable ht (x - y)) (latticeGaussianSummable ht (x + y))
    ⟨expCosSummable t ht (x - y), expCosSummable t ht (x + y)⟩
open Chemotaxis.IntervalFullKernelInterchange (intervalFullSemigroupOperator_eq_cosineHeatValue_of_kernel_formula) in
/-- **Theorem 3, hypothesis-free.**  For `t > 0`, continuous `f`, and interior
`x ∈ (0,1)`, the full Neumann propagator equals the cosine spectral heat
value: `S(t)f(x) = ∑'ₙ e^{−tλₙ}·f̂ₙ·cos(nπx)`. -/
theorem intervalFullSemigroupOperator_eq_cosineHeatValue_of_continuous
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    intervalFullSemigroupOperator t f x =
      unitIntervalCosineHeatValue t (cosineCoeffs f) x :=
  intervalFullSemigroupOperator_eq_cosineHeatValue_of_kernel_formula
    t ht f hf x hx
    (fun y => intervalNeumannFullKernel_eq_cosineKernel_of_pos t ht x y)
open Chemotaxis.IntervalFullKernelInterchange in
/-- **Spatial `C²` of the propagator, hypothesis-free** (continuous `f` with
bounded cosine coefficients). -/
theorem intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs f n| ≤ M) :
    ContDiff ℝ 2 (fun x => intervalFullSemigroupOperator t f x) :=
  intervalFullSemigroupOperator_contDiff_two_of_kernel_formula
    t ht f hf hM
    (fun x y => intervalNeumannFullKernel_eq_cosineKernel_of_pos t ht x y)
/-- **Closed-interval extension of Theorem 3.**  Both sides are continuous in
`x` (the propagator via the hypothesis-free `C²` corollary; the spectral heat
value via the smoothing engine), and they agree on the dense open `Ioo 0 1`,
hence on its closure `Icc 0 1`.  This is the form the restart-agreement
(`hagree : EqOn … (Set.Icc 0 1)`) obligations consume. -/
theorem intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs f n| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalFullSemigroupOperator t f x =
      unitIntervalCosineHeatValue t (cosineCoeffs f) x := by
  have hL : Continuous (fun x => intervalFullSemigroupOperator t f x) :=
    (intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients ht hf hM).continuous
  have hR : Continuous
      (fun x => unitIntervalCosineHeatValue t (cosineCoeffs f) x) :=
    (Chemotaxis.IntervalDomainRegularityBootstrap.unitIntervalCosineHeatValue_contDiff_two
      ht hM).continuous
  have heq : Set.EqOn (fun x => intervalFullSemigroupOperator t f x)
      (fun x => unitIntervalCosineHeatValue t (cosineCoeffs f) x)
      (Set.Ioo (0 : ℝ) 1) := fun y hy =>
    intervalFullSemigroupOperator_eq_cosineHeatValue_of_continuous ht hf hy
  have hclos := heq.closure hL hR
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hclos
  exact hclos hx
end Chemotaxis.FullKernelCosineExpansion
end
end


