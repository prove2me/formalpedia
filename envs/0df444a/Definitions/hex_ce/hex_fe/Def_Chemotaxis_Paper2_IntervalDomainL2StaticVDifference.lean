-- Prove2me | Definitions.hex_ce.hex_fe.Def_Chemotaxis_Paper2_IntervalDomainL2StaticVDifference
-- name    : Chemotaxis_Paper2_IntervalDomainL2StaticVDifference
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:55:43.9762+00:00
-- url     : https://prove2.me/theorems/cefef492-5459-5538-aa8b-5a0fe0f2885a
-- title:
--   Neumann resolvent representations and static control of the chemical difference
-- statement:
--   The clamp $c(x)=\max\{0,\min\{1,x\}\}$ defines a real-line representative $F(x)=g(c(x))$ of an interval function $g$. The clamp is continuous, takes values in $[0,1]$, and fixes that interval pointwise. Its representative agrees with $g$ on $[0,1]$ and is continuous on $\mathbb R$ whenever $g$ is continuous on $[0,1]$. The auxiliary coefficient identities state that functions agreeing on $[0,1]$ have identical cosine coefficients at every mode. If a continuous real-line representative agrees there with a $C^2$ function $g$ whose derivative vanishes at both endpoints and tends to zero from the interior at each endpoint, the Fourier coefficients of the even periodic reflection are absolutely summable. For every positive classical solution at $t\in(0,T)$, the Neumann resolvent of the source $\nu u(t)^\gamma$ agrees pointwise with $v(t)$ on $(0,1)$. The real-line gradient representative is defined by the sine series with terms $-k\pi\,\operatorname{Re}(\widehat v_k)\sin(k\pi x)$ and agrees with the resolvent gradient at interval points.
--
--   At each interior time, the density lies in some bounded positive interval $[\delta,M]$ throughout $[0,1]$. On such an interval the source power has Lipschitz constant $L=\gamma(\delta^{\gamma-1}+M^{\gamma-1})$ for the admissible exponent $\gamma$. For any two positive classical solutions with common parameters and any $\tau\in(0,T_1)\cap(0,T_2)$, take a common positive range for their densities at $\tau$. Writing $S_i=\nu u_i(\tau)^\gamma$, the squared $\ell^2$ norm of the source coefficient difference is at most $4\int_0^1|S_1-S_2|^2\,dx$, and the latter integral without the factor $4$ is at most $(\nu L)^2E_u(\tau)$, where $E_u(\tau)=\int_0^1|u_1(\tau)-u_2(\tau)|^2\,dx$. With $w_k$ denoting the Neumann resolvent value weights, the main estimate is
--   $$
--   \int_0^1 |v_1(\tau,x)-v_2(\tau,x)|^2\,dx
--   \le 4(\nu L)^2\left(\sum_{k\ge0}w_k^2\right)E_u(\tau).
--   $$
--   For every $0<s\le t<T$, a single positive lower bound for $u$ holds throughout $[s,t]\times[0,1]$. A separate definition requires a datum $u_0$ to satisfy $u_0(x)\ge\delta_0$ for every $x\in[0,1]$ and some $\delta_0>0$. For a solution with this initial trace and with $\sup_{x\in[0,1]}|u_0(x)|<\infty$, each $0<t<T$ admits a single positive lower bound throughout $(0,t]\times[0,1]$.
--
--   These results supply the spatial representatives and positive density ranges used in the static estimate. The estimate controls the chemical value difference at a common positive time by the density difference at that same time.
-- source:
--   Chemotaxis/Paper2/IntervalDomainL2StaticVDifference.lean, lines 71-824, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ed.hex_79.Def_Chemotaxis_Paper2_IntervalDomainL2UStaticVControl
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalCosineCoeffDecay Chemotaxis.IntervalCosineInversion
open Chemotaxis.HeatKernelGradientEstimates Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.ResolventEstimate Chemotaxis.CosineParsevalTransfer
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
/-- The clamp `ℝ → [0,1]`, `clamp x = max 0 (min 1 x)`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)
lemma clamp01_continuous : Continuous clamp01 := by
  unfold clamp01; fun_prop
lemma clamp01_mem (x : ℝ) : clamp01 x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clamp01
  constructor
  · exact le_max_left _ _
  · rw [max_le_iff]; exact ⟨by norm_num, min_le_left _ _⟩
lemma clamp01_eq_self {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right hx.2, max_eq_right hx.1]
/-- The continuous global representative of `lift (v t)`: the lift clamped to
`[0,1]`. -/
def liftRepr (w : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun x => intervalDomainLift w (clamp01 x)
/-- `liftRepr w` agrees with `lift w` on `[0,1]`. -/
lemma liftRepr_eq_on_Icc {w : intervalDomainPoint → ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : liftRepr w x = intervalDomainLift w x := by
  rw [liftRepr, clamp01_eq_self hx]
/-- `liftRepr w` is globally continuous when `lift w` is continuous on the
compact `[0,1]` (e.g. for `C²` data). -/
lemma liftRepr_continuous {w : intervalDomainPoint → ℝ}
    (hcont : ContinuousOn (intervalDomainLift w) (Set.Icc (0 : ℝ) 1)) :
    Continuous (liftRepr w) := by
  have hmaps : Set.MapsTo clamp01 Set.univ (Set.Icc (0 : ℝ) 1) :=
    fun x _ => clamp01_mem x
  have hcomp : ContinuousOn (liftRepr w) Set.univ :=
    (hcont.comp clamp01_continuous.continuousOn hmaps)
  exact continuousOn_univ.mp hcomp
/-- Cosine coefficients depend only on values on `[0,1]`: if `f = g` there, the
coefficients agree (the raw coefficient integrates over `[0,1]`). -/
lemma cosineCoeffs_congr_on_Icc {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x) (k : ℕ) :
    cosineCoeffs f k = cosineCoeffs g k := by
  simp only [cosineCoeffs,
    Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff,
    Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff]
  have hint : ∀ m : ℕ,
      (∫ x in (0:ℝ)..1, (Real.cos ((m:ℝ) * Real.pi * x) : ℂ) * ((f x : ℝ) : ℂ))
      = ∫ x in (0:ℝ)..1, (Real.cos ((m:ℝ) * Real.pi * x) : ℂ) * ((g x : ℝ) : ℂ) := by
    intro m
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    simp only []
    rw [hfg x hx]
  rcases eq_or_ne k 0 with hk | hk
  · subst hk; rw [if_pos rfl, if_pos rfl, hint 0]
  · rw [if_neg hk, if_neg hk, hint k]
/-- Cosine coefficients of `liftRepr w` equal those of `lift w` (they agree on
`[0,1]`). -/
lemma cosineCoeffs_liftRepr {w : intervalDomainPoint → ℝ} (k : ℕ) :
    cosineCoeffs (liftRepr w) k = cosineCoeffs (intervalDomainLift w) k :=
  cosineCoeffs_congr_on_Icc (fun _ hx => liftRepr_eq_on_Icc hx) k
theorem fourierCoeff_reflCircle_summable_of_repr
    {F g : ℝ → ℝ} (hFcont : Continuous F)
    (hgC2 : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1))
    (hagree : ∀ x ∈ Set.Icc (0 : ℝ) 1, F x = g x)
    (htend0 : Filter.Tendsto (deriv g) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (htend1 : Filter.Tendsto (deriv g) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    (hbc0 : deriv g 0 = 0) (hbc1 : deriv g 1 = 0) :
    Summable (fun n : ℤ => fourierCoeff (reflCircle F) n) := by
  classical
  obtain ⟨M, hMnonneg, hMbound⟩ := exists_laplacianCoeff_bound hgC2
  -- the per-coefficient value equals `g`'s `[0,1]` cosine integral.
  have hcoeff : ∀ n : ℤ, fourierCoeff (reflCircle F) n
      = ((∫ x in (0:ℝ)..1, Real.cos ((n:ℝ) * Real.pi * x) * g x : ℝ) : ℂ) := by
    intro n
    rw [fourierCoeff_reflCircle, fco_eq_ofReal F hFcont]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    simp only []
    rw [hagree x hx]
  -- evenness of the Fourier coefficient in `n` (reuse the proved `fco_neg`).
  have hfcoeff_even : ∀ n : ℤ,
      fourierCoeff (reflCircle F) (-n) = fourierCoeff (reflCircle F) n := by
    intro n
    rw [fourierCoeff_reflCircle, fourierCoeff_reflCircle, fco_neg F hFcont]
  rw [← summable_norm_iff]
  apply Summable.of_nat_of_neg_add_one
  · rw [← summable_nat_add_iff 1]
    have hmaj : Summable fun n : ℕ =>
        (M / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
      have hp2 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
        have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
        simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 this
      exact hp2.mul_left _
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hmaj
    intro n
    rw [hcoeff, Complex.norm_real, Real.norm_eq_abs]
    have hdecay := cosineCoeff_decay hgC2 htend0 htend1 hbc0 hbc1 hMnonneg hMbound
      (n := n + 1) (Nat.le_add_left 1 n)
    have hcast : ((↑(n + 1) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hdecay
    have hsplit : M / (((n:ℝ) + 1) * Real.pi) ^ 2
        = (M / Real.pi ^ 2) * (1 / ((n:ℝ) + 1) ^ 2) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hn1 : ((n:ℝ) + 1) ≠ 0 := by positivity
      rw [mul_pow]; field_simp
    rw [hsplit] at hdecay
    -- align the cast `↑↑(n+1)` in the goal with `↑n + 1` in `hdecay`.
    rw [show ((((n : ℕ) + 1 : ℕ) : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    exact hdecay
  · -- negative part via evenness.
    have heven : ∀ n : ℕ,
        ‖fourierCoeff (reflCircle F) (-((n : ℤ) + 1))‖
          = ‖fourierCoeff (reflCircle F) ((n : ℤ) + 1)‖ := by
      intro n
      rw [hfcoeff_even ((n : ℤ) + 1)]
    have hpos1 : Summable fun n : ℕ => ‖fourierCoeff (reflCircle F) ((n : ℤ) + 1)‖ := by
      have hmaj : Summable fun n : ℕ =>
          (M / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
        have hp2 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
          have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
          simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 this
        exact hp2.mul_left _
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hmaj
      intro n
      rw [hcoeff, Complex.norm_real, Real.norm_eq_abs]
      have hdecay := cosineCoeff_decay hgC2 htend0 htend1 hbc0 hbc1 hMnonneg hMbound
        (n := n + 1) (Nat.le_add_left 1 n)
      have hcast : ((↑(n + 1) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hdecay
      have hsplit : M / (((n:ℝ) + 1) * Real.pi) ^ 2
          = (M / Real.pi ^ 2) * (1 / ((n:ℝ) + 1) ^ 2) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hn1 : ((n:ℝ) + 1) ≠ 0 := by positivity
        rw [mul_pow]; field_simp
      rw [hsplit] at hdecay
      rw [show ((((n : ℤ) + 1 : ℤ)) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      exact hdecay
    exact hpos1.congr (fun n => (heven n).symm)
/-- **Pointwise elliptic characterization, UNCONDITIONAL for solutions.**

For a positive classical solution `(u,v)` and an interior time `t ∈ (0,T)`, at
every interior point `x ∈ (0,1)`,

  `intervalNeumannResolverR p (u t) ⟨x,…⟩ = intervalDomainLift (v t) x`. -/
theorem solution_v_eq_resolver_pointwise_of_solution_interior
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    intervalNeumannResolverR p (u t) ⟨x, Set.Ioo_subset_Icc_self hx⟩ =
      intervalDomainLift (v t) x := by
  classical
  -- regularity conjuncts for `v(·,t)`.
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have h7 := (hreg.2.2.2.2.1 t ht).2
  obtain ⟨hC2v, hbc0, hbc1⟩ := h7
  have h6 := (hreg.2.2.2.1 t ht).2
  obtain ⟨htend0, htend1⟩ := h6
  -- the continuous global representative `F` of `lift (v t)`.
  set F : ℝ → ℝ := liftRepr (v t) with hFdef
  have hVcontOn : ContinuousOn (intervalDomainLift (v t)) (Set.Icc (0:ℝ) 1) :=
    hC2v.continuousOn
  have hFcont : Continuous F := liftRepr_continuous hVcontOn
  -- `F` agrees with `lift (v t)` on `[0,1]`.
  have hFeqOn : ∀ y ∈ Set.Icc (0:ℝ) 1, F y = intervalDomainLift (v t) y :=
    fun y hy => liftRepr_eq_on_Icc hy
  -- (hFcoeff) cosine coefficients of `F` equal those of `lift (v t)`.
  have hFcoeff : ∀ k, cosineCoeffs F k = cosineCoeffs (intervalDomainLift (v t)) k :=
    fun k => cosineCoeffs_liftRepr k
  -- (hFsum) `ℓ¹` summability of the even-reflection Fourier coefficients of `F`,
  -- via the C²-Neumann data of the genuine lift `g := lift (v t)`.
  have hFsum : Summable (fun n : ℤ => fourierCoeff (reflCircle F) n) :=
    fourierCoeff_reflCircle_summable_of_repr hFcont hC2v hFeqOn htend0 htend1 hbc0 hbc1
  -- (hRsum) resolver-side summability, holds for solutions.
  have hRsum : Summable fun k : ℕ =>
      (intervalNeumannResolverCoeff p (u t) k).re * unitIntervalCosineMode k x :=
    solution_resolver_cosineSeries_summable hsol ht x
  -- (hFeq) `F` equals the lift at the interior point `x`.
  have hFeq : F x = intervalDomainLift (v t) x :=
    hFeqOn x (Set.Ioo_subset_Icc_self hx)
  -- feed the conditional pointwise characterization.
  exact Chemotaxis.IntervalEllipticCharacterization.solution_v_eq_resolver_pointwise
    hsol ht F hFcont hFcoeff hFsum hx hFeq hRsum
/-- **Local Lipschitz of `x ↦ x^γ` on a bounded positive interval `[δ,M]`
(`δ > 0`).**  For `a, b ∈ [δ,M]`, `|a^γ − b^γ| ≤ L·|a−b|` with
`L = γ·(δ^(γ−1) + M^(γ−1))`.  Proof: MVT on the convex `Icc δ M`, where
`(·)^γ` has derivative `γ·x^(γ−1)` (well-defined since `x ≥ δ > 0`), bounded by
`L` (the derivative is monotone in the sign of `γ−1`; both endpoint values are
nonnegative, so their sum dominates). -/
theorem rpow_lipschitz_on_pos_Icc
    {γ δ M : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) {a b : ℝ}
    (ha : a ∈ Set.Icc δ M) (hb : b ∈ Set.Icc δ M) :
    |a ^ γ - b ^ γ| ≤ γ * (δ ^ (γ - 1) + M ^ (γ - 1)) * |a - b| := by
  set L : ℝ := γ * (δ ^ (γ - 1) + M ^ (γ - 1)) with hL
  -- the derivative bound on `Icc δ M`.
  have hbound : ∀ x ∈ Set.Icc δ M, ‖γ * x ^ (γ - 1)‖ ≤ L := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hδ hx.1
    have hxle : x ≤ M := hx.2
    have hδle : δ ≤ x := hx.1
    have hMpos : 0 < M := lt_of_lt_of_le hxpos hxle
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    -- `x^(γ-1) ≤ δ^(γ-1) + M^(γ-1)` for `x ∈ [δ,M]`, both cases of the sign of `γ-1`.
    have hxbound : x ^ (γ - 1) ≤ δ ^ (γ - 1) + M ^ (γ - 1) := by
      rcases le_or_gt 1 γ with hγ1 | hγ1
      · -- `γ-1 ≥ 0`: `x^(γ-1)` increasing, `≤ M^(γ-1)`.
        have hmono : x ^ (γ - 1) ≤ M ^ (γ - 1) :=
          Real.rpow_le_rpow hxpos.le hxle (by linarith)
        have hδnn : 0 ≤ δ ^ (γ - 1) := by positivity
        linarith
      · -- `γ-1 < 0`: `x^(γ-1)` decreasing, `≤ δ^(γ-1)`.
        have hmono : x ^ (γ - 1) ≤ δ ^ (γ - 1) :=
          Real.rpow_le_rpow_of_nonpos hδ hδle (by linarith)
        have hMnn : 0 ≤ M ^ (γ - 1) := by positivity
        linarith
    have : γ * x ^ (γ - 1) ≤ γ * (δ ^ (γ - 1) + M ^ (γ - 1)) :=
      mul_le_mul_of_nonneg_left hxbound hγ.le
    rwa [hL]
  -- MVT on the convex set `Icc δ M`.
  have hconv : Convex ℝ (Set.Icc δ M) := convex_Icc δ M
  have hderiv : ∀ x ∈ Set.Icc δ M,
      HasDerivWithinAt (fun y : ℝ => y ^ γ) (γ * x ^ (γ - 1)) (Set.Icc δ M) x := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ hx.1)
    exact (Real.hasDerivAt_rpow_const (Or.inl hxne)).hasDerivWithinAt
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hb ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt
/-- A uniform positive lower bound and upper bound on `lift (u t)` over `[0,1]`,
for a positive classical solution at an interior time (continuity on the compact
`[0,1]` + closed-domain positivity `u_pos'`). -/
theorem lift_u_bounded_pos
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ M : ℝ, 0 < δ ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, intervalDomainLift (u t) x ∈ Set.Icc δ M := by
  classical
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hC2u := (hreg.2.2.2.2.1 t ht).1.1
  have hcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0:ℝ) 1) :=
    hC2u.continuousOn
  have hne : (Set.Icc (0:ℝ) 1).Nonempty := ⟨0, by constructor <;> norm_num⟩
  -- positivity of `lift (u t)` on `[0,1]`.
  have hpos : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 < intervalDomainLift (u t) x := by
    intro x hx
    have : intervalDomainLift (u t) x = u t ⟨x, hx⟩ := by
      simp only [intervalDomainLift, hx, dif_pos]
    rw [this]; exact hsol.u_pos_prime ht.1 ht.2
  -- min and max on the compact `[0,1]`.
  obtain ⟨xmin, hxmin_mem, hxmin⟩ :=
    isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨xmax, hxmax_mem, hxmax⟩ :=
    isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨intervalDomainLift (u t) xmin, intervalDomainLift (u t) xmax,
    hpos xmin hxmin_mem, ?_⟩
  intro x hx
  exact ⟨isMinOn_iff.mp hxmin x hx, isMaxOn_iff.mp hxmax x hx⟩
/-- The source-difference coefficient `ℓ²` energy is `≤ 4·∫₀¹ (ν u₁^γ − ν u₂^γ)²`.
The two source coefficient sequences are real (`ofReal`), so their difference's
norm-square is `(re of the difference)²`, which is the squared Neumann cosine
coefficient of the (real) source difference `g := ν·(lift u₁^γ − lift u₂^γ)`;
cosine-Bessel (`unitIntervalNeumannCosineCoeff_l2_bound`) bounds the sum by
`4·∫₀¹ g²`. -/
theorem sourceCoeff_diff_energy_le_integral
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {t : ℝ} (ht₁ : t ∈ Set.Ioo (0 : ℝ) T₁) (ht₂ : t ∈ Set.Ioo (0 : ℝ) T₂) :
    coeffL2Energy
        (fun k : ℕ => intervalNeumannResolverSourceCoeff p (u₁ t) k -
          intervalNeumannResolverSourceCoeff p (u₂ t) k)
      ≤ 4 * ∫ x in (0:ℝ)..1,
          (p.ν * intervalDomainLift (u₁ t) x ^ p.γ
            - p.ν * intervalDomainLift (u₂ t) x ^ p.γ) ^ 2 := by
  classical
  set g : ℝ → ℝ := fun x =>
    p.ν * intervalDomainLift (u₁ t) x ^ p.γ - p.ν * intervalDomainLift (u₂ t) x ^ p.γ
    with hg
  set f : ℝ → ℂ := fun x => ((g x : ℝ) : ℂ) with hf
  -- `g` is continuous on `[0,1]` (difference of continuous sources).
  have hg1 : ContinuousOn (fun x : ℝ => p.ν * intervalDomainLift (u₁ t) x ^ p.γ)
      (Set.Icc (0:ℝ) 1) := by
    have := source_continuousOn_Icc hsol₁ ht₁; exact this
  have hg2 : ContinuousOn (fun x : ℝ => p.ν * intervalDomainLift (u₂ t) x ^ p.γ)
      (Set.Icc (0:ℝ) 1) := by
    have := source_continuousOn_Icc hsol₂ ht₂; exact this
  have hgcont : ContinuousOn g (Set.Icc (0:ℝ) 1) := hg1.sub hg2
  have hfcontOn : ContinuousOn f (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact Complex.continuous_ofReal.comp_continuousOn hgcont
  have hfint : IntervalIntegrable f volume 0 1 := hfcontOn.intervalIntegrable
  have hfsq : IntervalIntegrable (fun x : ℝ => ‖f x‖ ^ 2) volume 0 1 :=
    ((hfcontOn.norm).pow 2).intervalIntegrable
  have hL2 : MemLp (unitIntervalEvenReflection f) 2
      (volume.restrict (Set.Ioc (-1:ℝ) 1)) :=
    evenReflection_memLp_two_of_continuousOn hgcont
  -- cosine-Bessel: `∑ (cosineCoeff f)² ≤ 4·∫ ‖f‖²`.
  obtain ⟨hsum, hnorm_le⟩ := unitIntervalNeumannCosineCoeff_l2_bound hfint hL2 hfsq
  -- identify `(Δsource).re` with the cosine coefficient of `f` and `‖f‖² = g²`.
  have hre : ∀ k : ℕ,
      (intervalNeumannResolverSourceCoeff p (u₁ t) k -
        intervalNeumannResolverSourceCoeff p (u₂ t) k).re
        = unitIntervalNeumannCosineCoeff f k := by
    intro k
    have h1 : (intervalNeumannResolverSourceCoeff p (u₁ t) k).re
        = unitIntervalNeumannCosineCoeff
            (fun x => ((p.ν * intervalDomainLift (u₁ t) x ^ p.γ : ℝ) : ℂ)) k := by
      simp only [intervalNeumannResolverSourceCoeff, Complex.ofReal_re]
    have h2 : (intervalNeumannResolverSourceCoeff p (u₂ t) k).re
        = unitIntervalNeumannCosineCoeff
            (fun x => ((p.ν * intervalDomainLift (u₂ t) x ^ p.γ : ℝ) : ℂ)) k := by
      simp only [intervalNeumannResolverSourceCoeff, Complex.ofReal_re]
    rw [Complex.sub_re, h1, h2]
    -- linearity of the (real) Neumann cosine coefficient in the source.
    simp only [unitIntervalNeumannCosineCoeff,
      Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff, hf, hg]
    have hcos_cont : ∀ m : ℕ, ContinuousOn
        (fun x : ℝ => (Real.cos ((m:ℝ) * Real.pi * x) : ℂ)) (Set.uIcc (0:ℝ) 1) :=
      fun m => (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (by fun_prop))).continuousOn
    have hII1 : ∀ m : ℕ, IntervalIntegrable
        (fun x : ℝ => (Real.cos ((m:ℝ) * Real.pi * x) : ℂ) *
          ((p.ν * intervalDomainLift (u₁ t) x ^ p.γ : ℝ) : ℂ)) volume 0 1 := by
      intro m
      refine ((hcos_cont m).mul ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact Complex.continuous_ofReal.comp_continuousOn hg1
    have hII2 : ∀ m : ℕ, IntervalIntegrable
        (fun x : ℝ => (Real.cos ((m:ℝ) * Real.pi * x) : ℂ) *
          ((p.ν * intervalDomainLift (u₂ t) x ^ p.γ : ℝ) : ℂ)) volume 0 1 := by
      intro m
      refine ((hcos_cont m).mul ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact Complex.continuous_ofReal.comp_continuousOn hg2
    have hlin : ∀ m : ℕ,
        ((∫ x in (0:ℝ)..1, (Real.cos ((m:ℝ) * Real.pi * x) : ℂ) *
            ((p.ν * intervalDomainLift (u₁ t) x ^ p.γ : ℝ) : ℂ)).re)
          - ((∫ x in (0:ℝ)..1, (Real.cos ((m:ℝ) * Real.pi * x) : ℂ) *
            ((p.ν * intervalDomainLift (u₂ t) x ^ p.γ : ℝ) : ℂ)).re)
          = (∫ x in (0:ℝ)..1, (Real.cos ((m:ℝ) * Real.pi * x) : ℂ) *
            ((p.ν * intervalDomainLift (u₁ t) x ^ p.γ
              - p.ν * intervalDomainLift (u₂ t) x ^ p.γ : ℝ) : ℂ)).re := by
      intro m
      rw [← Complex.sub_re, ← intervalIntegral.integral_sub (hII1 m) (hII2 m)]
      congr 1; apply intervalIntegral.integral_congr; intro x _; push_cast; ring
    rcases eq_or_ne k 0 with hk | hk
    · subst hk; exact hlin 0
    · simp only [if_neg hk]; rw [← mul_sub, hlin k]
  -- now bound the energy.
  rw [coeffL2Energy]
  have hcongr : (fun k : ℕ => ‖intervalNeumannResolverSourceCoeff p (u₁ t) k -
        intervalNeumannResolverSourceCoeff p (u₂ t) k‖ ^ 2)
      = fun k : ℕ => (unitIntervalNeumannCosineCoeff f k) ^ 2 := by
    funext k
    have him : (intervalNeumannResolverSourceCoeff p (u₁ t) k -
        intervalNeumannResolverSourceCoeff p (u₂ t) k).im = 0 := by
      simp [intervalNeumannResolverSourceCoeff, Complex.sub_im]
    rw [Complex.sq_norm, Complex.normSq_apply, him, hre k]; ring
  rw [hcongr]
  -- `∑ (cosineCoeff f)² = TsumEnergy = (TsumNorm)² ≤ (2 sqrt I)² = 4 I`.
  have hI_nonneg : 0 ≤ ∫ x in (0:ℝ)..1, ‖f x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  have hEnergy_eq : (∑' k : ℕ, (unitIntervalNeumannCosineCoeff f k) ^ 2)
      = (unitIntervalCosineL2TsumNorm (unitIntervalNeumannCosineCoeff f)) ^ 2 := by
    rw [unitIntervalCosineL2TsumNorm, Real.sq_sqrt]
    · rfl
    · exact tsum_nonneg (fun k => sq_nonneg _)
  rw [hEnergy_eq]
  have hfg : (∫ x in (0:ℝ)..1, ‖f x‖ ^ 2)
      = ∫ x in (0:ℝ)..1, (p.ν * intervalDomainLift (u₁ t) x ^ p.γ
          - p.ν * intervalDomainLift (u₂ t) x ^ p.γ) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x _
    change ‖((g x : ℝ) : ℂ)‖ ^ 2 = (p.ν * intervalDomainLift (u₁ t) x ^ p.γ
          - p.ν * intervalDomainLift (u₂ t) x ^ p.γ) ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hg]
  rw [hfg] at hnorm_le
  -- `TsumNorm ≤ 2 sqrt I`, square both sides.
  have hnn : 0 ≤ unitIntervalCosineL2TsumNorm (unitIntervalNeumannCosineCoeff f) :=
    Real.sqrt_nonneg _
  calc (unitIntervalCosineL2TsumNorm (unitIntervalNeumannCosineCoeff f)) ^ 2
      ≤ (2 * Real.sqrt (∫ x in (0:ℝ)..1, (p.ν * intervalDomainLift (u₁ t) x ^ p.γ
          - p.ν * intervalDomainLift (u₂ t) x ^ p.γ) ^ 2)) ^ 2 := by
        exact pow_le_pow_left₀ hnn hnorm_le 2
    _ = 4 * ∫ x in (0:ℝ)..1, (p.ν * intervalDomainLift (u₁ t) x ^ p.γ
          - p.ν * intervalDomainLift (u₂ t) x ^ p.γ) ^ 2 := by
        have hInonneg : 0 ≤ ∫ x in (0:ℝ)..1, (p.ν * intervalDomainLift (u₁ t) x ^ p.γ
            - p.ν * intervalDomainLift (u₂ t) x ^ p.γ) ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
        rw [mul_pow, Real.sq_sqrt hInonneg]; ring
/-- The source-difference `L²` mass is bounded by `(ν L)²·E_u`, where `L` is the
local Lipschitz constant of `x ↦ x^γ` on the common bounded positive range of the
two solutions and `E_u = ∫₀¹ (u₁ − u₂)²`. -/
theorem source_integral_le_Eu
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {t : ℝ} (ht₁ : t ∈ Set.Ioo (0 : ℝ) T₁) (ht₂ : t ∈ Set.Ioo (0 : ℝ) T₂) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∫ x in (0:ℝ)..1, (p.ν * intervalDomainLift (u₁ t) x ^ p.γ
        - p.ν * intervalDomainLift (u₂ t) x ^ p.γ) ^ 2)
        ≤ (p.ν * L) ^ 2 *
          intervalDomainClassicalL2DifferenceEnergyU u₁ u₂ t := by
  classical
  -- common bounded positive range `[δ, M]`.
  obtain ⟨δ₁, M₁, hδ₁, hb₁⟩ := lift_u_bounded_pos hsol₁ ht₁
  obtain ⟨δ₂, M₂, hδ₂, hb₂⟩ := lift_u_bounded_pos hsol₂ ht₂
  set δ : ℝ := min δ₁ δ₂ with hδdef
  set M : ℝ := max M₁ M₂ with hMdef
  have hδpos : 0 < δ := lt_min hδ₁ hδ₂
  have hmem₁ : ∀ x ∈ Set.Icc (0:ℝ) 1, intervalDomainLift (u₁ t) x ∈ Set.Icc δ M := by
    intro x hx
    obtain ⟨hl, hr⟩ := hb₁ x hx
    exact ⟨le_trans (min_le_left _ _) hl, le_trans hr (le_max_left _ _)⟩
  have hmem₂ : ∀ x ∈ Set.Icc (0:ℝ) 1, intervalDomainLift (u₂ t) x ∈ Set.Icc δ M := by
    intro x hx
    obtain ⟨hl, hr⟩ := hb₂ x hx
    exact ⟨le_trans (min_le_right _ _) hl, le_trans hr (le_max_right _ _)⟩
  have hMpos : 0 < M := by
    have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    have hmem := hmem₁ 0 h0
    have hδM : δ ≤ M := le_trans hmem.1 hmem.2
    linarith
  set L : ℝ := p.γ * (δ ^ (p.γ - 1) + M ^ (p.γ - 1)) with hLdef
  have hLnonneg : 0 ≤ L := by
    rw [hLdef]
    have h1 : 0 ≤ δ ^ (p.γ - 1) := Real.rpow_nonneg hδpos.le _
    have h2 : 0 ≤ M ^ (p.γ - 1) := Real.rpow_nonneg hMpos.le _
    have := p.hγ.le
    positivity
  refine ⟨L, hLnonneg, ?_⟩
  -- pointwise bound on `[0,1]`: `(νu₁^γ − νu₂^γ)² ≤ (νL)²·(u₁−u₂)²`.
  have hptwise : ∀ x ∈ Set.Icc (0:ℝ) 1,
      (p.ν * intervalDomainLift (u₁ t) x ^ p.γ
        - p.ν * intervalDomainLift (u₂ t) x ^ p.γ) ^ 2
      ≤ (p.ν * L) ^ 2 *
        (intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x) ^ 2 := by
    intro x hxIcc
    have hlip := rpow_lipschitz_on_pos_Icc p.hγ hδpos (hmem₁ x hxIcc) (hmem₂ x hxIcc)
    -- `|u₁^γ − u₂^γ| ≤ L |u₁ − u₂|`; multiply by `ν ≥ 0`, square.
    -- `(u₁^γ − u₂^γ)² ≤ L²·(u₁−u₂)²` from `|·| ≤ L|·|`.
    have habs : |intervalDomainLift (u₁ t) x ^ p.γ - intervalDomainLift (u₂ t) x ^ p.γ|
        ≤ L * |intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x| := hlip
    have hsq := mul_self_le_mul_self (abs_nonneg _) habs
    have hsq2 : (intervalDomainLift (u₁ t) x ^ p.γ - intervalDomainLift (u₂ t) x ^ p.γ) ^ 2
        ≤ L ^ 2 * (intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x) ^ 2 := by
      rw [← sq_abs (intervalDomainLift (u₁ t) x ^ p.γ - intervalDomainLift (u₂ t) x ^ p.γ),
          ← sq_abs (intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x)]
      calc |intervalDomainLift (u₁ t) x ^ p.γ - intervalDomainLift (u₂ t) x ^ p.γ| ^ 2
          = |intervalDomainLift (u₁ t) x ^ p.γ - intervalDomainLift (u₂ t) x ^ p.γ| *
            |intervalDomainLift (u₁ t) x ^ p.γ - intervalDomainLift (u₂ t) x ^ p.γ| := by ring
        _ ≤ (L * |intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x|) *
            (L * |intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x|) := hsq
        _ = L ^ 2 * |intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x| ^ 2 := by ring
    -- combine with the `ν` factor.
    have hνsq : (0:ℝ) ≤ p.ν ^ 2 := by positivity
    calc (p.ν * intervalDomainLift (u₁ t) x ^ p.γ
            - p.ν * intervalDomainLift (u₂ t) x ^ p.γ) ^ 2
        = p.ν ^ 2 *
            (intervalDomainLift (u₁ t) x ^ p.γ - intervalDomainLift (u₂ t) x ^ p.γ) ^ 2 := by
          ring
      _ ≤ p.ν ^ 2 *
            (L ^ 2 * (intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 hνsq
      _ = (p.ν * L) ^ 2 *
            (intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x) ^ 2 := by ring
  -- integrate the pointwise bound; `E_u = ∫₀¹ lift((u₁−u₂)²) = ∫₀¹ (lift u₁ − lift u₂)²`.
  have hEu : intervalDomainClassicalL2DifferenceEnergyU u₁ u₂ t
      = ∫ x in (0:ℝ)..1,
        (intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x) ^ 2 := by
    unfold intervalDomainClassicalL2DifferenceEnergyU
    change intervalDomainIntegral (fun x => (u₁ t x - u₂ t x) ^ 2)
      = ∫ x in (0:ℝ)..1, (intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x) ^ 2
    unfold intervalDomainIntegral
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    simp only [intervalDomainLift, hx, dif_pos]
  rw [hEu, ← intervalIntegral.integral_const_mul]
  -- monotonicity of the integral under the a.e. pointwise bound.
  refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
  · -- integrability of LHS (continuous on uIcc).
    have hc1 := source_continuousOn_Icc hsol₁ ht₁
    have hc2 := source_continuousOn_Icc hsol₂ ht₂
    have : ContinuousOn (fun x => (p.ν * intervalDomainLift (u₁ t) x ^ p.γ
        - p.ν * intervalDomainLift (u₂ t) x ^ p.γ) ^ 2) (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact ((hc1.sub hc2).pow 2)
    exact this.intervalIntegrable
  · -- integrability of RHS.
    have hreg1 := hsol₁.regularity
    have hreg2 := hsol₂.regularity
    have hcu1 : ContinuousOn (intervalDomainLift (u₁ t)) (Set.Icc (0:ℝ) 1) :=
      ((hreg1.2.2.2.2.1 t ht₁).1.1).continuousOn
    have hcu2 : ContinuousOn (intervalDomainLift (u₂ t)) (Set.Icc (0:ℝ) 1) :=
      ((hreg2.2.2.2.2.1 t ht₂).1.1).continuousOn
    have : ContinuousOn (fun x => (p.ν * L) ^ 2 *
        (intervalDomainLift (u₁ t) x - intervalDomainLift (u₂ t) x) ^ 2)
        (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact continuousOn_const.mul ((hcu1.sub hcu2).pow 2)
    exact this.intervalIntegrable
  · exact hptwise
/-- **Static L² control of the `v`-difference value by `E_u`.**

For two positive classical solutions sharing parameters and an interior time
`τ ∈ (0,T₁) ∩ (0,T₂)`,

  `∫₀¹ (lift(v₁ τ) − lift(v₂ τ))² dx
     ≤ C · intervalDomainClassicalL2DifferenceEnergyU u₁ u₂ τ`,

with `C = (∑ₖ weightₖ²) · 4 · (ν L)²` (the resolver value-weight ℓ²-mass, the
cosine-Bessel factor `4`, and the `x↦x^γ` Lipschitz constant `L`).  Route: step (1)
`v_i = R(u_i)` pointwise on `(0,1)`; the sup resolver-Lipschitz bound
`intervalNeumannResolverR_sup_lipschitz`; sup→L² on the unit interval; and
`sourceCoeff_diff_energy_le_integral` + `source_integral_le_Eu`. -/
theorem static_v_value_L2_le_Eu
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂)
    {τ : ℝ} (hτ₁ : τ ∈ Set.Ioo (0 : ℝ) T₁) (hτ₂ : τ ∈ Set.Ioo (0 : ℝ) T₂) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∫ x in (0:ℝ)..1,
        (intervalDomainLift (v₁ τ) x - intervalDomainLift (v₂ τ) x) ^ 2)
        ≤ C * intervalDomainClassicalL2DifferenceEnergyU u₁ u₂ τ := by
  classical
  set Csup2 : ℝ := (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2)) ^ 2
    with hCsup2
  set A : ℕ → ℂ := fun k => intervalNeumannResolverSourceCoeff p (u₁ τ) k -
    intervalNeumannResolverSourceCoeff p (u₂ τ) k with hA
  have hCsup2_nn : 0 ≤ Csup2 := by rw [hCsup2]; positivity
  have hCe_nn : 0 ≤ coeffL2Energy A := by
    unfold coeffL2Energy; exact tsum_nonneg (fun k => by positivity)
  have hsrc := source_resolverCoeff_re_sq_summable hsol₁ hsol₂ hτ₁ hτ₂
  -- const bound `B := Csup² · coeffL2Energy A`.
  set B : ℝ := Csup2 * coeffL2Energy A with hB
  -- interior pointwise: `(lift v₁ − lift v₂)² ≤ B` for `x ∈ (0,1)`.
  have hpt : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      (intervalDomainLift (v₁ τ) x - intervalDomainLift (v₂ τ) x) ^ 2 ≤ B := by
    intro x hxIoo
    have h1 := solution_v_eq_resolver_pointwise_of_solution_interior hsol₁ hτ₁ hxIoo
    have h2 := solution_v_eq_resolver_pointwise_of_solution_interior hsol₂ hτ₂ hxIoo
    have hsum₁ := solution_resolver_cosineSeries_summable hsol₁ hτ₁ x
    have hsum₂ := solution_resolver_cosineSeries_summable hsol₂ hτ₂ x
    have hbound := intervalNeumannResolverR_sup_lipschitz p (u₁ τ) (u₂ τ) hsrc
      ⟨x, Set.Ioo_subset_Icc_self hxIoo⟩ hsum₁ hsum₂
    rw [← h1, ← h2]
    have hge : |intervalNeumannResolverR p (u₁ τ) ⟨x, Set.Ioo_subset_Icc_self hxIoo⟩ -
        intervalNeumannResolverR p (u₂ τ) ⟨x, Set.Ioo_subset_Icc_self hxIoo⟩|
        ≤ Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2) *
          coeffL2Norm A := hbound
    have hsq := mul_self_le_mul_self (abs_nonneg _) hge
    rw [← sq_abs]
    calc |intervalNeumannResolverR p (u₁ τ) ⟨x, Set.Ioo_subset_Icc_self hxIoo⟩ -
            intervalNeumannResolverR p (u₂ τ) ⟨x, Set.Ioo_subset_Icc_self hxIoo⟩| ^ 2
        = |intervalNeumannResolverR p (u₁ τ) ⟨x, Set.Ioo_subset_Icc_self hxIoo⟩ -
            intervalNeumannResolverR p (u₂ τ) ⟨x, Set.Ioo_subset_Icc_self hxIoo⟩| *
          |intervalNeumannResolverR p (u₁ τ) ⟨x, Set.Ioo_subset_Icc_self hxIoo⟩ -
            intervalNeumannResolverR p (u₂ τ) ⟨x, Set.Ioo_subset_Icc_self hxIoo⟩| := by ring
      _ ≤ (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2) * coeffL2Norm A) *
          (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2) * coeffL2Norm A) := hsq
      _ = B := by
          have hWnn : 0 ≤ ∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2 :=
            tsum_nonneg (fun k => sq_nonneg _)
          rw [hB, hCsup2]
          unfold coeffL2Norm
          rw [Real.sq_sqrt hWnn,
            show (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2) *
                Real.sqrt (coeffL2Energy A)) *
              (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2) *
                Real.sqrt (coeffL2Energy A))
              = (Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2) *
                  Real.sqrt (∑' k : ℕ, (intervalNeumannResolverWeight p k) ^ 2)) *
                (Real.sqrt (coeffL2Energy A) * Real.sqrt (coeffL2Energy A)) by ring,
            Real.mul_self_sqrt hWnn, Real.mul_self_sqrt hCe_nn]
  -- pass to the integral: integrand `≤ B` a.e. on `[0,1]` (interior is co-null).
  have hintLHS : IntervalIntegrable
      (fun x => (intervalDomainLift (v₁ τ) x - intervalDomainLift (v₂ τ) x) ^ 2) volume 0 1 := by
    have hc1 : ContinuousOn (intervalDomainLift (v₁ τ)) (Set.Icc (0:ℝ) 1) :=
      ((hsol₁.regularity.2.2.2.2.1 τ hτ₁).2.1).continuousOn
    have hc2 : ContinuousOn (intervalDomainLift (v₂ τ)) (Set.Icc (0:ℝ) 1) :=
      ((hsol₂.regularity.2.2.2.2.1 τ hτ₂).2.1).continuousOn
    have : ContinuousOn (fun x => (intervalDomainLift (v₁ τ) x -
        intervalDomainLift (v₂ τ) x) ^ 2) (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact (hc1.sub hc2).pow 2
    exact this.intervalIntegrable
  have hle_int : (∫ x in (0:ℝ)..1,
        (intervalDomainLift (v₁ τ) x - intervalDomainLift (v₂ τ) x) ^ 2) ≤ B := by
    have hmono : (∫ x in (0:ℝ)..1,
        (intervalDomainLift (v₁ τ) x - intervalDomainLift (v₂ τ) x) ^ 2)
        ≤ ∫ _ in (0:ℝ)..1, B := by
      refine intervalIntegral.integral_mono_ae_restrict (by norm_num) hintLHS
        (continuous_const.intervalIntegrable 0 1) ?_
      -- the bound holds on `Ioo 0 1`, which is `Icc 0 1` minus the null endpoints.
      refine (ae_restrict_iff' (measurableSet_Icc (a := (0:ℝ)) (b := 1))).2 ?_
      have hnull : volume (insert (0:ℝ) ({(1:ℝ)} : Set ℝ)) = 0 :=
        Set.Finite.measure_zero
          ((Set.finite_singleton (1:ℝ)).insert (0:ℝ)) volume
      refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      push Not at hx
      obtain ⟨hxIcc, hne⟩ := hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra hcon
      push Not at hcon
      obtain ⟨hx0, hx1⟩ := hcon
      exact absurd (hpt x ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0),
        lt_of_le_of_ne hxIcc.2 hx1⟩) (not_le.mpr hne)
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
  -- chain: `B ≤ Csup²·4·∫source² ≤ Csup²·4·(νL)²·E_u`.
  have hEnergy_le := sourceCoeff_diff_energy_le_integral hsol₁ hsol₂ hτ₁ hτ₂
  obtain ⟨L, hLnn, hsrcint⟩ := source_integral_le_Eu hsol₁ hsol₂ hτ₁ hτ₂
  refine ⟨Csup2 * 4 * (p.ν * L) ^ 2, by positivity, ?_⟩
  refine hle_int.trans ?_
  -- `B = Csup²·coeffL2Energy A ≤ Csup²·(4·∫src²) ≤ Csup²·4·(νL)²·E_u`.
  have hstep1 : B ≤ Csup2 * (4 * ∫ x in (0:ℝ)..1,
      (p.ν * intervalDomainLift (u₁ τ) x ^ p.γ
        - p.ν * intervalDomainLift (u₂ τ) x ^ p.γ) ^ 2) := by
    rw [hB]; exact mul_le_mul_of_nonneg_left hEnergy_le hCsup2_nn
  have hEu_nn : 0 ≤ intervalDomainClassicalL2DifferenceEnergyU u₁ u₂ τ :=
    intervalDomainClassicalL2DifferenceEnergyU_nonneg u₁ u₂ τ
  calc B ≤ Csup2 * (4 * ∫ x in (0:ℝ)..1,
        (p.ν * intervalDomainLift (u₁ τ) x ^ p.γ
          - p.ν * intervalDomainLift (u₂ τ) x ^ p.γ) ^ 2) := hstep1
    _ ≤ Csup2 * (4 * ((p.ν * L) ^ 2 *
          intervalDomainClassicalL2DifferenceEnergyU u₁ u₂ τ)) := by
        apply mul_le_mul_of_nonneg_left _ hCsup2_nn
        apply mul_le_mul_of_nonneg_left hsrcint (by norm_num)
    _ = Csup2 * 4 * (p.ν * L) ^ 2 *
          intervalDomainClassicalL2DifferenceEnergyU u₁ u₂ τ := by ring
/-- The resolver spatial-gradient series as a plain real function of `x : ℝ`
(`intervalNeumannResolverRGrad` only reads `x.1`, so this is the same value at
interval points). -/
def resolverGradReal (p : CM2Params) (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ,
    (intervalNeumannResolverCoeff p u k).re *
      (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * x))
lemma resolverGradReal_eq (p : CM2Params) (u : intervalDomainPoint → ℝ)
    (x : intervalDomainPoint) :
    resolverGradReal p u x.1 = intervalNeumannResolverRGrad p u x := rfl
/-- **Strengthened positive initial datum predicate: uniform positive lower bound.**

A faithful PDE-textbook strengthening of `PositiveInitialDatum`: the datum `u₀`
admits a *uniform* positive lower bound `δ₀ > 0` that is independent of the
spatial point.  Stated as a standalone predicate (not folded into
`PositiveInitialDatum` / `initialAdmissible`) so that downstream gluing
theorems that need a *uniform* short-time positivity gap can opt in
selectively without blast-radius to the rest of the existence theory. -/
def IntervalDomainPosDatumLowerBound (u₀ : intervalDomainPoint → ℝ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x : intervalDomainPoint, δ₀ ≤ u₀ x
end
end Chemotaxis.Paper2
end


