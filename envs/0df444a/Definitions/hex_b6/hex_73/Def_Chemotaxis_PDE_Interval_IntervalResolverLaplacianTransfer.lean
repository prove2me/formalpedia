-- Prove2me | Definitions.hex_b6.hex_73.Def_Chemotaxis_PDE_Interval_IntervalResolverLaplacianTransfer
-- name    : Chemotaxis_PDE_Interval_IntervalResolverLaplacianTransfer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:09:41.986957+00:00
-- url     : https://prove2.me/theorems/b673cbd7-e021-5086-8091-197b9019ae7e
-- title:
--   Laplacian and source series for the Neumann resolvent
-- statement:
--   On $[0,1]$, define $L(y)=\sum_{k\ge0}-\lambda_k v_k\cos(k\pi y)$ and $A(y)=\sum_{k\ge0}a_k\cos(k\pi y)$, where $\lambda_k=(k\pi)^2$ and $v_k$ and $a_k$ are the real parts of the Neumann resolvent and source coefficients. Write $R$ for the resolvent value and $\mu>0$ for its parameter. The auxiliary coefficient identity is $\lambda_k v_k=a_k-\mu v_k$ for every $k\ge0$. If there is a constant $C$ such that $|a_k|\le C/(k\pi)^2$ for every $k\ge1$, the source and resolvent value series are absolutely summable at every $y\in[0,1]$, and
--   $$
--   L(y)=\mu R(y)-A(y)\qquad \text{for every }y\in[0,1].
--   $$
--   Under the same decay condition, the real-coordinate gradient series is differentiable at every $y\in[0,1]$ with derivative $L(y)$. For a positive classical solution $(u,v)$ with homogeneous Neumann boundary conditions and any time $\tau\in(0,T)$, the source series formed from $u(\tau,\cdot)$ equals $\nu u(\tau,y)^\gamma$ at every $y\in[0,1]$. The source at such a time is $C^2$ on the closed interval with vanishing first derivative at both endpoints.
--
--   The Laplacian series identifies the derivative of the resolvent gradient, while the source series identifies the elliptic forcing for positive classical solutions. The displayed identity is the pointwise spectral form of the elliptic equation on the closed interval.
-- source:
--   Chemotaxis/PDE/Interval/IntervalResolverLaplacianTransfer.lean, lines 95-521, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ce.hex_fe.Def_Chemotaxis_Paper2_IntervalDomainL2StaticVDifference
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
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverLaplacianTransfer
noncomputable section
open Chemotaxis.Paper2 Chemotaxis.PDE Chemotaxis.IntervalResolverGradientTransfer
/-- **Laplacian-mode value series.**  Termwise second-derivative of the resolver
cosine series:

  `RLap p u y := ∑' k, (v̂_k).re · (−(k π)² · cos(k π y))`. -/
def intervalNeumannResolverRLap (p : CM2Params)
    (u : intervalDomainPoint → ℝ) :
    intervalDomainPoint → ℝ :=
  fun y =>
    ∑' k : ℕ,
      (intervalNeumannResolverCoeff p u k).re *
        (-(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * y.1))
/-- **Source value series.**  Cosine series with the *source* coefficients
`â_k = intervalNeumannResolverSourceCoeff p u k`:

  `sourceValue p u y := ∑' k, (â_k).re · cos(k π y)`. -/
def intervalNeumannResolverSourceValue (p : CM2Params)
    (u : intervalDomainPoint → ℝ) :
    intervalDomainPoint → ℝ :=
  fun y =>
    ∑' k : ℕ,
      (intervalNeumannResolverSourceCoeff p u k).re *
        Real.cos ((k : ℝ) * Real.pi * y.1)
/-- **Source value series ℓ¹-summable at every point**, under
`SourceCoeffQuadraticDecay`.  The decay `|(â_k).re| ≤ C/(kπ)²` gives a uniform
`(C/π²)·1/k²` majorant on each cosine term. -/
theorem intervalNeumannResolverSourceValue_summable_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u) (y : intervalDomainPoint) :
    Summable fun k : ℕ =>
      (intervalNeumannResolverSourceCoeff p u k).re *
        Real.cos ((k : ℝ) * Real.pi * y.1) := by
  classical
  apply Summable.of_norm
  rw [← summable_nat_add_iff 1]
  have hmaj : Summable fun k : ℕ =>
      (hdecay.C / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
    have hp2 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
      have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      simpa using (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).2 this
    exact hp2.mul_left _
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ hmaj
  intro k
  set m : ℕ := k + 1 with hm
  have hm1 : 1 ≤ m := Nat.le_add_left 1 k
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
  have hmpi_pos : (0 : ℝ) < (m : ℝ) * Real.pi := mul_pos hmpos Real.pi_pos
  have hmpi_sq_pos : (0 : ℝ) < ((m : ℝ) * Real.pi) ^ 2 := by positivity
  have hsrc := hdecay.decay m hm1
  have hcos : |Real.cos ((m : ℝ) * Real.pi * y.1)| ≤ 1 := Real.abs_cos_le_one _
  have hstep1 : ‖(intervalNeumannResolverSourceCoeff p u m).re *
        Real.cos ((m : ℝ) * Real.pi * y.1)‖ ≤
      |(intervalNeumannResolverSourceCoeff p u m).re| := by
    rw [Real.norm_eq_abs, abs_mul]
    calc |(intervalNeumannResolverSourceCoeff p u m).re| *
            |Real.cos ((m : ℝ) * Real.pi * y.1)|
        ≤ |(intervalNeumannResolverSourceCoeff p u m).re| * 1 :=
          mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ = |(intervalNeumannResolverSourceCoeff p u m).re| := mul_one _
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk1pos : (0 : ℝ) < ((k : ℝ) + 1) := by positivity
  have hmcast : (m : ℝ) = (k : ℝ) + 1 := by rw [hm]; push_cast; ring
  have htarget : hdecay.C / ((m : ℝ) * Real.pi) ^ 2 =
      hdecay.C / Real.pi ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [hmcast]
    have hne : ((k : ℝ) + 1) ≠ 0 := ne_of_gt hk1pos
    field_simp
  calc ‖(intervalNeumannResolverSourceCoeff p u m).re *
            Real.cos ((m : ℝ) * Real.pi * y.1)‖
      ≤ |(intervalNeumannResolverSourceCoeff p u m).re| := hstep1
    _ ≤ hdecay.C / ((m : ℝ) * Real.pi) ^ 2 := hsrc
    _ = hdecay.C / Real.pi ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := htarget
/-- **Resolver value series ℓ¹-summable at every point**, under
`SourceCoeffQuadraticDecay`.  Needed for `tsum`-arithmetic in the elliptic
identity below. -/
theorem intervalNeumannResolverR_value_summable_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u) (y : intervalDomainPoint) :
    Summable fun k : ℕ =>
      (intervalNeumannResolverCoeff p u k).re *
        unitIntervalCosineMode k y.1 := by
  classical
  apply Summable.of_norm
  rw [← summable_nat_add_iff 1]
  have hmaj : Summable fun k : ℕ =>
      (hdecay.C / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
    have hp2 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
      have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      simpa using (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).2 this
    exact hp2.mul_left _
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ hmaj
  intro k
  set m : ℕ := k + 1 with hm
  have hm1 : 1 ≤ m := Nat.le_add_left 1 k
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
  have hmpi_pos : (0 : ℝ) < (m : ℝ) * Real.pi := mul_pos hmpos Real.pi_pos
  have hmpi_sq_pos : (0 : ℝ) < ((m : ℝ) * Real.pi) ^ 2 := by positivity
  have hden_pos : 0 < p.μ + unitIntervalNeumannSpectrum.eigenvalue m :=
    intervalNeumannResolver_denom_pos p m
  have hlam : unitIntervalNeumannSpectrum.eigenvalue m = (m : ℝ) ^ 2 * Real.pi ^ 2 := rfl
  have hdenlow : ((m : ℝ) * Real.pi) ^ 2 ≤ p.μ + unitIntervalNeumannSpectrum.eigenvalue m := by
    rw [hlam]; nlinarith [p.hμ.le, sq_nonneg ((m:ℝ) * Real.pi)]
  have hsrc := hdecay.decay m hm1
  have hcos : |unitIntervalCosineMode m y.1| ≤ 1 := by
    unfold unitIntervalCosineMode; exact Real.abs_cos_le_one _
  -- `|v̂_m| ≤ |â_m|/(μ+λ_m) ≤ (C/(mπ)²)/(μ+λ_m) ≤ (C/(mπ)²)/(mπ)²` for sharp form;
  -- here we use the slightly cruder bound: `1/(μ+λ_m) ≤ 1/(mπ)²` so `|v̂_m|`
  -- is dominated by `C/(mπ)² · 1/(mπ)² · (mπ)² = C/(mπ)²` after cancelling.
  -- Cleaner: directly bound `|v̂_m| ≤ |â_m| · 1/(mπ)² ≤ (C/(mπ)²) · 1/(mπ)²`, then
  -- use `(mπ)² ≥ π² > 1` for `m ≥ 1` (since `π > 1`) — but π > 1 is a Mathlib fact
  -- so this works.  We take the simpler route via `inv_le_one_of_one_le₀`.
  have hres_abs : |(intervalNeumannResolverCoeff p u m).re| ≤
      hdecay.C / ((m : ℝ) * Real.pi) ^ 2 / ((m : ℝ) * Real.pi) ^ 2 := by
    rw [resolverCoeff_re_eq, abs_div, abs_of_pos hden_pos]
    have hden_inv : 1 / (p.μ + unitIntervalNeumannSpectrum.eigenvalue m)
        ≤ 1 / ((m : ℝ) * Real.pi) ^ 2 :=
      one_div_le_one_div_of_le hmpi_sq_pos hdenlow
    rw [div_eq_mul_one_div, div_eq_mul_one_div (hdecay.C / ((m : ℝ) * Real.pi) ^ 2)]
    apply mul_le_mul hsrc hden_inv (by positivity)
      (by have := hdecay.C_nonneg; positivity)
  -- collapse `((C/(mπ)²)/(mπ)²) ≤ C/(mπ)²` via `(mπ)² ≥ 1` (since `m·π ≥ 1·π > 1`).
  have hmpi_ge_one : (1 : ℝ) ≤ ((m : ℝ) * Real.pi) ^ 2 := by
    have hpi_ge : (1 : ℝ) ≤ Real.pi := Real.pi_gt_three.le.trans' (by norm_num)
    have hmge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have : (1 : ℝ) ≤ (m : ℝ) * Real.pi := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (m : ℝ) * Real.pi :=
              mul_le_mul hmge hpi_ge (by norm_num) (by linarith)
    nlinarith [this]
  have hcollapse : hdecay.C / ((m : ℝ) * Real.pi) ^ 2 / ((m : ℝ) * Real.pi) ^ 2 ≤
      hdecay.C / ((m : ℝ) * Real.pi) ^ 2 := by
    have hC : 0 ≤ hdecay.C / ((m : ℝ) * Real.pi) ^ 2 := by
      apply div_nonneg hdecay.C_nonneg; positivity
    -- `a/b ≤ a` iff `b ≥ 1` and `a ≥ 0`.
    rw [div_le_iff₀ hmpi_sq_pos]
    calc hdecay.C / ((m : ℝ) * Real.pi) ^ 2
        = hdecay.C / ((m : ℝ) * Real.pi) ^ 2 * 1 := (mul_one _).symm
      _ ≤ hdecay.C / ((m : ℝ) * Real.pi) ^ 2 * ((m : ℝ) * Real.pi) ^ 2 :=
            mul_le_mul_of_nonneg_left hmpi_ge_one hC
  have hprod : ‖(intervalNeumannResolverCoeff p u m).re *
        unitIntervalCosineMode m y.1‖
      ≤ |(intervalNeumannResolverCoeff p u m).re| := by
    rw [Real.norm_eq_abs, abs_mul]
    calc |(intervalNeumannResolverCoeff p u m).re| * |unitIntervalCosineMode m y.1|
        ≤ |(intervalNeumannResolverCoeff p u m).re| * 1 :=
          mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ = |(intervalNeumannResolverCoeff p u m).re| := mul_one _
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk1pos : (0 : ℝ) < ((k : ℝ) + 1) := by positivity
  have hmcast : (m : ℝ) = (k : ℝ) + 1 := by rw [hm]; push_cast; ring
  have htarget : hdecay.C / ((m : ℝ) * Real.pi) ^ 2 =
      hdecay.C / Real.pi ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [hmcast]
    have hne : ((k : ℝ) + 1) ≠ 0 := ne_of_gt hk1pos
    field_simp
  calc ‖(intervalNeumannResolverCoeff p u m).re * unitIntervalCosineMode m y.1‖
      ≤ |(intervalNeumannResolverCoeff p u m).re| := hprod
    _ ≤ hdecay.C / ((m : ℝ) * Real.pi) ^ 2 / ((m : ℝ) * Real.pi) ^ 2 := hres_abs
    _ ≤ hdecay.C / ((m : ℝ) * Real.pi) ^ 2 := hcollapse
    _ = hdecay.C / Real.pi ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := htarget
/-- Coefficient-form recursion: `(v̂_k).re · (kπ)² = (â_k).re − p.μ · (v̂_k).re`. -/
lemma resolverCoeff_re_lap_eq
    (p : CM2Params) (u : intervalDomainPoint → ℝ) (k : ℕ) :
    (intervalNeumannResolverCoeff p u k).re * ((k : ℝ) * Real.pi) ^ 2 =
      (intervalNeumannResolverSourceCoeff p u k).re -
        p.μ * (intervalNeumannResolverCoeff p u k).re := by
  have hellRe : (p.μ + unitIntervalNeumannSpectrum.eigenvalue k) *
        (intervalNeumannResolverCoeff p u k).re =
      (intervalNeumannResolverSourceCoeff p u k).re := by
    have hcast :
        ((p.μ : ℂ) + (unitIntervalNeumannSpectrum.eigenvalue k : ℂ)) =
          (((p.μ + unitIntervalNeumannSpectrum.eigenvalue k : ℝ)) : ℂ) := by
      push_cast; ring
    have hk := congrArg Complex.re (intervalNeumannResolverCoeff_elliptic p u k)
    rw [hcast, Complex.re_ofReal_mul] at hk
    exact hk
  have hlam : unitIntervalNeumannSpectrum.eigenvalue k = ((k : ℝ) * Real.pi) ^ 2 := by
    change ((k : ℝ) ^ 2 * Real.pi ^ 2) = _
    ring
  rw [hlam] at hellRe
  linarith
/-- **Strong elliptic identity (★).**

`RLap p u y = p.μ · R p u y  −  sourceValue p u y` at every interval point `y`,
under `SourceCoeffQuadraticDecay`.

This is the spectral form of the elliptic equation `−Δ(R u) + p.μ · (R u) = source`,
i.e., `Δ(R u) = p.μ · (R u) − source`, evaluated termwise at `y`. -/
theorem intervalNeumannResolverRLap_elliptic_identity
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u) (y : intervalDomainPoint) :
    intervalNeumannResolverRLap p u y =
      p.μ * intervalNeumannResolverR p u y -
        intervalNeumannResolverSourceValue p u y := by
  classical
  -- summability of source value and resolver value series.
  have hSV := intervalNeumannResolverSourceValue_summable_of_sourceDecay hdecay y
  have hRV := intervalNeumannResolverR_value_summable_of_sourceDecay hdecay y
  -- termwise identity at the value level.
  have hterm : ∀ k : ℕ,
      (intervalNeumannResolverCoeff p u k).re *
          (-(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * y.1))
        = p.μ *
            ((intervalNeumannResolverCoeff p u k).re * unitIntervalCosineMode k y.1) -
          (intervalNeumannResolverSourceCoeff p u k).re *
            Real.cos ((k : ℝ) * Real.pi * y.1) := by
    intro k
    have hcoeff := resolverCoeff_re_lap_eq p u k
    unfold unitIntervalCosineMode
    -- LHS = v̂.re · (−(kπ)²·cos) = −v̂.re·(kπ)²·cos = −(â.re − μ·v̂.re)·cos
    --     = μ·v̂.re·cos − â.re·cos.
    linear_combination -Real.cos ((k : ℝ) * Real.pi * y.1) * hcoeff
  -- assemble.
  unfold intervalNeumannResolverRLap intervalNeumannResolverR
    intervalNeumannResolverSourceValue
  -- The R sum needs `unitIntervalCosineMode k y.1` form; that's its def.
  have hRV' :
      Summable fun k : ℕ =>
        p.μ * ((intervalNeumannResolverCoeff p u k).re *
          unitIntervalCosineMode k y.1) := hRV.mul_left _
  -- compute the rearranged tsum via Summable.tsum_sub
  have hsum_split :
      (∑' k : ℕ, (p.μ *
          ((intervalNeumannResolverCoeff p u k).re * unitIntervalCosineMode k y.1) -
        (intervalNeumannResolverSourceCoeff p u k).re *
          Real.cos ((k : ℝ) * Real.pi * y.1)))
        = (∑' k : ℕ, p.μ *
              ((intervalNeumannResolverCoeff p u k).re * unitIntervalCosineMode k y.1)) -
          (∑' k : ℕ, (intervalNeumannResolverSourceCoeff p u k).re *
              Real.cos ((k : ℝ) * Real.pi * y.1)) :=
    hRV'.tsum_sub hSV
  rw [tsum_congr hterm, hsum_split, tsum_mul_left]
end
end Chemotaxis.IntervalResolverLaplacianTransfer
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverLaplacianTransfer
noncomputable section
open Chemotaxis.Paper2 Chemotaxis.PDE Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.Paper2 (liftRepr clamp01 clamp01_continuous clamp01_mem clamp01_eq_self liftRepr_eq_on_Icc
  liftRepr_continuous cosineCoeffs_congr_on_Icc cosineCoeffs_liftRepr
  fourierCoeff_reflCircle_summable_of_repr solution_lift_pos source_contDiffOn_Icc
  source_deriv_endpoint_eq_zero source_deriv_tendsto_endpoint
  sourceCoeffQuadraticDecay_of_solution)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalCosineInversion (intervalCosine_hasSum_pointwise intervalCosineCoeff_summable_abs reflCircle)
open Chemotaxis.HeatKernelGradientEstimates (unitIntervalNeumannCosineCoeff)
/-- **Source value pointwise identity (Task 1).**

For a positive classical solution `(u,v)` and an interior time `τ ∈ (0,T)`, the
source value series equals the pointwise value of `p.ν · u(τ,·)^γ` at every
`y ∈ [0,1]` (closed):

  `intervalNeumannResolverSourceValue p (u τ) y = p.ν · (lift (u τ) y.1)^γ`.

Route: `g = ν·u(τ,·)^γ` is `C²`-Neumann on `[0,1]` (positivity + conjuncts 6,7),
so its cosine coefficients are `ℓ¹` (`fourierCoeff_reflCircle_summable_of_repr`
applied to the clamp01-extended continuous representative of `g`).  Pointwise
Fourier inversion (`intervalCosine_hasSum_pointwise`) gives the sum equals `g` on
the open `(0,1)`.  Both sides are continuous in `y.1` on the closed `[0,1]` (LHS:
uniform majorant `|â_k|`; RHS: lift continuous on `[0,1]` and `rpow` continuous
on the positive range), so equality extends to the endpoints. -/
theorem sourceValue_eq_source
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (y : intervalDomainPoint) :
    intervalNeumannResolverSourceValue p (u τ) y =
      p.ν * (intervalDomainLift (u τ) y.1) ^ p.γ := by
  classical
  -- Set up the source `g` and its globally continuous representative `G`.
  set g : ℝ → ℝ := fun x => p.ν * intervalDomainLift (u τ) x ^ p.γ with hgdef
  have hC2g : ContDiffOn ℝ 2 g (Set.Icc (0:ℝ) 1) := source_contDiffOn_Icc hsol hτ
  have hbc0 : deriv g 0 = 0 := source_deriv_endpoint_eq_zero hsol hτ (Or.inl rfl)
  have hbc1 : deriv g 1 = 0 := source_deriv_endpoint_eq_zero hsol hτ (Or.inr rfl)
  obtain ⟨htend0, htend1⟩ := source_deriv_tendsto_endpoint hsol hτ
  have hgC0 : ContinuousOn g (Set.Icc (0:ℝ) 1) := hC2g.continuousOn
  -- Build a globally continuous representative `G` of `g` via clamp01.
  set G : ℝ → ℝ := fun x => g (clamp01 x) with hGdef
  have hGcont : Continuous G := by
    refine continuousOn_univ.mp ?_
    refine hgC0.comp clamp01_continuous.continuousOn ?_
    intro x _; exact clamp01_mem x
  have hGeqOn : ∀ x ∈ Set.Icc (0:ℝ) 1, G x = g x := by
    intro x hx; change g (clamp01 x) = g x; rw [clamp01_eq_self hx]
  -- ℓ¹ summability of the even-reflection Fourier coefficients of `G`.
  have hGsum : Summable (fun n : ℤ => fourierCoeff (reflCircle G) n) :=
    fourierCoeff_reflCircle_summable_of_repr hGcont hC2g hGeqOn htend0 htend1 hbc0 hbc1
  -- The source coefficient real part equals `cosineCoeffs g k`, hence `cosineCoeffs G k`.
  have hcoeff_eq : ∀ k : ℕ,
      (intervalNeumannResolverSourceCoeff p (u τ) k).re = cosineCoeffs G k := by
    intro k
    -- (â_k).re = unitIntervalNeumannCosineCoeff (fun x => (g x : ℂ)) k = cosineCoeffs g k.
    have h1 : (intervalNeumannResolverSourceCoeff p (u τ) k).re =
        cosineCoeffs g k := by
      simp only [intervalNeumannResolverSourceCoeff, Complex.ofReal_re,
        cosineCoeffs, hgdef]
    rw [h1]
    -- cosineCoeffs g k = cosineCoeffs G k since they agree on [0,1].
    exact cosineCoeffs_congr_on_Icc (fun x hx => (hGeqOn x hx).symm) k
  -- Build the pointwise series `S(x) := ∑' k, (â_k).re · cos(kπx)` as a function of `x : ℝ`.
  set S : ℝ → ℝ := fun x =>
    ∑' k : ℕ, (intervalNeumannResolverSourceCoeff p (u τ) k).re *
      Real.cos ((k : ℝ) * Real.pi * x) with hSdef
  -- `S` is the pointwise Fourier-inverse of `G` on `(0,1)`: `S x = G x = g x`.
  -- Step 1: continuity of `S` (uniform majorant `|â_k|`, which is ℓ¹).
  -- ℓ¹ summability of `(â_k).re` (via `intervalCosineCoeff_summable_abs`).
  have habs : Summable fun k : ℕ => |cosineCoeffs G k| :=
    intervalCosineCoeff_summable_abs G hGcont hGsum
  have habs' : Summable fun k : ℕ => |(intervalNeumannResolverSourceCoeff p (u τ) k).re| := by
    refine habs.congr (fun k => ?_)
    rw [hcoeff_eq]
  have hScont : Continuous S := by
    refine continuous_tsum (fun k => ?_) habs' (fun k x => ?_)
    · exact continuous_const.mul (Real.continuous_cos.comp (by fun_prop))
    · rw [Real.norm_eq_abs, abs_mul]
      have hcos : |Real.cos ((k : ℝ) * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
      calc |(intervalNeumannResolverSourceCoeff p (u τ) k).re| *
              |Real.cos ((k : ℝ) * Real.pi * x)|
          ≤ |(intervalNeumannResolverSourceCoeff p (u τ) k).re| * 1 :=
            mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
        _ = |(intervalNeumannResolverSourceCoeff p (u τ) k).re| := mul_one _
  -- Continuity of `g` on `[0,1]` (lift is C² on Icc).
  have hgContOn : ContinuousOn g (Set.Icc (0:ℝ) 1) := hgC0
  -- Step 2: `S x = g x` for `x ∈ (0,1)` via Fourier inversion.
  have hSeq_int : ∀ x ∈ Set.Ioo (0:ℝ) 1, S x = g x := by
    intro x hx
    have hinv : HasSum (fun k => unitIntervalCosineMode k x * cosineCoeffs G k) (G x) :=
      intervalCosine_hasSum_pointwise G hGcont hx hGsum
    -- Rewrite the summand via `hcoeff_eq` and `unitIntervalCosineMode`.
    have hterm : ∀ k : ℕ,
        unitIntervalCosineMode k x * cosineCoeffs G k =
          (intervalNeumannResolverSourceCoeff p (u τ) k).re *
            Real.cos ((k : ℝ) * Real.pi * x) := by
      intro k
      rw [← hcoeff_eq k]
      unfold unitIntervalCosineMode
      ring
    have hinv' : HasSum (fun k => (intervalNeumannResolverSourceCoeff p (u τ) k).re *
        Real.cos ((k : ℝ) * Real.pi * x)) (G x) :=
      hinv.congr_fun (fun k => (hterm k).symm)
    have hSx : S x = G x := hinv'.tsum_eq
    rw [hSx, hGeqOn x (Set.Ioo_subset_Icc_self hx)]
  -- Step 3: extend to the closed `[0,1]` by continuity.
  -- `S` is continuous globally; `g` is continuous on `[0,1]`.  They agree on the dense
  -- subset `Ioo 0 1` of `Icc 0 1`, hence on `Icc 0 1`.
  have hSeq_closed : ∀ x ∈ Set.Icc (0:ℝ) 1, S x = g x := by
    have hcl : closure (Set.Ioo (0:ℝ) 1) = Set.Icc (0:ℝ) 1 :=
      closure_Ioo (by norm_num : (0:ℝ) ≠ 1)
    have hsub : Set.Ioo (0:ℝ) 1 ⊆ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self
    have hts : Set.Icc (0:ℝ) 1 ⊆ closure (Set.Ioo (0:ℝ) 1) := hcl.ge
    have hEq : Set.EqOn S g (Set.Ioo (0:ℝ) 1) := fun x hx => hSeq_int x hx
    have hclosed : Set.EqOn S g (Set.Icc (0:ℝ) 1) :=
      hEq.of_subset_closure hScont.continuousOn hgContOn hsub hts
    intro x hx; exact hclosed hx
  -- Conclude at `y.1 ∈ Icc 0 1`.
  change S y.1 = g y.1
  exact hSeq_closed y.1 y.2
/-- **Pointwise second-derivative bridge for `resolverGradReal`.**

Under `SourceCoeffQuadraticDecay`, the resolver gradient series has spatial
derivative equal to the Laplacian-mode value series at every `y ∈ [0,1]`:

  `HasDerivAt (resolverGradReal p u) (intervalNeumannResolverRLap p u ⟨y, hy⟩) y`.

This is the second-derivative bridge `resolverGrad_hasDerivAt_grad2` packaged at
the `intervalDomainPoint` subtype layer, fed by
`resolverGrad2_majorant_summable_of_sourceDecay`. -/
theorem resolverGradReal_hasDerivAt_RLap
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun z : ℝ => resolverGradReal p u z)
      (intervalNeumannResolverRLap p u ⟨y, hy⟩) y := by
  have hmaj :=
    Chemotaxis.IntervalResolverGradientTransfer.resolverGrad2_majorant_summable_of_sourceDecay
      hdecay.C_nonneg hdecay.decay
  -- `resolverGradReal p u` is the sine series; `intervalNeumannResolverRLap p u ⟨y,hy⟩`
  -- is the termwise second-derivative cosine series — that is exactly
  -- `resolverGrad_hasDerivAt_grad2`'s conclusion.
  exact Chemotaxis.IntervalResolverGradientTransfer.resolverGrad_hasDerivAt_grad2 hmaj y
end
end Chemotaxis.IntervalResolverLaplacianTransfer
end


